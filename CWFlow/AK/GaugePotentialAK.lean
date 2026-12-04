import CWFlow.AK.GaugeEvolutionAK
import CWFlow.AK.GaugeAK
import CWFlow.AK.PotJet
import CWFlow.Flow.Potential

/-!
# The potential of the gauge section in an almost Kähler manifold (tier 2, UA3)

The almost Kähler version of `Flow/GaugePotential.lean`.

* `potAtAK A Φ s m`: the potential `potH` of `Φ_s` at `m`, read in the charts at `m` and `Φ s m`;
* `gaugePotAK A Φ ψ t x = ∫₀ᵗ potAtAK A Φ s (ψ_s x) ds`.

If `Φ_t(ψ_t(φ_α⁻¹ y)) = Ψ α (graphPt y (ξ(t, y)))` on `[0, T] × B` with `ξ(0, ·) = 0`, then in the chart `α`
(`gaugePot_chartAKS`): `κ * gaugePotAK` is jointly smooth on `[0, T] × B`, its spatial derivative is `ξ`, and its
time derivative is `κ * potAtAK A Φ t (ψ_t ·)`. The key identity is `potH_gaugeSecAK`: by invariance of `potH`
under pullback of the data and reparametrization, `potH (D.d α) Γ_t = potAtAK A Φ t (ψ_t ·)`.
-/

open Set Filter
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

/-! ### Smoothness of jets in a family -/

section family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The iterated derivatives of the slices of a jointly smooth family are jointly smooth. -/
theorem contDiffOn_slice_iter {w : ℝ × E → W} {T : ℝ} (hT : 0 < T) {U : Set E} (hU : IsOpen U)
    (hw : ContDiffOn ℝ ∞ w (Icc 0 T ×ˢ U)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => iteratedFDeriv ℝ k (fun z => w (p.1, z)) p.2)
      (Icc 0 T ×ˢ U) := by
  induction k with
  | zero =>
    have h : ContDiffOn ℝ ∞ (fun p : ℝ × E => (continuousMultilinearCurryFin0 ℝ E W).symm (w p))
        (Icc 0 T ×ˢ U) :=
      (continuousMultilinearCurryFin0 ℝ E W).symm.contDiff.comp_contDiffOn hw
    refine h.congr fun p hp => ?_
    rw [iteratedFDeriv_zero_eq_comp]
    rfl
  | succ k ih =>
    have h := contDiffOn_slice_fderiv hT hU
      (w := fun p : ℝ × E => iteratedFDeriv ℝ k (fun z => w (p.1, z)) p.2) ih
    have h2 := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) W).symm.contDiff.comp_contDiffOn h
    refine h2.congr fun p hp => ?_
    rw [iteratedFDeriv_succ_eq_comp_left]
    rfl

end family

section potfamily

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`potH` of a jointly smooth family of Lagrangian sections is jointly smooth.** -/
theorem contDiffOn_potH_family {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)} (hd : IsAK d O)
    {T : ℝ} (hT : 0 < T) {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsOpen B)
    {w : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
    (hw : ContDiffOn ℝ ∞ w (Icc 0 T ×ˢ B))
    (hL : ∀ p ∈ Icc (0 : ℝ) T ×ˢ B, ∃ Ω : Set (EuclideanSpace ℝ (Fin n)),
      IsLagH d (fun z => w (p.1, z)) Ω ∧ (∀ x ∈ Ω, w (p.1, x) ∈ O) ∧ p.2 ∈ Ω) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => potH d (fun z => w (p.1, z)) p.2)
      (Icc 0 T ×ˢ B) := by
  have hJ : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      jet2 (fun z => w (p.1, z)) p.2) (Icc 0 T ×ˢ B) :=
    (hw.congr fun p _ => rfl).prodMk
      ((contDiffOn_slice_iter hT hB hw 1).prodMk (contDiffOn_slice_iter hT hB hw 2))
  have hR := contDiffOn_slice_iter hT hB hw 3
  have hat : ∀ p ∈ Icc (0 : ℝ) T ×ˢ B, potH d (fun z => w (p.1, z)) p.2 =
      PotH d (jet2 (fun z => w (p.1, z)) p.2) (iteratedFDeriv ℝ 3 (fun z => w (p.1, z)) p.2) := by
    intro p hp
    obtain ⟨Ω, hLag, hΩO, hpΩ⟩ := hL p hp
    exact potH_eq_PotH hd hLag hΩO hpΩ
  intro p hp
  obtain ⟨Ω, hLag, hΩO, hpΩ⟩ := hL p hp
  have hinj : Function.Injective (fun v => (jet2 (fun z => w (p.1, z)) p.2).2.1 ![v]) := by
    intro v v' h
    apply hLag.inj p.2 hpΩ
    simpa [jet2] using h
  have hPot := contDiffAt_PotH (p := jet2 (fun z => w (p.1, z)) p.2) hd (hΩO p.2 hpΩ) hinj
    (iteratedFDeriv ℝ 3 (fun z => w (p.1, z)) p.2)
  have hc := hPot.comp_contDiffWithinAt p ((hJ p hp).prodMk (hR p hp))
  exact hc.congr (fun q hq => hat q hq) (hat p hp)

end potfamily

/-! ### The potential at a point -/

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

local notation "𝕍" => EuclideanSpace ℝ ι

/-- **The potential of `Φ_s` at `m`**, read in the charts at `m` and `Φ s m`. -/
def potAtAK (A : AKMfd ι N) (Φ : ℝ → M → N) (s : ℝ) (m : M) : ℝ :=
  potH (A.d (Φ s m)) (chartMap (n := n) (ι := ι) (Φ s) m (Φ s m)) (chart 𝔼 m m)

/-- **The potential of the gauge section**: `∫₀ᵗ potAtAK A Φ s (ψ_s x) ds`. -/
def gaugePotAK (A : AKMfd ι N) (Φ : ℝ → M → N) (ψ : ℝ → M → M) (t : ℝ) (x : M) : ℝ :=
  ∫ s in (0 : ℝ)..t, potAtAK (n := n) A Φ s (ψ s x)

theorem gaugePotAK_zero (A : AKMfd ι N) (Φ : ℝ → M → N) (ψ : ℝ → M → M) (x : M) :
    gaugePotAK (n := n) A Φ ψ 0 x = 0 := by
  simp [gaugePotAK]

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

/-- The gauge section is Lagrangian near every point, with values in the Darboux domain. -/
theorem lag_gaugeSecAK (hdim : Fintype.card ι = n + n) {A : AKMfd ι N} {F : M → N}
    {D : CotDarboux n M} {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N} (hD : IsCotDarboux D)
    (hΨ : IsWeinsteinFamily A F D Ψ) {κ T : ℝ} {Φ : ℝ → M → N}
    (hΦ : IsFlowAKS (n := n) A κ T Φ) {ψ : ℝ → M → M}
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ q.1 q.2)
      (Icc 0 T ×ˢ univ))
    {α : M} {B : Set 𝔼} (hB : IsOpen B) (hBU : B ⊆ (chart 𝔼 α).target)
    {ξ : ℝ × 𝔼 → (𝔼 →L[ℝ] ℝ)} (hξ : ContDiffOn ℝ ∞ ξ (Icc 0 T ×ˢ B))
    (hG : ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ B, graphPt y (ξ (t, y)) ∈ D.O α ∧
      Φ t (ψ t ((chart 𝔼 α).symm y)) = Ψ α (graphPt y (ξ (t, y))))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {y : 𝔼} (hy : y ∈ B) :
    ∃ Ω : Set 𝔼, IsLagH (D.d α) (fun z => graphPt z (ξ (t, z))) Ω ∧
      (∀ x ∈ Ω, graphPt x (ξ (t, x)) ∈ D.O α) ∧ y ∈ Ω := by
  have hξt : ContDiffOn ℝ ∞ (fun z => ξ (t, z)) B :=
    hξ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨ht, hz⟩)
  have hψt' : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ (ψ t) := contMDiff_sliceAK hψ ht
  obtain ⟨N', hN'o, hyN', hN'B, hLX, -, -, -, -, -⟩ :=
    gaugeSec_local hdim hD hΨ (hΦ.lag t ht) hψt' hB hBU (ζ := fun z => ξ (t, z)) hξt
      (fun z hz => hG t ht z hz) hy (β := ψ t ((chart 𝔼 α).symm y))
      (p := Φ t (ψ t ((chart 𝔼 α).symm y))) rfl rfl
  exact ⟨N', hLX, fun z hz => (hG t ht z (hN'B hz)).1, hyN'⟩

/-- **The key identity**: `potH` of the gauge section is the potential of `Φ_t` at `ψ_t(φ_α⁻¹ y)`. -/
theorem potH_gaugeSecAK (hdim : Fintype.card ι = n + n) {A : AKMfd ι N} (hA : IsAKMfd A) {F : M → N}
    {D : CotDarboux n M} {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N} (hD : IsCotDarboux D)
    (hΨ : IsWeinsteinFamily A F D Ψ) {κ T : ℝ} {Φ : ℝ → M → N}
    (hΦ : IsFlowAKS (n := n) A κ T Φ) {ψ : ℝ → M → M}
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ q.1 q.2)
      (Icc 0 T ×ˢ univ))
    {α : M} {B : Set 𝔼} (hB : IsOpen B) (hBU : B ⊆ (chart 𝔼 α).target)
    {ξ : ℝ × 𝔼 → (𝔼 →L[ℝ] ℝ)} (hξ : ContDiffOn ℝ ∞ ξ (Icc 0 T ×ˢ B))
    (hG : ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ B, graphPt y (ξ (t, y)) ∈ D.O α ∧
      Φ t (ψ t ((chart 𝔼 α).symm y)) = Ψ α (graphPt y (ξ (t, y))))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {y : 𝔼} (hy : y ∈ B) :
    potH (D.d α) (fun z => graphPt z (ξ (t, z))) y =
      potAtAK (n := n) A Φ t (ψ t ((chart 𝔼 α).symm y)) := by
  classical
  obtain ⟨β, hβ⟩ : ∃ β : M, β = ψ t ((chart 𝔼 α).symm y) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : N, p = Φ t β := ⟨_, rfl⟩
  have hβs : β ∈ (chart 𝔼 β).source := mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) β
  have hps : Φ t β ∈ (chart 𝕍 p).source := by
    rw [hp]
    exact mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) (Φ t β)
  have hp' : Φ t (ψ t ((chart 𝔼 α).symm y)) ∈ (chart 𝕍 p).source := by
    rw [← hβ]
    exact hps
  have hObp : IsOpen (obW (ι := ι) D Ψ α p) := isOpen_obW hD hΨ α p
  have hξt : ContDiffOn ℝ ∞ (fun z => ξ (t, z)) B :=
    hξ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨ht, hz⟩)
  have hψt' : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ (ψ t) := contMDiff_sliceAK hψ ht
  obtain ⟨N', hN'o, hyN', hN'B, hLX, hN'obW, hN'dom, hN'eq, hmaps, hinj⟩ :=
    gaugeSec_local hdim hD hΨ (hΦ.lag t ht) hψt' hB hBU (ζ := fun z => ξ (t, z)) hξt
      (fun z hz => hG t ht z hz) hy hβ hp
  have hdO : IsAK (D.d α) (obW (ι := ι) D Ψ α p) :=
    cd_isAK_mono (hD.darboux α).toIsAK hObp fun w hw => hw.1
  have h1 := potH_target hdO (hA.isAK p) (hΨ.smooth α p)
    (fun w hw => (chart 𝕍 p).map_source hw.2) (hΨ.pullback α p)
    (fun w hw => jac_inv_obW hdim hD hΨ hw) hLX hN'obW hyN'
  have hX := (hΦ.lag t ht).lag β p
  have hτ : ContDiffOn ℝ ∞ (diffeoRep 𝔼 (ψ t) α β) N' :=
    (contDiffOn_diffeoRepAK hψt' α β).mono hN'dom
  have hdet : ∀ z ∈ N', (fderiv ℝ (diffeoRep 𝔼 (ψ t) α β) z).det ≠ 0 := fun z hz =>
    cd_det_ne_zero (LinearMap.linearEquivOfInjective
      (fderiv ℝ (diffeoRep 𝔼 (ψ t) α β) z : 𝔼 →ₗ[ℝ] 𝔼) (hinj z hz) rfl).toContinuousLinearEquiv
      (ContinuousLinearMap.ext fun _ => rfl)
  have h2 := potH_comp (hA.isAK p) hX (fun _ hx => nf_mem_target hx) hN'o hτ hmaps hdet hyN'
  have hevy : ((chart 𝕍 p ∘ Ψ α) ∘ gsecAK (fun z => ξ (t, z))) =ᶠ[𝓝 y]
      (chartMap (n := n) (ι := ι) (Φ t) β p ∘ diffeoRep 𝔼 (ψ t) α β) := by
    filter_upwards [hN'o.mem_nhds hyN'] with z hz using hN'eq z hz
  have hτy : diffeoRep 𝔼 (ψ t) α β y = chart 𝔼 β β := by
    show chart 𝔼 β (ψ t ((chart 𝔼 α).symm y)) = chart 𝔼 β β
    rw [← hβ]
  have h3 : potH (A.d p) ((chart 𝕍 p ∘ Ψ α) ∘ gsecAK (fun z => ξ (t, z))) y =
      potH (A.d p) (chartMap (n := n) (ι := ι) (Φ t) β p ∘ diffeoRep 𝔼 (ψ t) α β) y :=
    potH_congr hevy
  have h4 : potH (D.d α) (gsecAK (fun z => ξ (t, z))) y =
      potH (A.d p) (chartMap (n := n) (ι := ι) (Φ t) β p) (chart 𝔼 β β) := by
    rw [← h1, h3, h2, hτy]
  rw [← hβ]
  show potH (D.d α) (gsecAK (fun z => ξ (t, z))) y = potH (A.d (Φ t β)) _ _
  rw [← hp]
  exact h4

/-! ### The potential in a chart -/

/-- **The potential in a chart**, for velocity `κ • velH` (`∂ₜξ = κ D potH`). `κ * gaugePotAK` is jointly smooth
on `[0, T] × B`, its spatial derivative is the gauge section `ξ`, and its time derivative is
`κ * potAtAK A Φ t (ψ_t ·)`. -/
theorem gaugePot_chartAKS (hdim : Fintype.card ι = n + n) {A : AKMfd ι N} (hA : IsAKMfd A) {F : M → N}
    {D : CotDarboux n M} {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N} (hD : IsCotDarboux D)
    (hΨ : IsWeinsteinFamily A F D Ψ) {κ T : ℝ} (hT : 0 < T) {Φ : ℝ → M → N}
    (hΦ : IsFlowAKS (n := n) A κ T Φ) {ψ : ℝ → M → M}
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ q.1 q.2)
      (Icc 0 T ×ˢ univ))
    {α : M} {B : Set 𝔼} (hB : IsOpen B) (hBU : B ⊆ (chart 𝔼 α).target)
    {ξ : ℝ × 𝔼 → (𝔼 →L[ℝ] ℝ)} (hξ : ContDiffOn ℝ ∞ ξ (Icc 0 T ×ˢ B))
    (hG : ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ B, graphPt y (ξ (t, y)) ∈ D.O α ∧
      Φ t (ψ t ((chart 𝔼 α).symm y)) = Ψ α (graphPt y (ξ (t, y))))
    (hξ0 : ∀ y ∈ B, ξ (0, y) = 0) :
    ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 =>
        κ * gaugePotAK (n := n) A Φ ψ q.1 ((chart 𝔼 α).symm q.2)) (Icc 0 T ×ˢ B) ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ B,
      HasFDerivAt (fun z => κ * gaugePotAK (n := n) A Φ ψ t ((chart 𝔼 α).symm z)) (ξ (t, y)) y ∧
      HasDerivWithinAt (fun s => κ * gaugePotAK (n := n) A Φ ψ s ((chart 𝔼 α).symm y))
        (κ * potAtAK (n := n) A Φ t (ψ t ((chart 𝔼 α).symm y))) (Icc 0 T) t := by
  have hw : ContDiffOn ℝ ∞ (fun p : ℝ × 𝔼 => graphPt p.2 (ξ p)) (Icc 0 T ×ˢ B) :=
    go_cd_graphPt.comp_contDiffOn (contDiffOn_snd.prodMk hξ)
  have hθ0 : ContDiffOn ℝ ∞ (fun p : ℝ × 𝔼 => potH (D.d α) (fun z => graphPt z (ξ (p.1, z))) p.2)
      (Icc 0 T ×ˢ B) :=
    contDiffOn_potH_family (d := D.d α) (O := D.O α) (hD.darboux α).toIsAK hT hB
      (w := fun p : ℝ × 𝔼 => graphPt p.2 (ξ p)) hw (fun p hp => by
      obtain ⟨Ω, h1, h2, h3⟩ := lag_gaugeSecAK hdim hD hΨ hΦ hψ hB hBU hξ hG hp.1 hp.2
      exact ⟨Ω, h1, h2, h3⟩)
  set θ : ℝ × 𝔼 → ℝ := fun p => -(κ * potH (D.d α) (fun z => graphPt z (ξ (p.1, z))) p.2) with hθdef
  have hθ : ContDiffOn ℝ ∞ θ (Icc 0 T ×ˢ B) := (contDiffOn_const.mul hθ0).neg
  have heq : ∀ p ∈ Icc (0 : ℝ) T ×ˢ B,
      κ * gaugePotAK (n := n) A Φ ψ p.1 ((chart 𝔼 α).symm p.2) = timePot θ p := by
    intro p hp
    show κ * ∫ s in (0 : ℝ)..p.1, potAtAK (n := n) A Φ s (ψ s ((chart 𝔼 α).symm p.2)) =
      -∫ s in (0 : ℝ)..p.1, -(κ * potH (D.d α) (fun z => graphPt z (ξ (s, z))) p.2)
    rw [intervalIntegral.integral_neg, neg_neg, intervalIntegral.integral_const_mul]
    refine congrArg (fun r => κ * r) ?_
    refine intervalIntegral.integral_congr fun s hsI => ?_
    rw [uIcc_of_le hp.1.1] at hsI
    exact (potH_gaugeSecAK hdim hA hD hΨ hΦ hψ hB hBU hξ hG ⟨hsI.1, hsI.2.trans hp.1.2⟩ hp.2).symm
  have hslice : ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ B,
      DifferentiableAt ℝ (fun z => potH (D.d α) (fun z' => graphPt z' (ξ (t, z'))) z) y :=
    fun t ht y hy =>
      ((ContDiffOn.comp (g := fun p : ℝ × 𝔼 => potH (D.d α) (fun z => graphPt z (ξ (p.1, z))) p.2)
        (f := fun z : 𝔼 => ((t, z) : ℝ × 𝔼)) hθ0 (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun z hz => ⟨ht, hz⟩)).contDiffAt (hB.mem_nhds hy)).differentiableAt (by simp)
  have hθd : ∀ p ∈ Icc (0 : ℝ) T ×ˢ B, DifferentiableAt ℝ (fun z => θ (p.1, z)) p.2 := fun p hp =>
    ((hslice p.1 hp.1 p.2 hp.2).const_mul κ).neg
  have hD' := (contDiffOn_slice_fderiv hT hB hθ).continuousOn
  have hξd : ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ B, HasDerivWithinAt (fun s => ξ (s, y))
      (-fderiv ℝ (fun z => θ (t, z)) y) (Icc 0 T) t := by
    intro t ht y hy
    have h := hasDerivWithinAt_time hT hB hξ ht hy
    have hdt : dtW ξ T (t, y) = -fderiv ℝ (fun z => θ (t, z)) y := by
      refine ContinuousLinearMap.ext fun a => ?_
      rw [dtW_gauge_eqAKS hdim hA hD hΨ hT hΦ hψ hB hBU hξ hG ht hy a]
      show _ = -(fderiv ℝ (fun z => -(κ * potH (D.d α) (fun z' => graphPt z' (ξ (t, z'))) z)) y) a
      have e : HasFDerivAt (fun z => -(κ * potH (D.d α) (fun z' => graphPt z' (ξ (t, z'))) z))
          (-(κ • fderiv ℝ (fun z => potH (D.d α) (fun z' => graphPt z' (ξ (t, z'))) z) y)) y :=
        ((hslice t ht y hy).hasFDerivAt.const_mul κ).neg
      rw [e.fderiv]
      simp
    rwa [hdt] at h
  have h2 : ∀ p ∈ Icc (0 : ℝ) T ×ˢ B, HasFDerivAt (fun z => timePot θ (p.1, z)) (ξ p) p.2 :=
    fun p hp => hasFDerivAt_timePot hB hθ.continuousOn hθd hD' hξ0 hξd hp.1 hp.2
  have h1 : ∀ p ∈ Icc (0 : ℝ) T ×ˢ B, HasDerivWithinAt (fun s => timePot θ (s, p.2))
      (-(θ p)) (Icc 0 T) p.1 :=
    fun p hp => hasDerivWithinAt_timePot hθ.continuousOn hp.1 hp.2
  refine ⟨(contDiffOn_of_partial hT hB hθ hξ h2 h1).congr heq, fun t ht y hy => ⟨?_, ?_⟩⟩
  · refine (h2 (t, y) ⟨ht, hy⟩).congr_of_eventuallyEq ?_
    filter_upwards [hB.mem_nhds hy] with z hz using heq (t, z) ⟨ht, hz⟩
  · have h := (h1 (t, y) ⟨ht, hy⟩).congr (fun s hsI => heq (s, y) ⟨hsI, hy⟩)
      (heq (t, y) ⟨ht, hy⟩)
    refine h.congr_deriv ?_
    show -(-(κ * potH (D.d α) (fun z => graphPt z (ξ (t, z))) y)) = _
    rw [neg_neg, potH_gaugeSecAK hdim hA hD hΨ hΦ hψ hB hBU hξ hG ht hy]

/-- info: 'CWFlow.AK.gaugePot_chartAKS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gaugePot_chartAKS

end CWFlow.AK
