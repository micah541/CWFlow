import CWFlow.AK.GaugeAKLocal
import CWFlow.Scalar.GraphTime
import CWFlow.AK.GraphUniqueAK
import CWFlow.AK.GraphFamilyLocal

/-!
# The evolution of the gauge section in an almost Kähler manifold (tier 2, UA2)

The almost Kähler version of `Flow/GaugeEvolution.lean`. Let `Φ` be a flow with velocity `κ • velH`
(`IsFlowAKS`), and suppose that in the chart `α` of `M`, for `y` in an open set `B`,
`Φ_t(ψ_t(φ_α⁻¹ y)) = Ψ α (graphPt y (ξ(t, y)))`, for a Weinstein family `Ψ` over Darboux data `D` and a jointly
smooth family of maps `ψ_t` (the output of `exists_global_gaugeAK`). Then (`dtW_gauge_eqAKS`)

  `∂ₜξ = κ · D(potH (D.d α) Γ_t)`,  `Γ_t = graphPt · (ξ(t, ·))`.

Sign: `+`. The vertical vector `(0, d pot)` is `velH` plus a tangent vector (`vertL_eq_velH_add`).

Proof: on the one hand `∂ₜ(Φ_t ∘ ψ_t) = DT(0, ∂ₜξ)`, `T = chart p ∘ Ψ α`; on the other it is `κ • velH` of `Φ_t`
(= `velH` of `Φ_t ∘ ψ_t` by invariance under reparametrization, = `DT(velH_D Γ_t)` by invariance under the
pullback `T`) plus a vector tangent to `Φ_t`. Pull back by the injective `DT`, then take the normal coefficient:
the tangent vector drops out because `Γ_t` is Lagrangian (it is the pullback of the Lagrangian `Φ_t ∘ ψ_t`).
-/

open Set Filter
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

local notation "𝕍" => EuclideanSpace ℝ ι

/-! ### Flows with velocity `κ • velH` -/

/-- **A solution of `∂ₜΦ = κ J∇div(JH)` on `[0, T]`** in an almost Kähler manifold: as `IsFlowAK`, with velocity
`κ • velH`. For `κ = 1` it is `IsFlowAK`; for `κ = -1` it is the time reversal. -/
structure IsFlowAKS (A : AKMfd ι N) (κ : ℝ) (T : ℝ) (Φ : ℝ → M → N) : Prop where
  continuousOn : ContinuousOn (fun q : ℝ × M => Φ q.1 q.2) (Icc 0 T ×ˢ univ)
  smooth : ∀ α p, ContDiffOn ℝ ∞ (flowRepAK (n := n) (ι := ι) Φ α p) (flowDomAK (n := n) (ι := ι) T Φ α p)
  lag : ∀ t ∈ Icc 0 T, IsLagImmAK (n := n) A (Φ t)
  vel : ∀ t ∈ Icc 0 T, ∀ α p, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α p,
    HasDerivWithinAt (fun s => flowRepAK (n := n) (ι := ι) Φ α p (s, y))
      (κ • velH (A.d p) (chartMap (n := n) (Φ t) α p) y) (Icc 0 T) t

/-- A flow is an `IsFlowAKS` with `κ = 1`. -/
theorem IsFlowAK.toS {A : AKMfd ι N} {T : ℝ} {Φ : ℝ → M → N} (h : IsFlowAK (n := n) A T Φ) :
    IsFlowAKS (n := n) A 1 T Φ where
  continuousOn := h.continuousOn
  smooth := h.smooth
  lag := h.lag
  vel t ht α p y hy := by simpa only [one_smul] using h.vel t ht α p y hy

/-- An `IsFlowAKS` on `[0, T]` is one on `[0, δ]`, `δ ≤ T`. -/
theorem IsFlowAKS.mono {A : AKMfd ι N} {κ T δ : ℝ} {Φ : ℝ → M → N} (h : IsFlowAKS (n := n) A κ T Φ)
    (hδ : δ ≤ T) : IsFlowAKS (n := n) A κ δ Φ where
  continuousOn := h.continuousOn.mono (prod_mono (Icc_subset_Icc_right hδ) subset_rfl)
  smooth α p := (h.smooth α p).mono fun q hq => ⟨⟨hq.1.1, hq.1.2.trans hδ⟩, hq.2⟩
  lag t ht := h.lag t ⟨ht.1, ht.2.trans hδ⟩
  vel t ht α p y hy := (h.vel t ⟨ht.1, ht.2.trans hδ⟩ α p y hy).mono (Icc_subset_Icc_right hδ)

/-- An `IsFlowAK` on `[0, T]` is one on `[0, δ]`, `δ ≤ T`. -/
theorem IsFlowAK.mono {A : AKMfd ι N} {T δ : ℝ} {Φ : ℝ → M → N} (h : IsFlowAK (n := n) A T Φ)
    (hδ : δ ≤ T) : IsFlowAK (n := n) A δ Φ where
  continuousOn := h.continuousOn.mono (prod_mono (Icc_subset_Icc_right hδ) subset_rfl)
  smooth α p := (h.smooth α p).mono fun q hq => ⟨⟨hq.1.1, hq.1.2.trans hδ⟩, hq.2⟩
  lag t ht := h.lag t ⟨ht.1, ht.2.trans hδ⟩
  vel t ht α p y hy := (h.vel t ⟨ht.1, ht.2.trans hδ⟩ α p y hy).mono (Icc_subset_Icc_right hδ)

/-! ### Sections of the cotangent chart -/

/-- The section `z ↦ graphPt z (ζ z)` of the cotangent chart. -/
abbrev gsecAK (ζ : 𝔼 → (𝔼 →L[ℝ] ℝ)) (z : 𝔼) : 𝕎 := graphPt z (ζ z)

theorem fderiv_gsecAK {ζ : 𝔼 → (𝔼 →L[ℝ] ℝ)} {z : 𝔼} (hζ : DifferentiableAt ℝ ζ z) (a : 𝔼) :
    fderiv ℝ (gsecAK ζ) z a = horL a + vertL (fderiv ℝ ζ z a) := by
  have h : gsecAK ζ = fun z => horL z + vertL (ζ z) := funext fun z => graphPt_eq _ _
  have := (horL.hasFDerivAt (x := z)).add (vertL.hasFDerivAt.comp z hζ.hasFDerivAt)
  have e : fderiv ℝ (gsecAK ζ) z = horL + vertL.comp (fderiv ℝ ζ z) := by
    rw [h]
    exact this.fderiv
  rw [e]
  simp

theorem dXi_gsecAK_inl {ζ : 𝔼 → (𝔼 →L[ℝ] ℝ)} {z : 𝔼} (hζ : DifferentiableAt ℝ ζ z) (a i : Fin n) :
    dXi (gsecAK ζ) z a (Sum.inl i) = if a = i then 1 else 0 := by
  unfold dXi
  rw [fderiv_gsecAK hζ]
  simp [horL_apply, vertL_apply, eq_comm]

theorem injective_fderiv_gsecAK {ζ : 𝔼 → (𝔼 →L[ℝ] ℝ)} {z : 𝔼} (hζ : DifferentiableAt ℝ ζ z) :
    Function.Injective (fderiv ℝ (gsecAK ζ) z) := by
  intro a b hab
  rw [fderiv_gsecAK hζ, fderiv_gsecAK hζ] at hab
  ext i
  have := congrArg (fun w : 𝕎 => w (Sum.inl i)) hab
  simpa [horL_apply, vertL_apply] using this

/-! ### Linear algebra of `normCoef` -/

theorem normCoef_add_AK (d : AKData ι) (X : 𝔼 → EuclideanSpace ℝ ι) (x : 𝔼) (u w : EuclideanSpace ℝ ι) :
    normCoef d X x (u + w) = normCoef d X x u + normCoef d X x w := by
  simp only [normCoef_eq, WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]

theorem normCoef_smul_AK (d : AKData ι) (X : 𝔼 → EuclideanSpace ℝ ι) (x : 𝔼) (c : ℝ)
    (u : EuclideanSpace ℝ ι) : normCoef d X x (c • u) = c • normCoef d X x u := by
  simp only [normCoef_eq, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]

theorem normCoef_fderiv_AK {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)} {X : 𝔼 → EuclideanSpace ℝ ι}
    {U : Set 𝔼} {x : 𝔼} (hd : IsAK d O) (hX : IsLagH d X U) (hXO : ∀ x ∈ U, X x ∈ O) (hx : x ∈ U)
    (c : 𝔼) : normCoef d X x (fderiv ℝ X x c) = 0 := by
  obtain ⟨-, v2, -, -⟩ := dc_vec_at hd hX hXO hx
  rw [normCoef_eq, dc_fderiv_eq, WithLp.ofLp_toLp, v2, Matrix.mulVec_zero, WithLp.toLp_zero]

theorem gH_inv_injAK {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)} {X : 𝔼 → EuclideanSpace ℝ ι}
    {U : Set 𝔼} {x : 𝔼} (hd : IsAK d O) (hX : IsLagH d X U) (hXO : ∀ x ∈ U, X x ∈ O) (hx : x ∈ U)
    {u w : Fin n → ℝ} (h : (gH d X x)⁻¹ *ᵥ u = (gH d X x)⁻¹ *ᵥ w) : u = w := by
  obtain ⟨-, -, -, v4⟩ := dc_vec_at hd hX hXO hx
  rw [← dc_gH d X x] at v4
  have hli : Function.LeftInverse (gH d X x)⁻¹.mulVec (gH d X x).mulVec := fun c => v4 c
  have hu : IsUnit (gH d X x) := Matrix.mulVec_injective_iff_isUnit.1 hli.injective
  have hGG : gH d X x * (gH d X x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  have e : ∀ z, gH d X x *ᵥ ((gH d X x)⁻¹ *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, hGG, Matrix.one_mulVec]
  rw [← e u, h, e w]

theorem normCoef_vertL_secAK {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {X : 𝔼 → 𝕎}
    {x : 𝔼} (hinl : ∀ a i : Fin n, dXi X x a (Sum.inl i) = if a = i then 1 else 0) (hxO : X x ∈ O)
    (η : 𝔼 →L[ℝ] ℝ) :
    normCoef d X x (vertL η) = ∑ a, ∑ b, ((gH d X x)⁻¹ a b * η (ebn b)) • ebn a := by
  unfold normCoef
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 2
  rw [hd.om_can _ hxO]
  simp only [omegaCan, Fintype.sum_sum_type]
  simp [Matrix.fromBlocks, hinl, vertL_apply, Matrix.one_apply]

theorem clm_eq_of_ebn {f g : 𝔼 →L[ℝ] ℝ} (h : ∀ b, f (ebn b) = g (ebn b)) : f = g := by
  ext v
  conv_lhs => rw [cd_expand v]
  conv_rhs => rw [cd_expand v]
  simp only [map_sum, map_smul, h]

/-- **The normal coefficient reads off the vertical vector**: if `(0, v)` is `κ • velH` plus a tangent vector to the
Lagrangian graph section `Γ`, then `v = κ • d pot[Γ]`. -/
theorem eq_pot_of_vert_eq {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O)
    {ζ : 𝔼 → (𝔼 →L[ℝ] ℝ)} {U : Set 𝔼} (hX : IsLagH d (gsecAK ζ) U) (hXO : ∀ x ∈ U, gsecAK ζ x ∈ O)
    {x : 𝔼} (hx : x ∈ U) (hζ : DifferentiableAt ℝ ζ x) {v : 𝔼 →L[ℝ] ℝ} {κ : ℝ} {c : 𝔼}
    (h : vertL v = κ • velH d (gsecAK ζ) x + fderiv ℝ (gsecAK ζ) x c) :
    v = κ • fderiv ℝ (potH d (gsecAK ζ)) x := by
  have hn := congrArg (normCoef d (gsecAK ζ) x) h
  rw [normCoef_add_AK, normCoef_smul_AK, normCoef_fderiv_AK hd.toIsAK hX hXO hx, add_zero,
    normCoef_velH hd.toIsAK hX hXO hx, normCoef_vertL_secAK hd (dXi_gsecAK_inl hζ) (hXO x hx),
    dc_sum_ebn2, dc_sum_ebn2, ← WithLp.toLp_smul] at hn
  have hfun := congrArg WithLp.ofLp hn
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp] at hfun
  have hu := gH_inv_injAK hd.toIsAK hX hXO hx
    (u := fun b => v (ebn b)) (w := fun b => κ * fderiv ℝ (potH d (gsecAK ζ)) x (ebn b)) (by
      funext a
      have h1 := congrFun hfun a
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      simp only [Matrix.mulVec, dotProduct]
      rw [h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring)
  refine clm_eq_of_ebn fun b => ?_
  have := congrFun hu b
  simpa using this

/-! ### Isotropic sections -/

/-- **Isotropy descends along a pullback**: if `d` is the pullback of `d'` by `T` and `T ∘ X` is Lagrangian for `d'`,
then `X` is Lagrangian for `d` (given an injective derivative). -/
theorem isLagH_of_targetAK {d : AKData (Fin n ⊕ Fin n)} {d' : AKData ι} {O : Set 𝕎}
    {T : 𝕎 → EuclideanSpace ℝ ι} {X : 𝔼 → 𝕎} {Ω : Set 𝔼}
    (hO : IsOpen O) (hT : ContDiffOn ℝ ∞ T O) (hpb : IsPullback d d' T O)
    (hX : ContDiffOn ℝ ∞ X Ω) (hΩ : IsOpen Ω) (hXO : ∀ x ∈ Ω, X x ∈ O)
    (hinj : ∀ x ∈ Ω, Function.Injective (fderiv ℝ X x)) (hl : IsLagH d' (T ∘ X) Ω) :
    IsLagH d X Ω where
  isOpen := hΩ
  smooth := hX
  inj := hinj
  lag x hx a b := by
    have h := hl.lag x hx a b
    simp only [Function.comp_apply, dXi_target hO hT hΩ hX hXO hx] at h
    rw [iv_quad] at h
    rw [← (hpb _ (hXO x hx)).2.2] at h
    exact h

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

/-- **Local structure of a gauge section.** Let `Φt` be a Lagrangian immersion, `φ` smooth, and
`Φt ∘ φ = Ψ α ∘ Γ` on `B` for the section `Γ = gsecAK ζ`. Near `y ∈ B`, with `β = φ (x)`, `p = Φt β`:
the section is Lagrangian (it is the pullback of the Lagrangian `Φt ∘ φ`), its image under `T = chart p ∘ Ψ α` is
the chart expression of `Φt` composed with `τ = diffeoRep φ α β`, and `τ` has injective derivative. -/
theorem gaugeSec_local (hdim : Fintype.card ι = n + n) {A : AKMfd ι N} {F : M → N} {D : CotDarboux n M}
    {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N} (hD : IsCotDarboux D)
    (hΨ : IsWeinsteinFamily A F D Ψ) {Φt : M → N} (hΦt : IsLagImmAK (n := n) A Φt) {φ : M → M}
    (hφ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ φ) {α : M} {B : Set 𝔼} (hB : IsOpen B)
    (hBU : B ⊆ (chart 𝔼 α).target) {ζ : 𝔼 → (𝔼 →L[ℝ] ℝ)} (hζ : ContDiffOn ℝ ∞ ζ B)
    (hG : ∀ z ∈ B, gsecAK ζ z ∈ D.O α ∧ Φt (φ ((chart 𝔼 α).symm z)) = Ψ α (gsecAK ζ z))
    {y : 𝔼} (hy : y ∈ B) {β : M} {p : N} (hβ : β = φ ((chart 𝔼 α).symm y)) (hp : p = Φt β) :
    ∃ N' : Set 𝔼, IsOpen N' ∧ y ∈ N' ∧ N' ⊆ B ∧ IsLagH (D.d α) (gsecAK ζ) N' ∧
      (∀ z ∈ N', gsecAK ζ z ∈ obW (ι := ι) D Ψ α p) ∧ N' ⊆ diffeoDom 𝔼 φ α β ∧
      (∀ z ∈ N', (chart 𝕍 p ∘ Ψ α) (gsecAK ζ z) =
        chartMap (n := n) Φt β p (diffeoRep 𝔼 φ α β z)) ∧
      (∀ z ∈ N', diffeoRep 𝔼 φ α β z ∈ chartDomF (n := n) (ι := ι) Φt β p) ∧
      (∀ z ∈ N', Function.Injective (fderiv ℝ (diffeoRep 𝔼 φ α β) z)) := by
  classical
  have hβs : β ∈ (chart 𝔼 β).source := mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) β
  have hps : Φt β ∈ (chart 𝕍 p).source := by
    rw [hp]
    exact mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) (Φt β)
  have hObp : IsOpen (obW (ι := ι) D Ψ α p) := isOpen_obW hD hΨ α p
  have hXsd : ContDiffOn ℝ ∞ (gsecAK ζ) B :=
    go_cd_graphPt.comp_contDiffOn (contDiffOn_id.prodMk hζ)
  have hBd : IsOpen (B ∩ diffeoDom 𝔼 φ α β) := hB.inter (isOpen_diffeoDomAK hφ.continuous α β)
  have hN'o : IsOpen ((B ∩ diffeoDom 𝔼 φ α β) ∩ gsecAK ζ ⁻¹' obW (ι := ι) D Ψ α p) :=
    (hXsd.continuousOn.mono inter_subset_left).isOpen_inter_preimage hBd hObp
  obtain ⟨N', hN'⟩ : ∃ N' : Set 𝔼, N' = (B ∩ diffeoDom 𝔼 φ α β) ∩ gsecAK ζ ⁻¹' obW (ι := ι) D Ψ α p :=
    ⟨_, rfl⟩
  have hmemN : ∀ z ∈ N', z ∈ B ∧ z ∈ diffeoDom 𝔼 φ α β ∧ gsecAK ζ z ∈ obW (ι := ι) D Ψ α p := by
    intro z hz
    rw [hN'] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2⟩
  have hN'o' : IsOpen N' := by rw [hN']; exact hN'o
  have hyN' : y ∈ N' := by
    rw [hN']
    refine ⟨⟨hy, ⟨hBU hy, ?_⟩⟩, (hG y hy).1, ?_⟩
    · rw [mem_preimage, mem_preimage, ← hβ]
      exact hβs
    · show Ψ α (gsecAK ζ y) ∈ (chart 𝕍 p).source
      rw [← (hG y hy).2, ← hβ]
      exact hps
  have hN'B : N' ⊆ B := fun z hz => (hmemN z hz).1
  have hsrc : ∀ z ∈ N', Φt (φ ((chart 𝔼 α).symm z)) ∈ (chart 𝕍 p).source := by
    intro z hz
    rw [(hG z (hmemN z hz).1).2]
    exact (hmemN z hz).2.2.2
  have hτ : ContDiffOn ℝ ∞ (diffeoRep 𝔼 φ α β) N' :=
    (contDiffOn_diffeoRepAK hφ α β).mono fun z hz => (hmemN z hz).2.1
  have hmem : ∀ z ∈ N', z ∈ chartDomF (n := n) (ι := ι) (Φt ∘ φ) α p := by
    intro z hz
    refine ⟨hBU (hmemN z hz).1, ?_⟩
    rw [mem_preimage, mem_preimage]
    exact hsrc z hz
  have hmaps : ∀ z ∈ N', diffeoRep 𝔼 φ α β z ∈ chartDomF (n := n) (ι := ι) Φt β p :=
    fun z hz => nf_diffeoRep_mem (hmemN z hz).2.1 (hmem z hz)
  have heq : ∀ z ∈ N', (chart 𝕍 p ∘ Ψ α) (gsecAK ζ z) =
      chartMap (n := n) Φt β p (diffeoRep 𝔼 φ α β z) := by
    intro z hz
    rw [← nf_chartMap_comp_eq (F := Φt) (φ := φ) (α := α) (β := β) (p := p) (hmemN z hz).2.1]
    show chart 𝕍 p (Ψ α (gsecAK ζ z)) = chart 𝕍 p (Φt (φ ((chart 𝔼 α).symm z)))
    rw [(hG z (hmemN z hz).1).2]
  have hev : ∀ z ∈ N', ((chart 𝕍 p ∘ Ψ α) ∘ gsecAK ζ) =ᶠ[𝓝 z]
      (chartMap (n := n) Φt β p ∘ diffeoRep 𝔼 φ α β) := by
    intro z hz
    filter_upwards [hN'o'.mem_nhds hz] with w hw using heq w hw
  have hTinj : ∀ w ∈ obW (ι := ι) D Ψ α p, Function.Injective (fderiv ℝ (chart 𝕍 p ∘ Ψ α) w) := by
    intro w hw
    obtain ⟨Bm, hB1, -⟩ := jac_inv_obW hdim hD hΨ hw
    exact gf_inj_of_linv hB1
  have hζd : ∀ z ∈ N', DifferentiableAt ℝ ζ z := fun z hz =>
    (hζ.contDiffAt (hB.mem_nhds (hN'B hz))).differentiableAt (by simp)
  have hXd : ∀ z ∈ N', DifferentiableAt ℝ (gsecAK ζ) z := fun z hz =>
    (hXsd.contDiffAt (hB.mem_nhds (hN'B hz))).differentiableAt (by simp)
  have hinj : ∀ z ∈ N', Function.Injective (fderiv ℝ (diffeoRep 𝔼 φ α β) z) := by
    intro z hz
    have hTd : DifferentiableAt ℝ (chart 𝕍 p ∘ Ψ α) (gsecAK ζ z) :=
      ((hΨ.smooth α p).contDiffAt (hObp.mem_nhds (hmemN z hz).2.2)).differentiableAt (by simp)
    have hXd' : DifferentiableAt ℝ (chartMap (n := n) Φt β p) (diffeoRep 𝔼 φ α β z) :=
      (((hΦt.lag β p).smooth.contDiffAt ((hΦt.lag β p).isOpen.mem_nhds (hmaps z hz))).differentiableAt
        (by simp))
    have hρ : DifferentiableAt ℝ (diffeoRep 𝔼 φ α β) z :=
      (hτ.contDiffAt (hN'o'.mem_nhds hz)).differentiableAt (by simp)
    have hinjTX : Function.Injective (fderiv ℝ ((chart 𝕍 p ∘ Ψ α) ∘ gsecAK ζ) z) := by
      rw [fderiv_comp z hTd (hXd z hz), ContinuousLinearMap.coe_comp]
      exact (hTinj _ (hmemN z hz).2.2).comp (injective_fderiv_gsecAK (hζd z hz))
    intro a b hab
    apply hinjTX
    rw [(hev z hz).fderiv_eq, fderiv_comp z hXd' hρ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hab]
  have hLτ : IsLagH (A.d p) (chartMap (n := n) Φt β p ∘ diffeoRep 𝔼 φ α β) N' :=
    gf_isLagH_comp (hΦt.lag β p) hN'o' hτ hmaps hinj
  have hLT : IsLagH (A.d p) ((chart 𝕍 p ∘ Ψ α) ∘ gsecAK ζ) N' :=
    gf_isLagH_of_local hN'o' fun z hz => ⟨_, N', hLτ, hz, hev z hz⟩
  have hLX : IsLagH (D.d α) (gsecAK ζ) N' :=
    isLagH_of_targetAK hObp (hΨ.smooth α p) (hΨ.pullback α p) (hXsd.mono hN'B) hN'o'
      (fun z hz => (hmemN z hz).2.2) (fun z hz => injective_fderiv_gsecAK (hζd z hz)) hLT
  exact ⟨N', hN'o', hyN', hN'B, hLX, fun z hz => (hmemN z hz).2.2, fun z hz => (hmemN z hz).2.1,
    heq, hmaps, hinj⟩

/-! ### The evolution of the section -/

/-- **Evolution of the gauge section** for velocity `κ • velH`: `∂ₜξ = κ D(potH (D.d α) Γ_t)`,
`Γ_t = graphPt · (ξ(t, ·))`. -/
theorem dtW_gauge_eqAKS (hdim : Fintype.card ι = n + n) {A : AKMfd ι N} (hA : IsAKMfd A) {F : M → N}
    {D : CotDarboux n M} {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N} (hD : IsCotDarboux D)
    (hΨ : IsWeinsteinFamily A F D Ψ) {κ T : ℝ} (hT : 0 < T) {Φ : ℝ → M → N}
    (hΦ : IsFlowAKS (n := n) A κ T Φ) {ψ : ℝ → M → M}
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ q.1 q.2)
      (Icc 0 T ×ˢ univ))
    {α : M} {B : Set 𝔼} (hB : IsOpen B) (hBU : B ⊆ (chart 𝔼 α).target)
    {ξ : ℝ × 𝔼 → (𝔼 →L[ℝ] ℝ)} (hξ : ContDiffOn ℝ ∞ ξ (Icc 0 T ×ˢ B))
    (hG : ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ B, graphPt y (ξ (t, y)) ∈ D.O α ∧
      Φ t (ψ t ((chart 𝔼 α).symm y)) = Ψ α (graphPt y (ξ (t, y))))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {y : 𝔼} (hy : y ∈ B) (a : 𝔼) :
    dtW ξ T (t, y) a = κ * fderiv ℝ (potH (D.d α) (fun z => graphPt z (ξ (t, z)))) y a := by
  classical
  have hyt : y ∈ (chart 𝔼 α).target := hBU hy
  have hUD := uniqueDiffOn_Icc hT t ht
  obtain ⟨β, hβ⟩ : ∃ β : M, β = ψ t ((chart 𝔼 α).symm y) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : N, p = Φ t β := ⟨_, rfl⟩
  have hβs : β ∈ (chart 𝔼 β).source := mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) β
  have hps : Φ t β ∈ (chart 𝕍 p).source := by
    rw [hp]
    exact mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) (Φ t β)
  have hp' : Φ t (ψ t ((chart 𝔼 α).symm y)) ∈ (chart 𝕍 p).source := by
    rw [← hβ]
    exact hps
  have hψt : ψ t ((chart 𝔼 α).symm y) ∈ (chart 𝔼 β).source := by
    rw [← hβ]
    exact hβs
  -- the chart reading of `ψ` has a derivative
  obtain ⟨d, hd⟩ : ∃ d : 𝔼,
      HasDerivWithinAt (fun s => chart 𝔼 β (ψ s ((chart 𝔼 α).symm y))) d (Icc 0 T) t :=
    exists_hasDerivWithinAt_psi_curveAK hψ ht (χ := fun _ z => z) (x := (chart 𝔼 α).symm y)
      mdifferentiableAt_const (β := β) hψt
  have hu : ContinuousWithinAt (fun s => ψ s ((chart 𝔼 α).symm y)) (Icc 0 T) t := by
    have h1 : ContinuousWithinAt (fun q : ℝ × M => ψ q.1 q.2) (Icc 0 T ×ˢ univ)
        (t, (chart 𝔼 α).symm y) := (hψ (t, (chart 𝔼 α).symm y) ⟨ht, mem_univ _⟩).continuousWithinAt
    have h2 : ContinuousWithinAt (fun r : ℝ => ((r, (chart 𝔼 α).symm y) : ℝ × M)) (Icc 0 T) t :=
      (continuousAt_id.prodMk continuousAt_const).continuousWithinAt
    exact ContinuousWithinAt.comp (g := fun q : ℝ × M => ψ q.1 q.2)
      (f := fun r : ℝ => ((r, (chart 𝔼 α).symm y) : ℝ × M)) h1 h2 (fun r hr => ⟨hr, mem_univ _⟩)
  have hcΦ : ContinuousWithinAt (fun s => Φ s (ψ s ((chart 𝔼 α).symm y))) (Icc 0 T) t :=
    ContinuousWithinAt.comp (g := fun q : ℝ × M => Φ q.1 q.2)
      (f := fun r : ℝ => ((r, ψ r ((chart 𝔼 α).symm y)) : ℝ × M))
      (hΦ.continuousOn (t, ψ t ((chart 𝔼 α).symm y)) ⟨ht, mem_univ _⟩)
      (continuousWithinAt_id.prodMk hu) (fun r hr => ⟨hr, mem_univ _⟩)
  have N1 : (fun s => ψ s ((chart 𝔼 α).symm y)) ⁻¹' (chart 𝔼 β).source ∈ 𝓝[Icc 0 T] t :=
    hu.preimage_mem_nhdsWithin ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) β).mem_nhds hψt)
  have N2 : (fun s => Φ s (ψ s ((chart 𝔼 α).symm y))) ⁻¹' (chart 𝕍 p).source ∈ 𝓝[Icc 0 T] t :=
    hcΦ.preimage_mem_nhdsWithin ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p).mem_nhds hp')
  have hy0 : chart 𝔼 β (ψ t ((chart 𝔼 α).symm y)) ∈ chartDomF (n := n) (ι := ι) (Φ t) β p :=
    nf_mem_chartDomF hψt hp'
  set z0 : 𝔼 := chart 𝔼 β (ψ t ((chart 𝔼 α).symm y)) with hz0
  obtain ⟨W, hW, hS⟩ := exists_open_flowDomAK (n := n) (ι := ι) hΦ.continuousOn β p
  have hq0 : (t, z0) ∈ flowDomAK (n := n) (ι := ι) T Φ β p := ⟨ht, hy0⟩
  have hF : HasFDerivWithinAt (flowRepAK (n := n) (ι := ι) Φ β p)
      (fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p) (t, z0))
      (flowDomAK (n := n) (ι := ι) T Φ β p) (t, z0) :=
    ((hΦ.smooth β p).differentiableOn (by simp) _ hq0).hasFDerivWithinAt
  have hc : HasDerivWithinAt (fun s => (s, chart 𝔼 β (ψ s ((chart 𝔼 α).symm y)))) ((1 : ℝ), d)
      (Icc 0 T) t := (hasDerivWithinAt_id t (Icc 0 T)).prodMk hd
  have hm : MapsTo (fun s => (s, chart 𝔼 β (ψ s ((chart 𝔼 α).symm y))))
      (Icc 0 T ∩ ((fun s => ψ s ((chart 𝔼 α).symm y)) ⁻¹' (chart 𝔼 β).source ∩
        (fun s => Φ s (ψ s ((chart 𝔼 α).symm y))) ⁻¹' (chart 𝕍 p).source))
      (flowDomAK (n := n) (ι := ι) T Φ β p) := by
    intro s hs
    exact ⟨hs.1, nf_mem_chartDomF hs.2.1 hs.2.2⟩
  have h1 := HasFDerivWithinAt.comp_hasDerivWithinAt
    (f := fun s => (s, chart 𝔼 β (ψ s ((chart 𝔼 α).symm y)))) t hF (hc.mono inter_subset_left) hm
  have h2 := h1.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (inter_mem N1 N2))
  have hev : (fun s => chart 𝕍 p (Φ s (ψ s ((chart 𝔼 α).symm y)))) =ᶠ[𝓝[Icc 0 T] t]
      flowRepAK (n := n) (ι := ι) Φ β p ∘
        fun s => (s, chart 𝔼 β (ψ s ((chart 𝔼 α).symm y))) := by
    filter_upwards [N1] with s hs1
    have hs1' : ψ s ((chart 𝔼 α).symm y) ∈ (chart 𝔼 β).source := hs1
    simp only [flowRepAK, Function.comp_apply]
    rw [(chart 𝔼 β).left_inv hs1']
  have hL := h2.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ht)
  have hsl : HasFDerivAt (chartMap (n := n) (ι := ι) (Φ t) β p)
      ((fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p)
        (t, z0)).comp (ContinuousLinearMap.inr ℝ ℝ 𝔼)) z0 :=
    hasFDerivAt_slice_IW hW hS (hΦ.smooth β p) hq0
  have hsplit : ((1 : ℝ), d) = ((1 : ℝ), (0 : 𝔼)) + ((0 : ℝ), d) := by simp
  have hdtΦ : fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p)
      (flowDomAK (n := n) (ι := ι) T Φ β p) (t, z0) ((1 : ℝ), (0 : 𝔼)) =
      κ • velH (A.d p) (chartMap (n := n) (ι := ι) (Φ t) β p) z0 := by
    rw [← derivWithin_eq_IW hT hW hS (hΦ.smooth β p) hq0]
    exact (hΦ.vel t ht β p _ hy0).derivWithin hUD
  have h0e : fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p)
      (flowDomAK (n := n) (ι := ι) T Φ β p) (t, z0) ((0 : ℝ), d) =
      fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) β p) z0 d := by
    rw [hsl.fderiv]
    rfl
  have hLeq : derivWithin (fun s => chart 𝕍 p (Φ s (ψ s ((chart 𝔼 α).symm y)))) (Icc 0 T) t =
      κ • velH (A.d p) (chartMap (n := n) (ι := ι) (Φ t) β p) z0 +
        fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) β p) z0 d := by
    rw [hL.derivWithin hUD, hsplit, map_add, hdtΦ, h0e]
  -- the same curve through the section
  have hObp : IsOpen (obW (ι := ι) D Ψ α p) := isOpen_obW hD hΨ α p
  have hw0 : graphPt y (ξ (t, y)) ∈ obW (ι := ι) D Ψ α p :=
    ⟨(hG t ht y hy).1, by rw [← (hG t ht y hy).2]; exact hp'⟩
  have hTd : HasFDerivAt (chart 𝕍 p ∘ Ψ α) (fderiv ℝ (chart 𝕍 p ∘ Ψ α) (graphPt y (ξ (t, y))))
      (graphPt y (ξ (t, y))) :=
    (((hΨ.smooth α p).contDiffAt (hObp.mem_nhds hw0)).differentiableAt (by simp)).hasFDerivAt
  have hξy : HasDerivWithinAt (fun s => ξ (s, y)) (dtW ξ T (t, y)) (Icc 0 T) t :=
    hasDerivWithinAt_time hT hB hξ ht hy
  have hgp : HasDerivWithinAt (fun s => graphPt y (ξ (s, y))) (vertL (dtW ξ T (t, y))) (Icc 0 T) t :=
    ((vertL.hasFDerivAt.comp_hasDerivWithinAt t hξy).const_add (horL y)).congr
      (fun s _ => graphPt_eq _ _) (graphPt_eq _ _)
  have hTc := hTd.comp_hasDerivWithinAt t hgp
  have hevℓ : (fun s => chart 𝕍 p (Φ s (ψ s ((chart 𝔼 α).symm y)))) =ᶠ[𝓝[Icc 0 T] t]
      (chart 𝕍 p ∘ Ψ α) ∘ fun s => graphPt y (ξ (s, y)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact congrArg (chart 𝕍 p) (hG s hs y hy).2
  have hTc' := hTc.congr_of_eventuallyEq hevℓ (hevℓ.self_of_nhdsWithin ht)
  have hmain : fderiv ℝ (chart 𝕍 p ∘ Ψ α) (graphPt y (ξ (t, y))) (vertL (dtW ξ T (t, y))) =
      κ • velH (A.d p) (chartMap (n := n) (ι := ι) (Φ t) β p) z0 +
        fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) β p) z0 d :=
    (hTc'.derivWithin hUD).symm.trans hLeq
  -- the structure of the section at `t`
  have hξt : ContDiffOn ℝ ∞ (fun z => ξ (t, z)) B :=
    hξ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨ht, hz⟩)
  have hψt' : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ (ψ t) := contMDiff_sliceAK hψ ht
  obtain ⟨N', hN'o, hyN', hN'B, hLX, hN'obW, hN'dom, hN'eq, hmaps, hinj⟩ :=
    gaugeSec_local hdim hD hΨ (hΦ.lag t ht) hψt' hB hBU (ζ := fun z => ξ (t, z)) hξt
      (fun z hz => hG t ht z hz) hy hβ hp
  have hdO : IsAK (D.d α) (obW (ι := ι) D Ψ α p) :=
    cd_isAK_mono (hD.darboux α).toIsAK hObp fun w hw => hw.1
  have hvt := velH_target hdO (hA.isAK p) (hΨ.smooth α p) (fun w hw => (chart 𝕍 p).map_source hw.2)
    (hΨ.pullback α p) (fun w hw => jac_inv_obW hdim hD hΨ hw) hLX hN'obW hyN'
  have hX := (hΦ.lag t ht).lag β p
  have hτ : ContDiffOn ℝ ∞ (diffeoRep 𝔼 (ψ t) α β) N' :=
    (contDiffOn_diffeoRepAK hψt' α β).mono hN'dom
  have hdet : ∀ z ∈ N', (fderiv ℝ (diffeoRep 𝔼 (ψ t) α β) z).det ≠ 0 := fun z hz =>
    cd_det_ne_zero (LinearMap.linearEquivOfInjective
      (fderiv ℝ (diffeoRep 𝔼 (ψ t) α β) z : 𝔼 →ₗ[ℝ] 𝔼) (hinj z hz) rfl).toContinuousLinearEquiv
      (ContinuousLinearMap.ext fun _ => rfl)
  have hvc := velH_comp (hA.isAK p) hX (fun _ hx => nf_mem_target hx) hN'o hτ hmaps hdet hyN'
  have hevy : ((chart 𝕍 p ∘ Ψ α) ∘ gsecAK (fun z => ξ (t, z))) =ᶠ[𝓝 y]
      (chartMap (n := n) (ι := ι) (Φ t) β p ∘ diffeoRep 𝔼 (ψ t) α β) := by
    filter_upwards [hN'o.mem_nhds hyN'] with z hz using hN'eq z hz
  have hvel : velH (A.d p) (chartMap (n := n) (ι := ι) (Φ t) β p) z0 =
      fderiv ℝ (chart 𝕍 p ∘ Ψ α) (graphPt y (ξ (t, y)))
        (velH (D.d α) (gsecAK (fun z => ξ (t, z))) y) :=
    hvc.symm.trans ((velH_congr (d := A.d p) hevy).symm.trans hvt)
  -- the tangent term
  obtain ⟨c, hc'⟩ : ∃ c, fderiv ℝ (diffeoRep 𝔼 (ψ t) α β) y c = d :=
    LinearMap.surjective_of_injective
      (f := (fderiv ℝ (diffeoRep 𝔼 (ψ t) α β) y : 𝔼 →ₗ[ℝ] 𝔼)) (hinj y hyN') d
  have hTd' : DifferentiableAt ℝ (chart 𝕍 p ∘ Ψ α) (graphPt y (ξ (t, y))) := hTd.differentiableAt
  have hζd : DifferentiableAt ℝ (fun z => ξ (t, z)) y :=
    (hξt.contDiffAt (hB.mem_nhds hy)).differentiableAt (by simp)
  have hXd : DifferentiableAt ℝ (gsecAK (fun z => ξ (t, z))) y :=
    (hLX.smooth.contDiffAt (hN'o.mem_nhds hyN')).differentiableAt (by simp)
  have hXd' : DifferentiableAt ℝ (chartMap (n := n) (ι := ι) (Φ t) β p) (diffeoRep 𝔼 (ψ t) α β y) :=
    (hX.smooth.contDiffAt (hX.isOpen.mem_nhds (hmaps y hyN'))).differentiableAt (by simp)
  have hρ : DifferentiableAt ℝ (diffeoRep 𝔼 (ψ t) α β) y :=
    (hτ.contDiffAt (hN'o.mem_nhds hyN')).differentiableAt (by simp)
  have hdx : fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) β p) z0 d =
      fderiv ℝ (chart 𝕍 p ∘ Ψ α) (graphPt y (ξ (t, y)))
        (fderiv ℝ (gsecAK (fun z => ξ (t, z))) y c) := by
    calc fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) β p) z0 d
        = fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) β p) z0
            (fderiv ℝ (diffeoRep 𝔼 (ψ t) α β) y c) := by rw [hc']
      _ = fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) β p ∘ diffeoRep 𝔼 (ψ t) α β) y c := by
          rw [fderiv_comp y hXd' hρ]; rfl
      _ = fderiv ℝ ((chart 𝕍 p ∘ Ψ α) ∘ gsecAK (fun z => ξ (t, z))) y c := by
          rw [← hevy.fderiv_eq]
      _ = _ := by rw [fderiv_comp y hTd' hXd]; rfl
  have hTinj : Function.Injective (fderiv ℝ (chart 𝕍 p ∘ Ψ α) (graphPt y (ξ (t, y)))) := by
    obtain ⟨Bm, hB1, -⟩ := jac_inv_obW hdim hD hΨ hw0
    exact gf_inj_of_linv hB1
  have hvec : vertL (dtW ξ T (t, y)) =
      κ • velH (D.d α) (gsecAK (fun z => ξ (t, z))) y +
        fderiv ℝ (gsecAK (fun z => ξ (t, z))) y c := by
    apply hTinj
    rw [map_add, map_smul, ← hvel, ← hdx]
    exact hmain
  have hres := eq_pot_of_vert_eq (hD.darboux α) hLX (fun z hz => (hG t ht z (hN'B hz)).1) hyN' hζd hvec
  rw [hres]
  rfl

/-- info: 'CWFlow.AK.dtW_gauge_eqAKS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dtW_gauge_eqAKS

/-- **Evolution of the gauge section** for a flow (`κ = 1`): `∂ₜξ = D(potH (D.d α) Γ_t)`. -/
theorem dtW_gauge_eqAK (hdim : Fintype.card ι = n + n) {A : AKMfd ι N} (hA : IsAKMfd A) {F : M → N}
    {D : CotDarboux n M} {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N} (hD : IsCotDarboux D)
    (hΨ : IsWeinsteinFamily A F D Ψ) {T : ℝ} (hT : 0 < T) {Φ : ℝ → M → N}
    (hΦ : IsFlowAK (n := n) A T Φ) {ψ : ℝ → M → M}
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ q.1 q.2)
      (Icc 0 T ×ˢ univ))
    {α : M} {B : Set 𝔼} (hB : IsOpen B) (hBU : B ⊆ (chart 𝔼 α).target)
    {ξ : ℝ × 𝔼 → (𝔼 →L[ℝ] ℝ)} (hξ : ContDiffOn ℝ ∞ ξ (Icc 0 T ×ˢ B))
    (hG : ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ B, graphPt y (ξ (t, y)) ∈ D.O α ∧
      Φ t (ψ t ((chart 𝔼 α).symm y)) = Ψ α (graphPt y (ξ (t, y))))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {y : 𝔼} (hy : y ∈ B) (a : 𝔼) :
    dtW ξ T (t, y) a = fderiv ℝ (potH (D.d α) (fun z => graphPt z (ξ (t, z)))) y a := by
  have h := dtW_gauge_eqAKS hdim hA hD hΨ (κ := 1) hT hΦ.toS hψ hB hBU hξ hG ht hy a
  rw [h, one_mul]

/-- info: 'CWFlow.AK.dtW_gauge_eqAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dtW_gauge_eqAK

end CWFlow.AK
