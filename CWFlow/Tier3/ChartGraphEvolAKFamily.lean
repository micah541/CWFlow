import CWFlow.Tier3.ChartGraphEvolAKCore
import CWFlow.Tier3.IntAKFlow
import CWFlow.AK.NormalFlowAKAlg
import CWFlow.Tier3.GraphRadiusAKInv
import CWFlow.Tier3.ImmTensorsAKScale

/-!
# A flow of Lagrangian immersions of `M` read in a net chart along a parametrization (tier 3, P14j)

IMPORT NOTE. `CWFlow.AK.Jv` is defined in both `AK/Decomp.lean` and `Tier3/LagFrame.lean`, so the files
`TimeGraphFlowH`, `GaugeTermH`, … (which import `AK.Decomp`) cannot be imported together with
`DarbouxNet`, `ScaledGeom`, `GraphChartAK`, … (which import `LagFrame`). This file therefore lives in the
`Decomp` world and states its hypotheses for a *single net chart* explicitly (`NetChartOKS`, `scPull`), exactly the
fields of `NetProps`/`DarbouxNet.data` (`scaledPull = scPull` by `rfl`).

For a flow `Φ` on an open time set `I` (`IsFlowAKM`), a parametrization `σ` (`IsParam (ide n) B σ`), a chart `p` of
`N`:

* `cgf_contDiffOn`: `(t, y) ↦ chart p (Φ t (σ y))` is smooth where `Φ t (σ y)` lies in the chart source;
* `cgf_hasDerivAt_chart`: its `t`-derivative is `velH (A.d p) (chart p ∘ Φ t ∘ σ) y`;
* `Yfam`: `Υ⁻¹ ∘ chart p ∘ Φ t ∘ σ`, jointly smooth on the open set `GoodSet` (`cgf_contDiffOn_Y`), `IsLagH` for the
  scaled data (`cgf_isLagH_Y`), and `∂ₜ Yfam = ((r²)⁻¹)² • velH (scPull (A.d p) r Υ) (Yfam t)` (`cgf_hasDerivAt_Y`).
-/

open Set Function Metric TopologicalSpace
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Family

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  {A : AKMfd ι N} {Φ : ℝ → M → N} {I : Set ℝ}
  {B : Set (EuclideanSpace ℝ (Fin n))} {σ : EuclideanSpace ℝ (Fin n) → M}

theorem cgf_continuousOn (hΦ : IsFlowAKM (n := n) A I Φ) (hσ : IsParam (ide n) B σ) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => Φ q.1 (σ q.2)) (I ×ˢ B) :=
  hΦ.continuousOn.comp (continuousOn_fst.prodMk (hσ.cont.comp continuousOn_snd (fun q hq => hq.2)))
    (fun q hq => ⟨hq.1, mem_univ _⟩)

theorem cgf_isOpen_source (hΦ : IsFlowAKM (n := n) A I Φ) (hσ : IsParam (ide n) B σ) (p : N) :
    IsOpen ((I ×ˢ B) ∩ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => Φ q.1 (σ q.2)) ⁻¹'
      (chart (EuclideanSpace ℝ ι) p).source) :=
  (cgf_continuousOn hΦ hσ).isOpen_inter_preimage (hΦ.isOpen.prod hσ.isOpen) (isOpen_extChartAt_source p)

theorem cgf_contDiffOn (hΦ : IsFlowAKM (n := n) A I Φ) (hσ : IsParam (ide n) B σ) (p : N) :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => chart (EuclideanSpace ℝ ι) p (Φ q.1 (σ q.2)))
      ((I ×ˢ B) ∩ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => Φ q.1 (σ q.2)) ⁻¹'
        (chart (EuclideanSpace ℝ ι) p).source) := by
  intro q hq
  obtain ⟨t, y⟩ := q
  set z : M := σ y with hz
  have hW := im_isOpen_W (ide n) hσ z
  set S' : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    (I ×ˢ (B ∩ σ ⁻¹' (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source)) ∩
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => Φ q.1 (σ q.2)) ⁻¹'
        (chart (EuclideanSpace ℝ ι) p).source with hS'
  have hS'o : IsOpen S' := by
    have hc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => Φ q.1 (σ q.2))
        (I ×ˢ (B ∩ σ ⁻¹' (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source)) :=
      (cgf_continuousOn hΦ hσ).mono (prod_mono subset_rfl inter_subset_left)
    exact hc.isOpen_inter_preimage (hΦ.isOpen.prod hW) (isOpen_extChartAt_source p)
  have hmem : (t, y) ∈ S' := ⟨⟨hq.1.1, im_mem_W (σ := σ) hq.1.2⟩, hq.2⟩
  have hH : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      ((q.1, chartFwd (ide n) z (σ q.2)) : ℝ × EuclideanSpace ℝ (Fin n))) S' :=
    contDiffOn_fst.prodMk (((hσ.trans_smooth z).comp contDiffOn_snd (fun q hq => hq.1.2)))
  have hmaps : MapsTo (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      ((q.1, chartFwd (ide n) z (σ q.2)) : ℝ × EuclideanSpace ℝ (Fin n))) S'
      (flowDomI (n := n) (ι := ι) I Φ z p) := by
    intro q' hq'
    refine ⟨hq'.1.1, ?_, ?_⟩
    · exact im_chartFwd_mem (ide n) hq'.1.2.2
    · show Φ q'.1 ((chart (EuclideanSpace ℝ (Fin n)) z).symm (chartFwd (ide n) z (σ q'.2))) ∈ (chart (EuclideanSpace ℝ ι) p).source
      rw [chartFwd_ide, (chart (EuclideanSpace ℝ (Fin n)) z).left_inv hq'.1.2.2]
      exact hq'.2
  have hG := (hΦ.smooth z p).comp hH hmaps
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      chart (EuclideanSpace ℝ ι) p (Φ q.1 (σ q.2))) S' :=
    hG.congr fun q' hq' => by
      simp only [Function.comp_apply, flowRepAK]
      rw [chartFwd_ide, (chart (EuclideanSpace ℝ (Fin n)) z).left_inv hq'.1.2.2]
  exact ((h2.contDiffAt (hS'o.mem_nhds hmem))).contDiffWithinAt

/-- The velocity of the chart expression along `σ`. -/
theorem cgf_hasDerivAt_chart (hA : IsAKMfd A) (hΦ : IsFlowAKM (n := n) A I Φ)
    (hσ : IsParam (ide n) B σ) {t : ℝ} (ht : t ∈ I) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ B)
    {p : N} (hp : Φ t (σ y) ∈ (chart (EuclideanSpace ℝ ι) p).source) :
    HasDerivAt (fun s => chart (EuclideanSpace ℝ ι) p (Φ s (σ y)))
      (velH (A.d p) (chart (EuclideanSpace ℝ ι) p ∘ Φ t ∘ σ) y) t := by
  set z : M := σ y with hz
  have hyz : chart (EuclideanSpace ℝ (Fin n)) z (σ y) ∈ chartDomF (n := n) (ι := ι) (Φ t) z p := by
    refine ⟨im_chartFwd_mem (ide n) (mem_extChartAt_source z), ?_⟩
    show Φ t ((chart (EuclideanSpace ℝ (Fin n)) z).symm (chart (EuclideanSpace ℝ (Fin n)) z (σ y))) ∈ (chart (EuclideanSpace ℝ ι) p).source
    rw [(chart (EuclideanSpace ℝ (Fin n)) z).left_inv (mem_extChartAt_source z)]
    exact hp
  have h1 := hΦ.vel t ht z p _ hyz
  have hfun : (fun s => flowRepAK (n := n) (ι := ι) Φ z p (s, chart (EuclideanSpace ℝ (Fin n)) z (σ y))) =
      fun s => chart (EuclideanSpace ℝ ι) p (Φ s (σ y)) := by
    funext s
    simp only [flowRepAK]
    rw [(chart (EuclideanSpace ℝ (Fin n)) z).left_inv (mem_extChartAt_source z)]
  rw [hfun] at h1
  convert h1 using 1
  -- the velocity is invariant under the reparametrization `chartFwd z ∘ σ`
  set τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := chartFwd (ide n) z ∘ σ with hτ
  set V : Set (EuclideanSpace ℝ (Fin n)) :=
    (B ∩ σ ⁻¹' (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source) ∩
      (Φ t ∘ σ) ⁻¹' (chart (EuclideanSpace ℝ ι) p).source with hV
  have hFσ : ContinuousOn (Φ t ∘ σ) B := (hΦ.imm t ht).continuous.comp_continuousOn hσ.cont
  have hVo : IsOpen V :=
    (hFσ.mono inter_subset_left).isOpen_inter_preimage (im_isOpen_W (ide n) hσ z)
      (isOpen_extChartAt_source p)
  have hyW : y ∈ B ∩ σ ⁻¹' (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source :=
    im_mem_W (E := EuclideanSpace ℝ (Fin n)) (σ := σ) hy
  have hyV : y ∈ V := ⟨hyW, hp⟩
  have hev : (chart (EuclideanSpace ℝ ι) p ∘ Φ t ∘ σ) =ᶠ[𝓝 y]
      (chartMap (n := n) (Φ t) z p ∘ τ) := by
    filter_upwards [hVo.mem_nhds hyV] with w hw
    show chart (EuclideanSpace ℝ ι) p (Φ t (σ w)) =
      chart (EuclideanSpace ℝ ι) p (Φ t ((chart (EuclideanSpace ℝ (Fin n)) z).symm
        (chartFwd (ide n) z (σ w))))
    rw [chartFwd_ide, (chart (EuclideanSpace ℝ (Fin n)) z).left_inv hw.1.2]
  have hXl := (hΦ.imm t ht).lag z p
  rw [velH_congr hev]
  have hcomp := velH_comp (hA.isAK p) hXl
    (fun x hx => (chart (EuclideanSpace ℝ ι) p).map_source hx.2) hVo
    (hσ.trans_smooth z |>.mono inter_subset_left)
    (fun w hw => by
      refine ⟨im_chartFwd_mem (ide n) hw.1.2, ?_⟩
      show Φ t ((chart (EuclideanSpace ℝ (Fin n)) z).symm (chartFwd (ide n) z (σ w))) ∈ (chart (EuclideanSpace ℝ ι) p).source
      rw [chartFwd_ide, (chart (EuclideanSpace ℝ (Fin n)) z).left_inv hw.1.2]
      exact hw.2)
    (fun w hw => by rw [im_det_eq_jacM]; exact hσ.trans_det z w hw.1) hyV
  exact hcomp

end Family

/-! ### The scaled net chart -/

section Scaled

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  {A : AKMfd ι N} {Φ : ℝ → M → N} {I : Set ℝ}
  {B : Set (EuclideanSpace ℝ (Fin n))} {σ : EuclideanSpace ℝ (Fin n) → M}

/-- The data pulled back by `Υ` and rescaled by `r⁻²` (this is `scaledPull` of `Tier3/ScaledGeom.lean`, which
cannot be imported together with `AK/Decomp`; `scaledPull d r Υ = scPull d r Υ` by `rfl`). -/
def scPull (d : AKData ι) (r : ℝ) (Υ : 𝕎 → 𝕍) : AKData (Fin n ⊕ Fin n) :=
  pullData (scaleAK ((r ^ 2)⁻¹) d) Υ

/-- The fields of `NetProps` for a single chart `(pk, Υ)` of a net, at scale `r`. -/
structure NetChartOKS (A : AKMfd ι N) (r : ℝ) (pk : N) (Υ : 𝕎 → 𝕍) : Prop where
  maps_target : ∀ w ∈ ball (0 : 𝕎) 10, Υ w ∈ (chart (EuclideanSpace ℝ ι) pk).target
  injOn : InjOn Υ (ball (0 : 𝕎) 10)
  smooth : ContDiffOn ℝ ∞ Υ (ball (0 : 𝕎) 10)
  bijective : ∀ w ∈ ball (0 : 𝕎) 10, Function.Bijective (fderiv ℝ Υ w)
  darboux : IsDarboux (scPull (n := n) (A.d pk) r Υ) (ball (0 : 𝕎) 10)

theorem bilW_smul_matS (c : ℝ) (M : Matrix ι ι ℝ) (u w : 𝕍) : bilW (c • M) u w = c * bilW M u w := by
  simp [bilW_eq_dot, Matrix.smul_mulVec, dotProduct_smul]

theorem hinv_scPull (hdim : Fintype.card ι = n + n) {d' : AKData ι} {r : ℝ} {Υ : 𝕎 → 𝕍}
    (hd : IsDarboux (scPull (n := n) d' r Υ) (ball (0 : 𝕎) 10))
    {y : 𝕎} (hy : y ∈ ball (0 : 𝕎) 10) :
    ∃ B : Matrix (Fin n ⊕ Fin n) ι ℝ, B * jacW Υ y = 1 ∧ jacW Υ y * B = 1 :=
  inv_of_symp hdim (Ω := (scaleAK ((r ^ 2)⁻¹) d').om (Υ y)) (hd.om_can y hy)

theorem isLagH_comp_invS {d : AKData ι} {r : ℝ} {Υ : 𝕎 → 𝕍} {B : Set 𝕎} (hB : IsOpen B)
    (hsm : ContDiffOn ℝ ∞ Υ B) (hbij : ∀ w ∈ B, Function.Bijective (fderiv ℝ Υ w)) (hinj : InjOn Υ B)
    {X : 𝔼 → 𝕍} {Ω : Set 𝔼} (hX : IsLagH d X Ω) (hXΥ : ∀ x ∈ Ω, X x ∈ Υ '' B) :
    IsLagH (scPull (n := n) d r Υ) (invFunOn Υ B ∘ X) Ω := by
  obtain ⟨hopen, hg⟩ := exists_smooth_inverse hB hsm hbij hinj
  have hXd : ∀ x ∈ Ω, DifferentiableAt ℝ X x := fun x hx =>
    (hX.smooth.contDiffAt (hX.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hgd : ∀ x ∈ Ω, DifferentiableAt ℝ (invFunOn Υ B) (X x) := fun x hx =>
    (hg.contDiffAt (hopen.mem_nhds (hXΥ x hx))).differentiableAt (by simp)
  have hDZ : ∀ x ∈ Ω, fderiv ℝ (invFunOn Υ B ∘ X) x =
      (fderiv ℝ (invFunOn Υ B) (X x)).comp (fderiv ℝ X x) := fun x hx =>
    fderiv_comp x (hgd x hx) (hXd x hx)
  have hleft : ∀ x ∈ Ω, ∀ v : 𝕍, fderiv ℝ Υ (invFunOn Υ B (X x)) (fderiv ℝ (invFunOn Υ B) (X x) v) = v := by
    intro x hx v
    have := congrArg (fun f : 𝕍 →L[ℝ] 𝕍 => f v) (fderiv_comp_inverse hB hsm hbij hinj (hXΥ x hx))
    simpa using this
  refine ⟨hX.isOpen, hg.comp hX.smooth hXΥ, ?_, ?_⟩
  · intro x hx
    rw [hDZ x hx]
    have hinjg : Injective (fderiv ℝ (invFunOn Υ B) (X x)) := fun a b h => by
      have := congrArg (fderiv ℝ Υ (invFunOn Υ B (X x))) h
      rwa [hleft x hx, hleft x hx] at this
    exact hinjg.comp (hX.inj x hx)
  · intro x hx a b
    have hΥZ : Υ ((invFunOn Υ B ∘ X) x) = X x := (invFunOn_pos (hXΥ x hx)).2
    have e1 : ∀ u : 𝔼, fderiv ℝ Υ ((invFunOn Υ B ∘ X) x) (fderiv ℝ (invFunOn Υ B ∘ X) x u) =
        fderiv ℝ X x u := by
      intro u
      rw [hDZ x hx]
      exact hleft x hx _
    change bilW ((scPull (n := n) d r Υ).om ((invFunOn Υ B ∘ X) x))
      (fderiv ℝ (invFunOn Υ B ∘ X) x (ebn a)) (fderiv ℝ (invFunOn Υ B ∘ X) x (ebn b)) = 0
    have hom : (scPull (n := n) d r Υ).om ((invFunOn Υ B ∘ X) x) =
        (jacW Υ ((invFunOn Υ B ∘ X) x))ᵀ * (scaleAK ((r ^ 2)⁻¹) d).om (Υ ((invFunOn Υ B ∘ X) x)) *
          jacW Υ ((invFunOn Υ B ∘ X) x) := rfl
    rw [hom, bilW_conj _ _ _ _ _ _ (jacW_mulVec (T := Υ) _ _) (jacW_mulVec (T := Υ) _ _),
      e1, e1, hΥZ]
    have := hX.lag x hx a b
    change bilW ((r ^ 2)⁻¹ • d.om (X x)) _ _ = 0
    rw [bilW_smul_matS]
    have h0 : bilW (d.om (X x)) (fderiv ℝ X x (ebn a)) (fderiv ℝ X x (ebn b)) = 0 := this
    rw [h0, mul_zero]

theorem velH_scPull_chart (hdim : Fintype.card ι = n + n) {d₀ : AKData ι} {O₀ : Set 𝕍}
    (hd₀ : IsAK d₀ O₀) {r : ℝ} (hr : 0 < r) {Υ : 𝕎 → 𝕍}
    (hsm : ContDiffOn ℝ ∞ Υ (ball (0 : 𝕎) 10))
    (hbij : ∀ w ∈ ball (0 : 𝕎) 10, Function.Bijective (fderiv ℝ Υ w))
    (hinj : InjOn Υ (ball (0 : 𝕎) 10)) (hmaps : ∀ w ∈ ball (0 : 𝕎) 10, Υ w ∈ O₀)
    (hdar : IsDarboux (scPull (n := n) d₀ r Υ) (ball (0 : 𝕎) 10))
    {X : 𝔼 → 𝕍} {Ω : Set 𝔼} (hX : IsLagH d₀ X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O₀)
    (hXΥ : ∀ x ∈ Ω, X x ∈ Υ '' ball (0 : 𝕎) 10) {x : 𝔼} (hx : x ∈ Ω) :
    fderiv ℝ (invFunOn Υ (ball (0 : 𝕎) 10)) (X x) (velH d₀ X x) =
      ((r ^ 2)⁻¹) ^ 2 • velH (scPull (n := n) d₀ r Υ) (invFunOn Υ (ball (0 : 𝕎) 10) ∘ X) x := by
  set c : ℝ := (r ^ 2)⁻¹ with hcdef
  have hc : 0 < c := inv_pos.2 (pow_pos hr 2)
  set g := invFunOn Υ (ball (0 : 𝕎) 10) with hg
  have hL : IsLagH (scPull (n := n) d₀ r Υ) (g ∘ X) Ω :=
    isLagH_comp_invS isOpen_ball hsm hbij hinj hX hXΥ
  have hYB : ∀ x ∈ Ω, (g ∘ X) x ∈ ball (0 : 𝕎) 10 := fun x hx => (invFunOn_pos (hXΥ x hx)).1
  have hΥY : ∀ x ∈ Ω, Υ ((g ∘ X) x) = X x := fun x hx => (invFunOn_pos (hXΥ x hx)).2
  have hinv : ∀ w ∈ ball (0 : 𝕎) 10, ∃ B : Matrix (Fin n ⊕ Fin n) ι ℝ,
      B * jacW Υ w = 1 ∧ jacW Υ w * B = 1 := fun w hw => hinv_scPull (n := n) hdim hdar hw
  have hAKsc : IsAK (scaleAK c d₀) O₀ := isAK_scaleAK hc hd₀
  have hpb := (isAK_pullData hAKsc isOpen_ball hsm hmaps hinv).2
  have hev : (Υ ∘ (g ∘ X)) =ᶠ[nhds x] X := by
    filter_upwards [hX.isOpen.mem_nhds hx] with y hy using hΥY y hy
  have h1 := velH_target hdar.toIsAK hAKsc hsm hmaps hpb hinv hL hYB hx
  have h2 := velH_scaleAK hc hd₀ hX hXO hx
  have e1 : velH (scaleAK c d₀) X x = velH (scaleAK c d₀) (Υ ∘ (g ∘ X)) x :=
    (velH_congr (d := scaleAK c d₀) hev).symm
  have h4 : fderiv ℝ Υ ((g ∘ X) x) (velH (scPull (n := n) d₀ r Υ) (g ∘ X) x) =
      c⁻¹ ^ 2 • velH d₀ X x := h1.symm.trans (e1.symm.trans h2)
  have hDΥinj : Function.Injective (fderiv ℝ Υ (g (X x))) := (hbij _ (hYB x hx)).1
  have hgΥ : ∀ u : 𝕎, fderiv ℝ g (X x) (fderiv ℝ Υ (g (X x)) u) = u := by
    intro u
    have hr' := congrArg (fun f : 𝕍 →L[ℝ] 𝕍 => f (fderiv ℝ Υ (g (X x)) u))
      (fderiv_comp_inverse isOpen_ball hsm hbij hinj (hXΥ x hx))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hr'
    exact hDΥinj hr'
  have h3 : velH d₀ X x = c ^ 2 • fderiv ℝ Υ (g (X x)) (velH (scPull (n := n) d₀ r Υ) (g ∘ X) x) := by
    have h4' : fderiv ℝ Υ (g (X x)) (velH (scPull (n := n) d₀ r Υ) (g ∘ X) x) =
        c⁻¹ ^ 2 • velH d₀ X x := h4
    rw [h4', smul_smul]
    have : c ^ 2 * c⁻¹ ^ 2 = 1 := by field_simp
    rw [this, one_smul]
  rw [h3, map_smul, hgΥ]

/-! ### The family `Yfam` -/

/-- `Υ⁻¹ ∘ chart p ∘ Φ t ∘ σ`, as a function of `(t, y)`. -/
def Yfam (Φ : ℝ → M → N) (σ : EuclideanSpace ℝ (Fin n) → M) (p : N) (Υ : 𝕎 → 𝕍)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : 𝕎 :=
  invFunOn Υ (ball (0 : 𝕎) 10) (chart (EuclideanSpace ℝ ι) p (Φ q.1 (σ q.2)))

/-- The part of `I ×ˢ B` mapped into the chart region `chart p ⁻¹ Υ (ball 0 10)`. -/
def GoodSet (I : Set ℝ) (B : Set (EuclideanSpace ℝ (Fin n))) (Φ : ℝ → M → N)
    (σ : EuclideanSpace ℝ (Fin n) → M) (p : N) (Υ : 𝕎 → 𝕍) : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  ((I ×ˢ B) ∩ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => Φ q.1 (σ q.2)) ⁻¹'
      (chart (EuclideanSpace ℝ ι) p).source) ∩
    (fun q : ℝ × EuclideanSpace ℝ (Fin n) => chart (EuclideanSpace ℝ ι) p (Φ q.1 (σ q.2))) ⁻¹'
      (Υ '' ball (0 : 𝕎) 10)

theorem isOpen_GoodSet (hΦ : IsFlowAKM (n := n) A I Φ) (hσ : IsParam (ide n) B σ) {r : ℝ} {p : N}
    {Υ : 𝕎 → 𝕍} (hOK : NetChartOKS A r p Υ) : IsOpen (GoodSet I B Φ σ p Υ) := by
  have hopen : IsOpen (Υ '' ball (0 : 𝕎) 10) :=
    (exists_smooth_inverse isOpen_ball hOK.smooth hOK.bijective hOK.injOn).1
  exact (cgf_contDiffOn hΦ hσ p).continuousOn.isOpen_inter_preimage (cgf_isOpen_source hΦ hσ p) hopen

theorem cgf_contDiffOn_Y (hΦ : IsFlowAKM (n := n) A I Φ) (hσ : IsParam (ide n) B σ) {r : ℝ} {p : N}
    {Υ : 𝕎 → 𝕍} (hOK : NetChartOKS A r p Υ) :
    ContDiffOn ℝ ∞ (Yfam Φ σ p Υ) (GoodSet I B Φ σ p Υ) := by
  have hg := (exists_smooth_inverse isOpen_ball hOK.smooth hOK.bijective hOK.injOn).2
  exact hg.comp ((cgf_contDiffOn hΦ hσ p).mono fun q hq => hq.1) fun q hq => hq.2

theorem cgf_isLagH_Y (hA : IsAKMfd A) (hΦ : IsFlowAKM (n := n) A I Φ) (hσ : IsParam (ide n) B σ)
    {r : ℝ} {p : N} {Υ : 𝕎 → 𝕍} (hOK : NetChartOKS A r p Υ) {t : ℝ} (ht : t ∈ I) :
    IsLagH (scPull (n := n) (A.d p) r Υ) (fun y => Yfam Φ σ p Υ (t, y))
      {y | (t, y) ∈ GoodSet I B Φ σ p Υ} := by
  have hGo := isOpen_GoodSet hΦ hσ hOK (r := r) (p := p) (Υ := Υ)
  have hΩo : IsOpen {y : EuclideanSpace ℝ (Fin n) | (t, y) ∈ GoodSet I B Φ σ p Υ} :=
    hGo.preimage (continuous_const.prodMk continuous_id)
  have h1 := ia_isLagH_mono (ia_isLagH_param (hΦ.imm t ht) hσ p) hΩo (fun y hy => ⟨hy.1.1.2, hy.1.2⟩)
  exact isLagH_comp_invS isOpen_ball hOK.smooth hOK.bijective hOK.injOn h1 (fun y hy => hy.2)

theorem cgf_hasDerivAt_Y (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hΦ : IsFlowAKM (n := n) A I Φ) (hσ : IsParam (ide n) B σ) {r : ℝ} (hr : 0 < r) {p : N}
    {Υ : 𝕎 → 𝕍} (hOK : NetChartOKS A r p Υ) {t : ℝ} (ht : t ∈ I) {y : EuclideanSpace ℝ (Fin n)}
    (hty : (t, y) ∈ GoodSet I B Φ σ p Υ) :
    HasDerivAt (fun s => Yfam Φ σ p Υ (s, y))
      (((r ^ 2)⁻¹) ^ 2 • velH (scPull (n := n) (A.d p) r Υ) (fun y' => Yfam Φ σ p Υ (t, y')) y) t := by
  have hGo := isOpen_GoodSet hΦ hσ hOK (r := r) (p := p) (Υ := Υ)
  have hΩo : IsOpen {y : EuclideanSpace ℝ (Fin n) | (t, y) ∈ GoodSet I B Φ σ p Υ} :=
    hGo.preimage (continuous_const.prodMk continuous_id)
  have hX : IsLagH (A.d p) (chart (EuclideanSpace ℝ ι) p ∘ Φ t ∘ σ)
      {y | (t, y) ∈ GoodSet I B Φ σ p Υ} :=
    ia_isLagH_mono (ia_isLagH_param (hΦ.imm t ht) hσ p) hΩo (fun y hy => ⟨hy.1.1.2, hy.1.2⟩)
  obtain ⟨hopen, hg⟩ := exists_smooth_inverse isOpen_ball hOK.smooth hOK.bijective hOK.injOn
  have hd := cgf_hasDerivAt_chart hA hΦ hσ ht hty.1.1.2 hty.1.2
  have hgd : DifferentiableAt ℝ (invFunOn Υ (ball (0 : 𝕎) 10))
      (chart (EuclideanSpace ℝ ι) p (Φ t (σ y))) :=
    (hg.contDiffAt (hopen.mem_nhds hty.2)).differentiableAt (by simp)
  have h1 := hgd.hasFDerivAt.comp_hasDerivAt t hd
  have h2 := velH_scPull_chart hdim (hA.isAK p) hr hOK.smooth hOK.bijective hOK.injOn
    hOK.maps_target hOK.darboux hX
    (fun x hx => (chart (EuclideanSpace ℝ ι) p).map_source hx.1.2) (fun x hx => hx.2) hty
  exact h1.congr_deriv h2

end Scaled

end CWFlow.AK
