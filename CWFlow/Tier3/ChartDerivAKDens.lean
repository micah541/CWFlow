import CWFlow.Tier3.ChartDerivAKJets
import CWFlow.Tier3.ImmTensorsAKComp

/-!
# The energy density of `F` along a parametrization, in the scaled net chart (tier 3, P14j second half)

`densAtAK_eq_scaledY`: for `(s, y)` in the good set of the chart `(pk, Υ)` at scale `r`,

  `densAtAK A (eDensH · · l) (Φ s) σ y = (eFacAK r n l)⁻¹ * eDensH (scPull (A.d pk) r Υ) (Y s) l y`,

where `Y s = Υ⁻¹ ∘ chart pk ∘ Φ s ∘ σ` (`Yfam`) and `eFacAK r n l = (c⁻¹)^(l+3) c² (√c)ⁿ`, `c = (r²)⁻¹`
(`eDensH_scaleAK`, `eDensH_target`, `densAtAK_eq_chart`).
-/

open Set Function Metric TopologicalSpace
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

/-- The factor `eDensH (scaleAK c d) X l = eFacAK * eDensH d X l` for `c = (r²)⁻¹`. -/
def eFacAK (r : ℝ) (n l : ℕ) : ℝ :=
  ((r ^ 2)⁻¹)⁻¹ ^ (l + 3) * ((r ^ 2)⁻¹) ^ 2 * Real.sqrt ((r ^ 2)⁻¹) ^ n

theorem eFacAK_pos {r : ℝ} (hr : 0 < r) (n l : ℕ) : 0 < eFacAK r n l := by
  unfold eFacAK
  have hc : 0 < (r ^ 2)⁻¹ := inv_pos.2 (pow_pos hr 2)
  positivity

section Dens

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {Φ : ℝ → M → N} {I : Set ℝ}
  {B : Set (EuclideanSpace ℝ (Fin n))} {σ : EuclideanSpace ℝ (Fin n) → M}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem densAtAK_eq_scaledY (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hΦ : IsFlowAKM (n := n) A I Φ) (hσ : IsParam (ide n) B σ) {r : ℝ} (hr : 0 < r) {pk : N}
    {Υ : 𝕎 → 𝕍} (hOK : NetChartOKS A r pk Υ) {s : ℝ} (hs : s ∈ I) {y : 𝔼}
    (hsy : (s, y) ∈ GoodSet I B Φ σ pk Υ) (l : ℕ) :
    densAtAK A (fun d X => eDensH d X l) (Φ s) σ y =
      (eFacAK r n l)⁻¹ * eDensH (scPull (n := n) (A.d pk) r Υ) (fun y' => Yfam Φ σ pk Υ (s, y')) l y := by
  set c : ℝ := (r ^ 2)⁻¹ with hcdef
  have hc : 0 < c := inv_pos.2 (pow_pos hr 2)
  have hGo := isOpen_GoodSet hΦ hσ hOK (r := r) (p := pk) (Υ := Υ)
  have hΩo : IsOpen {y : 𝔼 | (s, y) ∈ GoodSet I B Φ σ pk Υ} :=
    hGo.preimage (continuous_const.prodMk continuous_id)
  have hX : IsLagH (A.d pk) (chart (EuclideanSpace ℝ ι) pk ∘ Φ s ∘ σ)
      {y | (s, y) ∈ GoodSet I B Φ σ pk Υ} :=
    ia_isLagH_mono (ia_isLagH_param (hΦ.imm s hs) hσ pk) hΩo (fun y hy => ⟨hy.1.1.2, hy.1.2⟩)
  have hXO : ∀ x ∈ {y : 𝔼 | (s, y) ∈ GoodSet I B Φ σ pk Υ},
      (chart (EuclideanSpace ℝ ι) pk ∘ Φ s ∘ σ) x ∈ (chart (EuclideanSpace ℝ ι) pk).target :=
    fun x hx => (chart (EuclideanSpace ℝ ι) pk).map_source hx.1.2
  have hXΥ : ∀ x ∈ {y : 𝔼 | (s, y) ∈ GoodSet I B Φ σ pk Υ},
      (chart (EuclideanSpace ℝ ι) pk ∘ Φ s ∘ σ) x ∈ Υ '' ball (0 : 𝕎) 10 := fun x hx => hx.2
  have hY := cgf_isLagH_Y hA hΦ hσ hOK hs
  set g := invFunOn Υ (ball (0 : 𝕎) 10) with hg
  have hYB : ∀ x ∈ {y : 𝔼 | (s, y) ∈ GoodSet I B Φ σ pk Υ},
      Yfam Φ σ pk Υ (s, x) ∈ ball (0 : 𝕎) 10 := fun x hx => (invFunOn_pos hx.2).1
  have hinv : ∀ w ∈ ball (0 : 𝕎) 10, ∃ B : Matrix (Fin n ⊕ Fin n) ι ℝ,
      B * jacW Υ w = 1 ∧ jacW Υ w * B = 1 := fun w hw => hinv_scPull (n := n) hdim hOK.darboux hw
  have hAKsc : IsAK (scaleAK c (A.d pk)) (chart (EuclideanSpace ℝ ι) pk).target :=
    isAK_scaleAK hc (hA.isAK pk)
  have hpb := (isAK_pullData hAKsc isOpen_ball hOK.smooth hOK.maps_target hinv).2
  have hev : (Υ ∘ fun y' => Yfam Φ σ pk Υ (s, y')) =ᶠ[nhds y]
      (chart (EuclideanSpace ℝ ι) pk ∘ Φ s ∘ σ) := by
    filter_upwards [hΩo.mem_nhds hsy] with x hx
    exact (invFunOn_pos hx.2).2
  have e1 := densAtAK_eq_chart (isNatDensAK_eDensH l) hA (hΦ.imm s hs) hσ hsy.1.1.2 hsy.1.2
  have e2 := eDensH_target hOK.darboux.toIsAK hAKsc hOK.smooth hOK.maps_target hpb hinv hΩo
    hY.smooth hYB l hsy
  have e3 := eDensH_scaleAK hc (hA.isAK pk) hX hXO l hsy
  have e4 := eDensH_congr (d := scaleAK c (A.d pk)) hev l
  have hF : eFacAK r n l = c⁻¹ ^ (l + 3) * c ^ 2 * Real.sqrt c ^ n := rfl
  rw [e1, hF]
  have hFpos : 0 < c⁻¹ ^ (l + 3) * c ^ 2 * Real.sqrt c ^ n := by positivity
  rw [← e2, e4, e3]
  field_simp

end Dens

end CWFlow.AK
