import CWFlow.Tier3.GaugeTermH
import CWFlow.Tier3.PotReparamH
import CWFlow.Tier3.EvolPointwiseH
import CWFlow.Extension.ChartGraphEvol

/-!
# Auxiliary facts for the chart graph evolution on a net chart (tier 3, P14j second half)

* `KstdH n`: the standard compact set of low-order data (`‖x‖ ≤ 3`, `‖ζ₁‖ ≤ 1`, `‖ζ₂‖ ≤ 1`, `‖ζ₃‖ ≤ 2`),
  contained in `UH n (ball 0 10)`; `AstdP`: the open set of jets containing the admissible ones of the standard shape.
* Translation: `potH d (y₀ + graphH ψ) z = potSymH d (jp N ψ(· − h) (z + h))` for a horizontal offset `y₀`
  with `h = hpartS y₀` (`potH_shift_graphH`), and the corresponding facts for jets.
* `cgeA_jet_bounds`: low jets of the chart function at `t₀`.
-/

open Set Metric MeasureTheory
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-! ### The horizontal part (copy of `CoverAKVol.hpart`, which lives in the other import world) -/

/-- The horizontal part of a point of `ℝ^{2n}`. -/
def hpartS (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun a => y (Sum.inl a))

theorem norm_hpartS_le (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ‖hpartS y‖ ≤ ‖y‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp only [hpartS, PiLp.toLp_apply]
  have : 0 ≤ ∑ a : Fin n, ‖y (Sum.inr a)‖ ^ 2 := Finset.sum_nonneg fun a _ => by positivity
  linarith

theorem norm_wPtS_sq (q : QH n) : ‖wPt q‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2.1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  congr 1
  simp only [wPt, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
  rw [PiLp.norm_sq_eq_of_L2]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)).symm _ _ fun a => ?_
  have : (Equiv.funUnique (Fin 1) (Fin n)).symm a = ![a] := by
    funext i; fin_cases i; rfl
  rw [this]
  simp

/-! ### The standard compact set of low-order data -/

/-- The standard compact set of low-order data. -/
def KstdH (n : ℕ) : Set (QH n) :=
  {q | ‖q.1‖ ≤ 3 ∧ ‖q.2.1‖ ≤ 1 ∧ ‖q.2.2.1‖ ≤ 1 ∧ ‖q.2.2.2‖ ≤ 2}

theorem isCompact_KstdH : IsCompact (KstdH n) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine IsClosed.inter (isClosed_le (continuous_norm.comp continuous_fst) continuous_const)
      (IsClosed.inter (isClosed_le (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const) (IsClosed.inter (isClosed_le (continuous_norm.comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))) continuous_const)
        (isClosed_le (continuous_norm.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))) continuous_const)))
  · refine (Metric.isBounded_closedBall (x := (0 : QH n)) (r := 3)).subset ?_
    rintro q ⟨h1, h2, h3, h4⟩
    simp only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨h1, h2.trans (by norm_num), h3.trans (by norm_num), h4.trans (by norm_num)⟩

theorem KstdH_subset_UH : KstdH n ⊆ UH n (ball (0 : 𝕎) 10) := by
  rintro q ⟨h1, h2, -, -⟩
  show wPt q ∈ ball (0 : 𝕎) 10
  rw [mem_ball_zero_iff]
  have := norm_wPtS_sq q
  nlinarith [norm_nonneg (wPt q), norm_nonneg q.1, norm_nonneg q.2.1]

/-- The open set of jets whose low part is strictly inside the standard shape. -/
def AstdP (n N : ℕ) : Set (P n N) :=
  {p | ‖(lowH p : QH n).2.1‖ < 1 ∧ ‖(lowH p : QH n).2.2.1‖ < 1 ∧ ‖(lowH p : QH n).2.2.2‖ < 2 ∧
    ‖p.2 0‖ < 4}

theorem isOpen_AstdP : IsOpen (AstdP n N) := by
  have hl : Continuous fun p : P n N => (lowH p : QH n) := (lowH (n := n) (N := N)).continuous
  refine IsOpen.inter (isOpen_lt (continuous_norm.comp (continuous_fst.comp (continuous_snd.comp hl)))
    continuous_const) (IsOpen.inter (isOpen_lt (continuous_norm.comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hl)))) continuous_const)
    (IsOpen.inter (isOpen_lt (continuous_norm.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hl)))) continuous_const)
    (isOpen_lt (continuous_norm.comp ((continuous_apply 0).comp continuous_snd)) continuous_const)))

theorem AstdP_subset_adm {p : P n N} (hp : p ∈ AstdP n N) (hx : ‖p.1‖ ≤ 3) :
    p ∈ admSetH n N (KstdH n) 4 :=
  ⟨⟨by simpa [lowH] using hx, hp.1.le, hp.2.1.le, hp.2.2.1.le⟩, hp.2.2.2.le⟩

/-! ### Translation -/

theorem hpartS_inl (y : 𝕎) (a : Fin n) : hpartS y a = y (Sum.inl a) := rfl

theorem fderiv_shift_sub (ψ : 𝔼 → ℝ) (h u : 𝔼) :
    fderiv ℝ (fun w => ψ (w - h)) (u + h) = fderiv ℝ ψ u := by
  have h2 : (fun w => ψ (w - h)) = fun w => ψ (w + -h) := by
    funext w; rw [sub_eq_add_neg]
  rw [h2, fderiv_comp_add_right (𝕜 := ℝ) (f := ψ) (-h)]
  congr 1
  abel

theorem graphH_shift {y₀ : 𝕎} (hy₀ : ∀ a, y₀ (Sum.inr a) = 0) (ψ : 𝔼 → ℝ) (u : 𝔼) :
    y₀ + graphH ψ u = graphH (fun w => ψ (w - hpartS y₀)) (u + hpartS y₀) := by
  ext (a | a)
  · simp [graphH, hpartS_inl]; ring
  · simp [graphH, hy₀ a, fderiv_shift_sub]

theorem jet_shift_sub (ψ : 𝔼 → ℝ) (h : 𝔼) (m : ℕ) (u : 𝔼) :
    jet m (fun w => ψ (w - h)) (u + h) = jet m ψ u := by
  unfold jet
  rw [iteratedFDeriv_comp_sub' (n := m) (f := ψ) (a := h)]
  simp

theorem jp_shift_fst (ψ : 𝔼 → ℝ) (h u : 𝔼) :
    (jp N (fun w => ψ (w - h)) (u + h)).1 = u + h := rfl

theorem potH_shift_graphH {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {ψ : 𝔼 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {y₀ : 𝕎} (hy₀ : ∀ a, y₀ (Sum.inr a) = 0) (hN : 4 ≤ N) {z : 𝔼}
    (hz : y₀ + graphH ψ z ∈ O) :
    potH d (fun u => y₀ + graphH ψ u) z =
      potSymH d (jp N (fun w => ψ (w - hpartS y₀)) (z + hpartS y₀)) := by
  set h := hpartS y₀ with hh
  set ψ' : 𝔼 → ℝ := fun w => ψ (w - h) with hψ'
  have hψ'c : ContDiff ℝ ∞ ψ' := hψ.comp (contDiff_id.sub contDiff_const)
  have hfun : (fun u => y₀ + graphH ψ u) = (graphH ψ') ∘ (fun u => u + h) := by
    funext u; exact graphH_shift hy₀ ψ u
  have hmem : graphH ψ' (z + h) ∈ O := by rw [← graphH_shift hy₀ ψ z]; exact hz
  have hV := isOpen_graphH_preimage hd.isOpen hψ'c
  have hL : IsLagH d (graphH ψ') {y | graphH ψ' y ∈ O} :=
    isLagH_graphH hd hV hψ'c.contDiffOn (fun y hy => hy)
  have hτ : ContDiffOn ℝ ∞ (fun u : 𝔼 => u + h) {u | graphH ψ' (u + h) ∈ O} :=
    (contDiff_id.add contDiff_const).contDiffOn
  have hNo : IsOpen {u : 𝔼 | graphH ψ' (u + h) ∈ O} :=
    hV.preimage (continuous_id.add continuous_const)
  have hdet : ∀ u ∈ {u : 𝔼 | graphH ψ' (u + h) ∈ O}, (fderiv ℝ (fun u : 𝔼 => u + h) u).det ≠ 0 := by
    intro u _
    rw [fderiv_add_const, fderiv_id']
    simp [ContinuousLinearMap.det]
  rw [hfun, potH_comp hd.toIsAK hL (fun y hy => hy) hNo hτ (fun u hu => hu) hdet hmem]
  exact potH_graphH_eq_potSymH hd hψ'c hN hmem

/-! ### Jets at the initial time -/

theorem jet_sub_const_at {g : 𝔼 → ℝ} {x : 𝔼} (hg : ContDiffAt ℝ ∞ g x) (c : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    jet j (fun v => g v - c) x = jet j g x := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hgi : ContDiffAt ℝ ((i + 1 : ℕ) : WithTop ℕ∞) g x :=
    hg.of_le (by exact_mod_cast le_top)
  have hc : ContDiffAt ℝ ((i + 1 : ℕ) : WithTop ℕ∞) (fun _ : 𝔼 => c) x :=
    contDiffAt_const
  have h := iteratedFDeriv_sub_apply hgi hc
  unfold jet
  have h1 : (fun v => g v - c) = g - fun _ => c := rfl
  rw [h1, h, iteratedFDeriv_succ_const]
  simp

/-- The jets of the chart function at `t₀`, in the ball of radius `4`. -/
theorem cgeA_jet_bounds {c₀ K₃ : ℝ} (hc₀ : c₀ ≤ 1 / 100) (hK₃ : K₃ ≤ 1)
    {φ₀ : 𝔼 → ℝ} (hφ : ContDiffOn ℝ ∞ φ₀ (ball (0 : 𝔼) 6))
    (hgr : ∀ x ∈ ball (0 : 𝔼) 6, ‖jet 2 φ₀ x‖ ≤ c₀ ∧ ‖gradE φ₀ x‖ ≤ 1 / 2)
    (hK : ∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 φ₀ x‖ ≤ K₃) :
    ∀ x ∈ closedBall (0 : 𝔼) 4,
      ‖jet 0 (fun v => φ₀ v - φ₀ 0) x‖ < 4 ∧ ‖jet 1 (fun v => φ₀ v - φ₀ 0) x‖ < 1 ∧
      ‖jet 2 (fun v => φ₀ v - φ₀ 0) x‖ < 1 ∧ ‖jet 3 (fun v => φ₀ v - φ₀ 0) x‖ < 2 := by
  intro x hx
  have hx6 : x ∈ ball (0 : 𝔼) 6 := closedBall_subset_ball (by norm_num) hx
  have hx4 : ‖x‖ ≤ 4 := by simpa using hx
  have hcd : ContDiffAt ℝ ∞ φ₀ x := hφ.contDiffAt (isOpen_ball.mem_nhds hx6)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_jet_zero, Real.norm_eq_abs]
    have hb : ∀ y ∈ closedBall (0 : 𝔼) 4, ‖fderiv ℝ φ₀ y‖ ≤ 1 / 2 := by
      intro y hy
      have hy6 : y ∈ ball (0 : 𝔼) 6 := closedBall_subset_ball (by norm_num) hy
      exact (cge_norm_fderiv_le _ _).trans (hgr y hy6).2
    have hd : ∀ y ∈ closedBall (0 : 𝔼) 4, DifferentiableAt ℝ φ₀ y := fun y hy =>
      ((hφ.contDiffAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball (by norm_num) hy))).differentiableAt (by simp))
    have := (convex_closedBall (0 : 𝔼) 4).norm_image_sub_le_of_norm_fderiv_le hd hb
      (mem_closedBall_self (by norm_num)) hx
    rw [Real.norm_eq_abs] at this
    simp only [sub_zero] at this
    nlinarith [norm_nonneg x]
  · rw [jet_sub_const_at hcd _ 1 le_rfl, cge_norm_jet_one]
    have := (hgr x hx6).2
    linarith
  · rw [jet_sub_const_at hcd _ 2 (by norm_num)]
    have := (hgr x hx6).1
    linarith
  · rw [jet_sub_const_at hcd _ 3 (by norm_num)]
    have := hK x hx6
    linarith

end CWFlow.AK
