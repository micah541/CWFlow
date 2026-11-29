import CWFlow.Hairclip.U1P.U1W
import CWFlow.Hairclip.EI.SupsReg

/-!
# WP-19: the bridge U-1 → `EIReg`, and the `v`-fields of `U1Concl`

Records `writeup/lean_wp/WP19/`. RC3 F-2 (= RC2 E-2): `EIS.EIReg` (the regularity hypothesis of the `E_I` lemma,
`EIS/Hyp.lean`) asks for `w ∈ C⁴` on `(−1, 61)`. For the chart function `C.uC` of `Chart.lean` (cut off and extended
by `0`, `C^∞` on `T × ℝ`) every slice `w(τ, ·)`, `τ ∈ [τ₁, τ′]`, satisfies `EIReg D (BU1 S)` exactly as stated
(`eiReg_slice`); no statement is changed and no congruence lemma is needed.

From it, with WP-21d's `EI.reg_jet4_v`, `v_jet_zero_left/right`: the fields `v_jet4`, `v_ends` of `U1Concl`; `v4_bdd`
(uniform in `τ`) by the Leibniz bound with uniform jet bounds of `w`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp

theorem zB_BU1 (S : Shrinker) : xIR0 ∈ BU1 S ∧ xIR1 ∈ BU1 S ∧ xOR0 ∈ BU1 S ∧ xOR1 ∈ BU1 S := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · unfold BU1; simp [BU1pos]

namespace PathChart

variable {S : Shrinker} {D : SlowData5} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {𝒪 : Set P4}
  {Aa Ab Aβ : P4 → ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ}
  (C : PathChart S D.toSlowData I γ θtip 𝒪 Aa Ab Aβ t lam xi α τ₁ τ')
  (H : U1Hyp S D I γ θtip 𝒪 Aa Ab Aβ t lam xi α τ₁ τ')
include C H

/-- The slice `w(τ, ·)`. -/
abbrev wsl (τ : ℝ) : ℝ → ℝ := fun y => C.w (τ, y)

omit H in
theorem wsl_contDiffAt4 {τ : ℝ} (hτ : τ ∈ C.T) (x : ℝ) : ContDiffAt ℝ 4 (C.wsl τ) x := by
  show ContDiffAt ℝ 4 (fun y => C.w (τ, y)) x
  rw [C.w_slice τ]
  exact (((contDiffAt_slice C.Om_open C.uC_sm (⟨hτ, mem_univ x⟩ : (τ, x) ∈ C.Om)).of_le
    (Lift.natCast_le_infty 4)).sub (contDiffAt_const.mul (contDiffAt_psi3_le4 le_rfl x))).sub
    (contDiffAt_const.mul (contDiffAt_h2_le4 le_rfl x))

/-- `w(τ, ·)` is even on `[−60, 60]`. -/
theorem wsl_even {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') {y : ℝ} (hy : y ∈ Icc (-XS) XS) : C.wsl τ (-y) = C.wsl τ y := by
  show C.uC (τ, -y) - α τ * D.psi3 (-y) - α τ ^ 2 * D.h2 (-y) = C.uC (τ, y) - α τ * D.psi3 y - α τ ^ 2 * D.h2 y
  rw [C.f_u_even H (τ, y) ⟨hτ, hy⟩, D.psi3_even, D.h2_even]

/-- **U-1 → `EIReg`** for every slice (RC3 F-2). -/
theorem eiReg_slice {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') : EIS.EIReg D.toSlowData (BU1 S) (C.wsl τ) := by
  obtain ⟨M, hM⟩ := C.f_w_d5_bdd H
  obtain ⟨M2, hM2⟩ := D.psi3_jet_bound S 5
  obtain ⟨M3, hM3⟩ := D.h2_jet_bound S 5
  have h60 : ∀ x ∈ Icc (0 : ℝ) 60, x ∈ Icc (-XS) XS := fun x hx =>
    ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
  have h60' : ∀ x ∈ Icc (0 : ℝ) 60, x ∈ Icc (-60 : ℝ) 60 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ), C.wsl τ (-y) = C.wsl τ y :=
    Filter.eventually_of_mem (Icc_mem_nhds (by norm_num [XS]) (by norm_num [XS])) fun y hy => C.wsl_even H hτ hy
  refine ⟨fun x _ => (C.wsl_contDiffAt4 (C.Icc_T hτ) x).contDiffWithinAt,
    fun x _ hB => (C.slice_contDiffAt H (C.Icc_T hτ) hB).of_le (Lift.natCast_le_infty 5),
    ⟨M, fun x hx hB => hM (τ, x) ⟨hτ, h60 x hx⟩ hB⟩,
    fun x _ hB => ⟨(D.psi3_contDiffAt hB).of_le (Lift.natCast_le_infty 5),
      (D.h2_contDiffAt hB).of_le (Lift.natCast_le_infty 5)⟩,
    ⟨max M2 M3, fun x hx hB => ⟨(hM2 x (h60' x hx) hB).trans (le_max_left _ _),
      (hM3 x (h60' x hx) hB).trans (le_max_right _ _)⟩⟩, zB_BU1 S, ?_, ?_⟩
  · rw [← iteratedDeriv_one]; exact iteratedDeriv_odd_zero hev (by decide)
  · exact iteratedDeriv_odd_zero hev (by decide)

/-! ### The `v`-fields -/

theorem f_v_jet4 : ∀ τ ∈ Icc τ₁ τ',
    K6.Jet4 xIR0 xOR1 (BU1 S) (fun x => dxk 0 (vFun C.w) (τ, x))
      (fun x => dxk 1 (vFun C.w) (τ, x)) (fun x => dxk 2 (vFun C.w) (τ, x))
      (fun x => dxk 3 (vFun C.w) (τ, x)) (fun x => dxk 4 (vFun C.w) (τ, x)) :=
  fun τ hτ => EI.reg_jet4_v (C.eiReg_slice H hτ)

theorem f_v_ends : ∀ τ ∈ Icc τ₁ τ', ∀ j ≤ 3,
    dxk j (vFun C.w) (τ, xIR0) = 0 ∧ dxk j (vFun C.w) (τ, xOR1) = 0 :=
  fun τ hτ _ hj => ⟨EI.v_jet_zero_left (C.eiReg_slice H hτ) hj, EI.v_jet_zero_right (C.eiReg_slice H hτ) hj⟩

/-- Uniform jet bounds of `w` on `[0, 60]` off `B`, `j ≤ 5`. -/
theorem w_jet_bound_unif (j : ℕ) (hj : j ≤ 5) :
    ∃ G : ℝ, ∀ τ ∈ Icc τ₁ τ', ∀ x ∈ Icc (0 : ℝ) 60, x ∉ BU1 S → |iteratedDeriv j (C.wsl τ) x| ≤ G := by
  have h60 : ∀ x ∈ Icc (0 : ℝ) 60, x ∈ Icc (-XS) XS := fun x hx =>
    ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
  rcases Nat.lt_or_ge j 5 with hj4 | hj5
  · obtain ⟨G, hG⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (rect τ₁ τ')).exists_bound_of_continuousOn
      (C.f_w_cont H j (by omega)).1
    refine ⟨G, fun τ hτ x hx _ => ?_⟩
    have h := hG (τ, x) ⟨hτ, h60 x hx⟩
    rw [Real.norm_eq_abs] at h
    exact h
  · obtain rfl : j = 5 := le_antisymm hj hj5
    obtain ⟨M, hM⟩ := C.f_w_d5_bdd H
    exact ⟨M, fun τ hτ x hx hB => hM (τ, x) ⟨hτ, h60 x hx⟩ hB⟩

theorem f_v4_bdd : ∃ M : ℝ, ∀ τ ∈ Icc τ₁ τ', ∀ x ∈ Icc xIR0 xOR1, x ∉ BU1 S →
    |dxk 4 (vFun C.w) (τ, x)| ≤ M := by
  choose Z hZ using EI.zeta_jet_bound
  have hG : ∀ j : ℕ, ∃ G : ℝ, j ≤ 5 → ∀ τ ∈ Icc τ₁ τ', ∀ x ∈ Icc (0 : ℝ) 60, x ∉ BU1 S →
      |iteratedDeriv j (C.wsl τ) x| ≤ G := by
    intro j
    by_cases hj : j ≤ 5
    · obtain ⟨G, hG⟩ := C.w_jet_bound_unif H j hj; exact ⟨G, fun _ => hG⟩
    · exact ⟨0, fun h' => absurd h' hj⟩
  choose G hG using hG
  refine ⟨∑ i ∈ Finset.range (4 + 1), ((4 : ℕ).choose i : ℝ) * Z i * G (4 - i + 1), fun τ hτ x hx hB => ?_⟩
  have hR := C.eiReg_slice H hτ
  have hx' : x ∈ Ioo (-1 : ℝ) 61 := ⟨by unfold xIR0 at hx; linarith [hx.1], by unfold xOR1 at hx; linarith [hx.2]⟩
  have hx0 : x ∈ Icc (0 : ℝ) 60 := ⟨by unfold xIR0 at hx; linarith [hx.1], by unfold xOR1 at hx; linarith [hx.2]⟩
  have h5 : ContDiffAt ℝ (4 + 1 : ℕ) (C.wsl τ) x := by exact_mod_cast hR.w5 x hx' hB
  show |iteratedDeriv 4 (vOf (C.wsl τ)) x| ≤ _
  rw [EI.vOf_eq]
  refine EI.abs_iteratedDeriv_mul_le_of_bounds (EI.contDiffAt_zeta (EI.reg_zetaReg hR hB) 4)
    (EI.contDiffAt_deriv_of_succ (by exact_mod_cast h5)) Z (fun i => G (i + 1))
    (fun i _ => hZ i x (EI.reg_zetaReg hR hB)) (fun i hi => ?_)
  rw [← iteratedDeriv_succ']
  exact hG (i + 1) (by omega) τ hτ x hx0 hB

end PathChart

end CWFlow.Hairclip.U1P
