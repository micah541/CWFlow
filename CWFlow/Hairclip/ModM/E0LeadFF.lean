import CWFlow.Hairclip.ModM.E2Mod
import CWFlow.Hairclip.ModM.FFields
import CWFlow.Hairclip.ModM.FFDerive

/-!
# Unit M (M3b, RM5 F-1): lead-exact `E`-row pieces from `NumModFF`

`NumMod.EA*/EB*` lump the `u₀`-part and the `w`-part of `E_kj`. For the E0 lemma the `α`-lead of the `E`-loop
is kept exact, so the `w`-part is needed alone, at certificate size. With `χA₀ = χA₁(u₀)`, `χB₀ = χB₁(u₀)`
(`E2Mod.chiA0/chiB0`) and a test function `f = f_j` with `⟨w̃, f⟩ = 0`:

* `EAw_of_FF`: `|⟨χA₁(u), f⟩ − ⟨χA₀, f⟩| ≤ Pq1_j W₁ + ISq_j S₁ + C_{A0} A ‖f‖`;
* `EBw_of_FF`: `|⟨χB₁(u), f⟩ − ⟨χB₀, f⟩| ≤ Pc1_j W₁ + ISc_j S₁ + C_{B0} A ‖f‖`.

Split: `χA₁(u) − χA₀ = −w̃ + χw′q/α_g(u) + χu₀′q(1/α_g(u) − 1/α_g(u₀))`; the middle term by `row_core` (with zero
`u₀`-part; `pq1`, `isq`, `α_g(u) ≥ AGL`), the last pointwise by `C_{A0}|w̃|` (`NumE0T.drift`) and Cauchy–Schwarz.
Also `EA0_of_FF`, `EB0_of_FF`: `|⟨χA₀, f_j⟩| ≤ e1_j|α|`, `|⟨χB₀, f_j⟩| ≤ e2_j|α|` (`EA_of_FF` at `w = 0`).
Records: `writeup/lean_wp/UNITM_M3b/`.
-/

open Set MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.K6
  CWFlow.Hairclip.Toolkit

variable {S : Shrinker} {D : SlowData}

/-- The two denominators dominate `ag = 1 − |k|(|u₀| + 0.02)` where `|w| ≤ 0.02`. -/
theorem ag_both {k U W : ℝ} (hw : |W| ≤ 0.02) :
    1 - |k| * (|U| + 0.02) ≤ alG k (U + W) ∧ 1 - |k| * (|U| + 0.02) ≤ alG k U := by
  have hk := abs_nonneg k
  constructor
  · have : k * (U + W) ≤ |k| * (|U| + 0.02) :=
      calc k * (U + W) ≤ |k * (U + W)| := le_abs_self _
        _ = |k| * |U + W| := abs_mul _ _
        _ ≤ |k| * (|U| + 0.02) := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) hk
    unfold alG; linarith
  · have : k * U ≤ |k| * (|U| + 0.02) :=
      calc k * U ≤ |k * U| := le_abs_self _
        _ = |k| * |U| := abs_mul _ _
        _ ≤ |k| * (|U| + 0.02) := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg W]) hk
    unfold alG; linarith

/-- The cross term `u₁q(1/α_g(U + W) − 1/α_g(U))` (`a`-row) and `u₁c(…)` (`b`-row), pointwise. -/
theorem cross_le {k U W U1 c ag : ℝ} (hag : 0 < ag) (h1 : ag ≤ alG k (U + W)) (h0 : ag ≤ alG k U) :
    |U1 * c / alG k (U + W) - U1 * c / alG k U| ≤ |c| * |U1| * |k| / ag ^ 2 * |W| := by
  have d1 : 0 < alG k (U + W) := hag.trans_le h1
  have d0 : 0 < alG k U := hag.trans_le h0
  have e : U1 * c / alG k (U + W) - U1 * c / alG k U = U1 * c * (k * W) / (alG k (U + W) * alG k U) := by
    field_simp; unfold alG; ring
  rw [e, abs_div, abs_of_pos (mul_pos d1 d0), abs_mul, abs_mul, abs_mul]
  have hp : ag ^ 2 ≤ alG k (U + W) * alG k U := by
    rw [sq]; exact mul_le_mul h1 h0 hag.le d1.le
  have hn : 0 ≤ |U1| * |c| * (|k| * |W|) := by positivity
  calc |U1| * |c| * (|k| * |W|) / (alG k (U + W) * alG k U) ≤ |U1| * |c| * (|k| * |W|) / ag ^ 2 :=
        div_le_div_of_nonneg_left hn (by positivity) hp
    _ = |c| * |U1| * |k| / ag ^ 2 * |W| := by ring

section rows

variable {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) (F : NumModFF S D C)
  (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hf3 : Continuous D.f3)

include h F hlo hhi hf3

/-- **`w`-part of the `a`-row, lead exact.** -/
theorem EAw_of_FF (j : Fin 3) {B : Finset ℝ} {α : ℝ} {w : ℝ → ℝ} {S1 : ℝ} (he : EBox S α w)
    (hr : EIReg D B w) (hT : NumE0T S D e02C) (h0 : E0Box α w)
    (hs : ∀ x ∈ Icc S.xChi0 S.xChi1, |deriv w x| ≤ S1) (hc : ipRho S (wTilde S w) (fJ S D j) = 0) :
    |ipRho S (chiA1 S D α w) (fJ S D j) - ipRho S (chiA0 S D α) (fJ S D j)|
      ≤ Pq1V C j * (normsOf S w).W1 + ISqV C j * S1 + e02C.CA0 * (normsOf S w).A * nrm S (fJ S D j) := by
  have h1 : ContDiffOn ℝ 1 w (Ioo (-1) 61) := hr.w4.of_le (by norm_num)
  obtain ⟨hX0, hX01, dw, cw, cdw, cg, hg⟩ := row_setting h F hlo hhi hf3 he h1
  have hX1 : 0 ≤ S.xChi1 := hX0.trans hX01
  have cf := (cont_fJ (S := S) hf3 j).continuousOn (s := Icc 0 S.xChi1)
  have cq := (EIMod.continuous_q S).continuousOn (s := Icc 0 S.xChi1)
  have cchi := (cont_chi (S := S)).continuousOn (s := Icc 0 S.xChi1)
  set g : ℝ → ℝ := fun x => alG (S.k x) (uOf D α w x) with hgdef
  have hgne : ∀ x ∈ Icc (0 : ℝ) S.xChi1, g x ≠ 0 := fun x hx => (AGL_pos.trans_le (hg x hx)).ne'
  set p1 : ℝ → ℝ := fun x => S.chi x * (deriv w x * S.q x / g x) with hp1
  have cp1 : ContinuousOn p1 (Icc 0 S.xChi1) := cchi.mul ((cdw.mul cq).div cg hgne)
  have gp1 : GA S.xChi1 p1 := GA.of_cont cp1
  have hα : |α| ≤ 2.5e-4 := h0.1
  have gA1 : GA S.xChi1 (chiA1 S D α w) := ga_chiA1 hlo hr hT (by norm_num [e02C]) h0
  have gA0 : GA S.xChi1 (chiA0 S D α) := ga_chiA0 hlo hT (by norm_num [e02C]) hα
  have gwt : GA S.xChi1 (wTilde S w) := GA.of_cont (cont_wTilde hlo hr)
  have gf : GA S.xChi1 (fJ S D j) := GA.of_cont cf
  set p2 : ℝ → ℝ := fun x => chiA1 S D α w x - chiA0 S D α x + wTilde S w x - p1 x with hp2
  have gp2 : GA S.xChi1 p2 := ((gA1.sub gA0).add gwt).sub gp1
  -- linear split
  have esp : ipRho S (chiA1 S D α w) (fJ S D j) - ipRho S (chiA0 S D α) (fJ S D j)
      = ipRho S p1 (fJ S D j) + ipRho S p2 (fJ S D j) := by
    have e1 : (fun x => p1 x + p2 x) = fun x => 1 * chiA1 S D α w x + (-1) * chiA0 S D α x + 1 * wTilde S w x := by
      funext x; simp only [hp2]; ring
    have l := ipRho_lin3 hhi gA1 gA0 gwt gf 1 (-1) 1
    rw [← e1, ipRho_add hhi gp1 gp2 gf, hc] at l
    linarith
  rw [esp]
  -- p1: row_core with zero u₀-part
  have rc := row_core (pa := fun _ => (0 : ℝ)) (al := (0 : ℝ)) (Ga := fun _ => (0 : ℝ)) hX0 hX01 AGL_pos cf
    continuousOn_const cq cg cchi cdw continuousOn_const hg (fun x _ => chi_mem01 x)
    (fun x hx => S.chi_of_le hx.2) (fun x _ => by simp) hs
  have ep1 : ipRho S p1 (fJ S D j)
      = ∫ x in (0 : ℝ)..S.xChi1, rho x * (S.chi x * (deriv w x * S.q x / g x)) * fJ S D j x := by
    unfold ipRho; refine intervalIntegral.integral_congr fun x _ => ?_; simp only [hp1]
  obtain ⟨-, n2, -, -, -, -, -, -, -, -⟩ := vec_nn h j
  have hW1 := wl2_dw_le_W1 hlo hhi h1
  have hP := wl2_le_of_sq_le (W := rho) (a := 0) (b := S.xChi0) (f := fun x => S.q x * fJ S D j x / AGL) n2 (F.pq1 j)
  have hS1 : 0 ≤ S1 := (abs_nonneg _).trans (hs S.xChi0 ⟨le_rfl, hX01⟩)
  have t2 := mul_le_mul hW1 hP (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have t3 := mul_le_mul_of_nonneg_left (F.isq j) hS1
  have b1 : |ipRho S p1 (fJ S D j)| ≤ Pq1V C j * (normsOf S w).W1 + ISqV C j * S1 := by
    rw [ep1]; simp only [abs_zero, zero_mul, zero_add] at rc ⊢
    linarith [mul_comm (Pq1V C j) (normsOf S w).W1, mul_comm (ISqV C j) S1]
  -- p2: pointwise cross term
  have hpt : ∀ x ∈ Icc (0 : ℝ) S.xChi1, |p2 x| ≤ e02C.CA0 * |wTilde S w x| := by
    intro x hx
    obtain ⟨hd, -, -, -, hCA0, -⟩ := hT.drift x hx α hα
    have e0 : u0d D α x 0 = u0 D α x := by simp [u0d]
    have e1 : u0d D α x 1 = deriv (u0 D α) x := by simp [u0d]
    rw [e0] at hd hCA0; rw [e1] at hCA0
    set ag := 1 - |S.k x| * (|u0 D α x| + 0.02) with hagd
    have hagm : (0 : ℝ) < e02C.AG_MIN := by norm_num [e02C]
    have hag : 0 < ag := hagm.trans_le hd
    have hw : |w x| ≤ 0.02 := h0.2 x ⟨hx.1, hx.2.trans (E02S.xChi1_le hlo)⟩
    obtain ⟨g1, g0'⟩ := ag_both (k := S.k x) (U := u0 D α x) hw
    have hdu : deriv (uOf D α w) x = deriv (u0 D α) x + deriv w x := deriv_uOf_eq (dw x hx)
    have ep : p2 x = S.chi x * (deriv (u0 D α) x * S.q x / alG (S.k x) (u0 D α x + w x)
        - deriv (u0 D α) x * S.q x / alG (S.k x) (u0 D α x)) := by
      simp only [hp2, hp1, chiA1, chiA0, A1, wTilde, g, hdu]
      rw [show uOf D α w x = u0 D α x + w x from rfl]
      have d1 : alG (S.k x) (u0 D α x + w x) ≠ 0 := (hag.trans_le g1).ne'
      field_simp; ring
    rw [ep, abs_mul, show |wTilde S w x| = |S.chi x| * |w x| from abs_mul _ _]
    have cr := cross_le (U1 := deriv (u0 D α) x) (c := S.q x) hag g1 g0'
    have hc0 := abs_nonneg (S.chi x)
    have i2 : |S.q x| * |deriv (u0 D α) x| * |S.k x| / ag ^ 2 * |w x| ≤ e02C.CA0 * |w x| :=
      mul_le_mul_of_nonneg_right hCA0 (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left (cr.trans i2) hc0
    linarith
  have hCA0n : (0 : ℝ) ≤ e02C.CA0 := by norm_num [e02C]
  have n2b : nrm S p2 ≤ e02C.CA0 * nrm S (wTilde S w) := by
    have := nrm_comb hhi hCA0n (le_refl (0 : ℝ)) gp2 gwt gwt (fun x hx => by
      have := hpt x hx; linarith [abs_nonneg (wTilde S w x)])
    linarith
  have cs := ipRho_cs hhi gp2 gf
  have b2 : |ipRho S p2 (fJ S D j)| ≤ e02C.CA0 * (normsOf S w).A * nrm S (fJ S D j) := by
    rw [normsA_eq]
    exact cs.trans (by nlinarith [nrm_nonneg' (S := S) (fJ S D j), nrm_nonneg' (S := S) p2])
  exact (abs_add_le _ _).trans (by linarith)

/-- **`w`-part of the `b`-row, lead exact.** -/
theorem EBw_of_FF (j : Fin 3) {B : Finset ℝ} {α : ℝ} {w : ℝ → ℝ} {S1 : ℝ} (he : EBox S α w)
    (hr : EIReg D B w) (hT : NumE0T S D e02C) (h0 : E0Box α w)
    (hs : ∀ x ∈ Icc S.xChi0 S.xChi1, |deriv w x| ≤ S1) :
    |ipRho S (chiB1 S D α w) (fJ S D j) - ipRho S (chiB0 S D α) (fJ S D j)|
      ≤ Pc1V C j * (normsOf S w).W1 + IScV C j * S1 + e02C.CB0 * (normsOf S w).A * nrm S (fJ S D j) := by
  have h1 : ContDiffOn ℝ 1 w (Ioo (-1) 61) := hr.w4.of_le (by norm_num)
  obtain ⟨hX0, hX01, dw, cw, cdw, cg, hg⟩ := row_setting h F hlo hhi hf3 he h1
  have cf := (cont_fJ (S := S) hf3 j).continuousOn (s := Icc 0 S.xChi1)
  have cc := (EIMod.continuous_cosTh S).continuousOn (s := Icc 0 S.xChi1)
  have cchi := (cont_chi (S := S)).continuousOn (s := Icc 0 S.xChi1)
  set g : ℝ → ℝ := fun x => alG (S.k x) (uOf D α w x) with hgdef
  have hgne : ∀ x ∈ Icc (0 : ℝ) S.xChi1, g x ≠ 0 := fun x hx => (AGL_pos.trans_le (hg x hx)).ne'
  set p1 : ℝ → ℝ := fun x => S.chi x * (deriv w x * cosTh S x / g x) with hp1
  have cp1 : ContinuousOn p1 (Icc 0 S.xChi1) := cchi.mul ((cdw.mul cc).div cg hgne)
  have gp1 : GA S.xChi1 p1 := GA.of_cont cp1
  have hα : |α| ≤ 2.5e-4 := h0.1
  have gB1 : GA S.xChi1 (chiB1 S D α w) := ga_chiB1 hlo hr hT (by norm_num [e02C]) h0
  have gB0 : GA S.xChi1 (chiB0 S D α) := ga_chiB0 hlo hT (by norm_num [e02C]) hα
  have gwt : GA S.xChi1 (wTilde S w) := GA.of_cont (cont_wTilde hlo hr)
  have gf : GA S.xChi1 (fJ S D j) := GA.of_cont cf
  set p2 : ℝ → ℝ := fun x => chiB1 S D α w x - chiB0 S D α x - p1 x with hp2
  have gp2 : GA S.xChi1 p2 := (gB1.sub gB0).sub gp1
  have esp : ipRho S (chiB1 S D α w) (fJ S D j) - ipRho S (chiB0 S D α) (fJ S D j)
      = ipRho S p1 (fJ S D j) + ipRho S p2 (fJ S D j) := by
    have e1 : (fun x => p1 x + p2 x) = fun x => 1 * chiB1 S D α w x + (-1) * chiB0 S D α x + 0 * wTilde S w x := by
      funext x; simp only [hp2]; ring
    have l := ipRho_lin3 hhi gB1 gB0 gwt gf 1 (-1) 0
    rw [← e1, ipRho_add hhi gp1 gp2 gf] at l
    linarith
  rw [esp]
  have rc := row_core (pa := fun _ => (0 : ℝ)) (al := (0 : ℝ)) (Ga := fun _ => (0 : ℝ)) hX0 hX01 AGL_pos cf
    continuousOn_const cc cg cchi cdw continuousOn_const hg (fun x _ => chi_mem01 x)
    (fun x hx => S.chi_of_le hx.2) (fun x _ => by simp) hs
  have ep1 : ipRho S p1 (fJ S D j)
      = ∫ x in (0 : ℝ)..S.xChi1, rho x * (S.chi x * (deriv w x * cosTh S x / g x)) * fJ S D j x := by
    unfold ipRho; refine intervalIntegral.integral_congr fun x _ => ?_; simp only [hp1]
  obtain ⟨-, -, -, -, -, -, n2, -, -, -⟩ := vec_nn h j
  have hW1 := wl2_dw_le_W1 hlo hhi h1
  have hP := wl2_le_of_sq_le (W := rho) (a := 0) (b := S.xChi0) (f := fun x => cosTh S x * fJ S D j x / AGL) n2
    (F.pc1 j)
  have hS1 : 0 ≤ S1 := (abs_nonneg _).trans (hs S.xChi0 ⟨le_rfl, hX01⟩)
  have t2 := mul_le_mul hW1 hP (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have t3 := mul_le_mul_of_nonneg_left (F.isc j) hS1
  have b1 : |ipRho S p1 (fJ S D j)| ≤ Pc1V C j * (normsOf S w).W1 + IScV C j * S1 := by
    rw [ep1]; simp only [abs_zero, zero_mul, zero_add] at rc ⊢
    linarith [mul_comm (Pc1V C j) (normsOf S w).W1, mul_comm (IScV C j) S1]
  have hpt : ∀ x ∈ Icc (0 : ℝ) S.xChi1, |p2 x| ≤ e02C.CB0 * |wTilde S w x| := by
    intro x hx
    obtain ⟨hd, -, -, -, -, hCB0⟩ := hT.drift x hx α hα
    have e0 : u0d D α x 0 = u0 D α x := by simp [u0d]
    have e1 : u0d D α x 1 = deriv (u0 D α) x := by simp [u0d]
    rw [e0] at hd hCB0; rw [e1] at hCB0
    set ag := 1 - |S.k x| * (|u0 D α x| + 0.02) with hagd
    have hagm : (0 : ℝ) < e02C.AG_MIN := by norm_num [e02C]
    have hag : 0 < ag := hagm.trans_le hd
    have hw : |w x| ≤ 0.02 := h0.2 x ⟨hx.1, hx.2.trans (E02S.xChi1_le hlo)⟩
    obtain ⟨g1, g0'⟩ := ag_both (k := S.k x) (U := u0 D α x) hw
    have hdu : deriv (uOf D α w) x = deriv (u0 D α) x + deriv w x := deriv_uOf_eq (dw x hx)
    have ep : p2 x = S.chi x * (deriv (u0 D α) x * cosTh S x / alG (S.k x) (u0 D α x + w x)
        - deriv (u0 D α) x * cosTh S x / alG (S.k x) (u0 D α x)) := by
      simp only [hp2, hp1, chiB1, chiB0, B1, g, hdu]
      rw [show uOf D α w x = u0 D α x + w x from rfl]
      have d1 : alG (S.k x) (u0 D α x + w x) ≠ 0 := (hag.trans_le g1).ne'
      field_simp; ring
    rw [ep, abs_mul, show |wTilde S w x| = |S.chi x| * |w x| from abs_mul _ _]
    have cr := cross_le (U1 := deriv (u0 D α) x) (c := cosTh S x) hag g1 g0'
    have hc0 := abs_nonneg (S.chi x)
    have hcs := EIMod.abs_cosTh_le S x
    have i1 : |cosTh S x| * |deriv (u0 D α) x| * |S.k x| / ag ^ 2 * |w x|
        ≤ |deriv (u0 D α) x| * |S.k x| / ag ^ 2 * |w x| := by
      have : 0 ≤ |deriv (u0 D α) x| * |S.k x| / ag ^ 2 * |w x| := by positivity
      have e : |cosTh S x| * |deriv (u0 D α) x| * |S.k x| / ag ^ 2 * |w x|
          = |cosTh S x| * (|deriv (u0 D α) x| * |S.k x| / ag ^ 2 * |w x|) := by ring
      rw [e]; exact mul_le_of_le_one_left this hcs
    have i2 : |deriv (u0 D α) x| * |S.k x| / ag ^ 2 * |w x| ≤ e02C.CB0 * |w x| :=
      mul_le_mul_of_nonneg_right hCB0 (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left ((cr.trans i1).trans i2) hc0
    linarith
  have hCB0n : (0 : ℝ) ≤ e02C.CB0 := by norm_num [e02C]
  have n2b : nrm S p2 ≤ e02C.CB0 * nrm S (wTilde S w) := by
    have := nrm_comb hhi hCB0n (le_refl (0 : ℝ)) gp2 gwt gwt (fun x hx => by
      have := hpt x hx; linarith [abs_nonneg (wTilde S w x)])
    linarith
  have cs := ipRho_cs hhi gp2 gf
  have b2 : |ipRho S p2 (fJ S D j)| ≤ e02C.CB0 * (normsOf S w).A * nrm S (fJ S D j) := by
    rw [normsA_eq]
    exact cs.trans (by nlinarith [nrm_nonneg' (S := S) (fJ S D j), nrm_nonneg' (S := S) p2])
  exact (abs_add_le _ _).trans (by linarith)

end rows

/-- info: 'CWFlow.Hairclip.ModM.EAw_of_FF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EAw_of_FF

/-- info: 'CWFlow.Hairclip.ModM.EBw_of_FF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EBw_of_FF

end CWFlow.Hairclip.ModM
