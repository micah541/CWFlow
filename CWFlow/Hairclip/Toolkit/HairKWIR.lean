import CWFlow.Hairclip.Toolkit.Sobolev
import CWFlow.Hairclip.K6.HairWeight

/-!
# Toolkit I (WP-18a), part 5: the hair-clip instance of the inner-ramp Sobolev sup (`K_{W,IR}`, key `KWIR`)

`ei_lemma_v4c_v44.tex:42` (`S_{1z} = (2K_{W,IR}V₁V₂)^{1/2} + …`, `K_{W,IR} = 1/W(16.25)`) and `:133`
("`sup_IR|f|² ≤ 2K_{W,IR}‖f‖_W‖f′‖_W` for `f` vanishing at `10.25`, since `ψ′ ≥ 0` and `W` decreases").
Verifier: `rhs_iv.py:62` (`twoKWIR = 2·KWIR`), `:135–136` (`gm(V1, twoKWIR·V2)`, `gm(V2, twoKWIR·V3)`).
Constant: `v4cert/c1_cut_sups.py:85`, `KWIR = (1 + 16.25²)²` "1/W(16.25), exact (W = (1+x²)^-2 on x ≤ 30.25)";
`constants_v4.json` `KWIR`: raw `70258.12890625001`, value rounded up. Here `KWIR` is the exact rational
`(1 + (65/4)²)² = 70258.12890625` (`kwir_eq`), and `1 ≤ KWIR · W(x)` on IR is proved from `Step3.wW_eq`
(`W = (1 + x²)^{−2}` on `[0, 30.25]`), so no monotonicity of `W` is needed.

The norms are the global ones of `ei:40`: `V_j = ‖v^{(j)}‖_W` on `[10.25, 60]`; `ψ′ ≥ 0` there (`K6.dpsi_nonneg`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Toolkit

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Step3

/-- `K_{W,IR} = 1/W(16.25) = (1 + 16.25²)²` (`c1_cut_sups.py:85`). -/
def kwir : ℝ := (1 + (65 / 4 : ℝ) ^ 2) ^ 2

/-- The exact value: `(1 + 16.25²)² = 70258.12890625` (the certified key `KWIR` is this, rounded up). -/
theorem kwir_eq : kwir = 70258.12890625 := by norm_num [kwir]

/-- `1 ≤ K_{W,IR} · W(x)` on `IR = [10.25, 16.25]`. -/
theorem one_le_kwir_mul_wW {x : ℝ} (hx : x ∈ Icc xIR0 xIR1) : 1 ≤ kwir * wW x := by
  have h0 : (0 : ℝ) ≤ x := by have := hx.1; norm_num [xIR0] at this; linarith
  have h1 : x ≤ (65 / 4 : ℝ) := by have := hx.2; norm_num [xIR1] at this; linarith
  rw [wW_eq h0 (by linarith)]
  have hp : (0 : ℝ) < (1 + x ^ 2) ^ 2 := by positivity
  have hle : (1 + x ^ 2) ^ 2 ≤ kwir := by
    unfold kwir
    have : x ^ 2 ≤ (65 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ h0 h1 2
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
  exact hle

/-- **The inner-ramp Sobolev sup of the `E_I` lemma** (`ei:42`, `:133`): for `f ∈ C¹([10.25, 60])` with
`f(10.25) = 0` and every `x ∈ IR`, `f(x)² ≤ 2 K_{W,IR} ‖f‖_W ‖f′‖_W`, norms in `W` on `[10.25, 60]`. With `f = ζg′`
(resp. `ζg″`) this is the first term of `S_{1z}` (resp. `S_{2z}`). -/
theorem sq_le_IR_kwir {f f1 : ℝ → ℝ} (hf : ContinuousOn f (Icc xIR0 xOR1)) (hf1 : ContinuousOn f1 (Icc xIR0 xOR1))
    (df : ∀ z ∈ Ioo xIR0 xOR1, HasDerivAt f (f1 z) z) (hfa : f xIR0 = 0) {x : ℝ} (hx : x ∈ Icc xIR0 xIR1) :
    f x ^ 2 ≤ 2 * kwir * (wl2 wW xIR0 xOR1 f * wl2 wW xIR0 xOR1 f1) := by
  have hW : WJet1 xIR0 xOR1 wW dpsi := WJet2.toWJet1 (wJet4_wW xIR0 xOR1).toWJet2
  have hP : ∀ z ∈ Icc xIR0 xOR1, 0 ≤ dpsi z := fun z hz =>
    dpsi_nonneg (by have := hz.1; norm_num [xIR0] at this; linarith)
  have hx' : x ∈ Icc xIR0 xOR1 := ⟨hx.1, hx.2.trans (by norm_num [xIR1, xOR1])⟩
  exact sq_le_left_K hW hf hf1 df hfa hP hx' (one_le_kwir_mul_wW hx)

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Toolkit.kwir_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kwir_eq
/-- info: 'CWFlow.Hairclip.Toolkit.one_le_kwir_mul_wW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_le_kwir_mul_wW
/-- info: 'CWFlow.Hairclip.Toolkit.sq_le_IR_kwir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sq_le_IR_kwir

end CWFlow.Hairclip.Toolkit
