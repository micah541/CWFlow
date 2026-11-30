import CWFlow.Hairclip.ModM.Bridges

/-!
# Unit M stage 1: the E0 part of `Num.Mod` (G-d) and the E0 composites as theorems

* `NumModE0`: the `Q_full` form field **in the gate's corrected sign form** (`UNITM_G0/G0_REPORT.md` §4):
  `|−y₁⟨g_A, v⟩ + y₂⟨g_B, v⟩ + c₁₃y₁⟨g₀, v⟩ + c₂₃y₂⟨g₀, v⟩| ≤ Q_full‖v‖²` on `{f₁, f₂, f₃}^⊥`, `(y₁, y₂)` the
  2×2 lead, for `(c₁₃, c₂₃)` in the `bloop.json` box (`H33*e13`, `H33*e23`); the true `(H₃₃⟨g_A,f₃⟩, −H₃₃⟨g_B,f₃⟩)`
  lies outside that box by at most `ex₁₃, ex₂₃` (`ModArith` `ex13_*`, `ex23_*`), which `N(α)` pays as the extra
  term `n₃,₁₂₃(ex₁₃² + ex₂₃²)^{1/2} Y_lead |α|A²` (inside `c₁`); and `|⟨χĥ₂, f₃⟩| ≤ h2chi` (`E₃₃`).
* `Nneed`, `Nneed_mono`, `Nneed_step`: `N(α) = c₀ + c₁α + c₂α²` with `c₁, c₂ ≥ 0` is nondecreasing, and
  `(N(α) − M_α)α ≤ (N(α_E) − M_α)α_E` for `0 ≤ α ≤ α_E` when `M_α ≤ N(α_E)`.
* `H33_thm`, `OFFD_thm`: `E02C.H33 ≥ s⁻¹` and `|H₃₁⟨Lw̃,f₁⟩ + H₃₂⟨Lw̃,f₂⟩| ≤ OFFD·A` from the chain.
These feed `E0_mod` (M3), which is not proved in stage 1.
-/

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

variable (S : Shrinker) (D : SlowData)

/-- **G-d** (`bloop.json Qfull_f123perp/abs_upper`, gate sign form) and `⟨χĥ₂, f₃⟩` (`pair_f3.json h2c`). -/
structure NumModE0 (C : ModC) : Prop where
  qfull : ∀ v, SpecClass S v → Perp123 S D v → ∀ y1 y2 : ℝ,
    y1 * ipRho S (f1 S) (f1 S) + y2 * ipRho S (f2 S) (f1 S) = ipRho S (LAt S v) (f1 S) →
    y1 * ipRho S (f1 S) (f2 S) + y2 * ipRho S (f2 S) (f2 S) = ipRho S (LAt S v) (f2 S) →
    ∀ c13 c23 : ℝ, Mem c13 C.c13lo C.c13hi → Mem c23 C.c23lo C.c23hi →
      |-(y1 * ipRho S (gA S D) v) + y2 * ipRho S (gB S D) v + c13 * y1 * ipRho S (g0 S D) v
          + c23 * y2 * ipRho S (g0 S D) v| ≤ C.Qfull * normRhoSq S v
  /-- two-sided (review M-5; the certificate gives `[0.01511, 0.01688]`). -/
  h2c : |ipRho S (chiH2 S D) D.f3| ≤ C.h2chi

/-- `N(α) = c₀ + c₁α + c₂α²`. -/
def Nneed (C : ModC) (al : ℝ) : ℝ := C.Nc0 + C.Nc1 * al + C.Nc2 * al ^ 2

theorem Nneed_mono {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) {a a' : ℝ} (ha : 0 ≤ a)
    (haa : a ≤ a') : Nneed C a ≤ Nneed C a' := by
  unfold Nneed
  have := mul_le_mul_of_nonneg_left haa h.Nc1_n
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha haa 2) h.Nc2_n
  linarith

/-- `N(α_E) ≤ NEEDE` (the coded literal). -/
theorem Nneed_E {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) : Nneed C 0.00025 ≤ C2.NEEDE := by
  unfold Nneed; have := h.NEEDE_ub; nlinarith

/-- `(N(α) − M_α)α ≤ (N(α_E) − M_α)α_E` for `0 ≤ α ≤ α_E`, `M_α ≤ N(α_E)`. -/
theorem Nneed_step {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) {al M : ℝ} (h0 : 0 ≤ al)
    (h1 : al ≤ 0.00025) (hM : M ≤ Nneed C 0.00025) :
    (Nneed C al - M) * al ≤ (Nneed C 0.00025 - M) * 0.00025 := by
  have hm := Nneed_mono h h0 h1
  rcases le_total (Nneed C al - M) 0 with hn | hn
  · have : (Nneed C al - M) * al ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn h0
    nlinarith
  · have hE : 0 ≤ Nneed C 0.00025 - M := hn.trans (by linarith)
    have := mul_le_mul (sub_le_sub_right hm M) h1 h0 hE
    linarith

theorem H33_thm {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) {v : GV} (g : GramMem C v) :
    ischur v ≤ C2.H33 :=
  (g.out h).o_H22.2.trans h.H33_ub

theorem OFFD_thm {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) {v : GV} (g : GramMem C v) {m : MS}
    (bx : MBox m) (P : MPieces C C2 v m) : |H20 v * m.l0 + H21 v * m.l1| ≤ C2.OFFD * m.A := by
  have o := g.out h
  have hl := lin_comp (h2 := 0) (l2 := 0) (Hm2 := 0) (eps := 0) P.lin o.o_qv2.2 h.leadS2_n h.leadS2_sq
    (by simp) (by simp) bx.A0 (by simpa using h.OFFD_ub)
  simpa using hl

end CWFlow.Hairclip.ModM
