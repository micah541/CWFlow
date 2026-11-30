import CWFlow.Hairclip.ModM.NlPairQRA
import CWFlow.Hairclip.E02S.LopDeriv

/-!
# Unit M6b, part 2: the jet identity `ΨN = ΨR_rest + ΨD₄w⁗ + ΨD₃w‴ + Σᵢ dC_iΨ w⁽ⁱ⁾`

Records: `writeup/lean_wp/UNITM_M6/`.

* `dF_zero_*`: the slot derivatives at the zero jet are the coefficients of `L` (`E02S.Lop_eq_deriv_Fgr_zero`):
  `∂₀F(0) = c₀`, `∂₁F(0) = −(5km + q/4)`, `∂₂F(0) = −k²`, `∂₃F(0) = 0`, `∂₄F(0) = −1`;
* `Fgr_quasilin`: `F` is affine in `u₃` and in `u₄` (`F = c₄u₄ + c₃u₃ + G`, `c₃ = c₀₁₀ + c₁₁₀u₂`, `c₄ = c₀₀₁`);
* **`N_jet`**: at every `x`, `N(w)(x) = R_rest(x; w, w′, w″) + D₄w⁗ + D₃w‴ + Σᵢ dC_i(x)w⁽ⁱ⁾(x)` (pure algebra).
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

section zero

variable (k m p q : ℝ)

theorem dF_zero_gen (i : Fin 5) (w0 w1 w2 w3 w4 : ℝ)
    (h : ∀ t : ℝ, FgrV k m p q (Function.update (0 : Fin 5 → ℝ) i (0 + t))
      = Fgr k m p q (t * w0) (t * w1) (t * w2) (t * w3) (t * w4)) :
    dF i k m p q 0 = Lop k m p q w0 w1 w2 w3 w4 := by
  unfold dF
  rw [show (fun t => FgrV k m p q (Function.update (0 : Fin 5 → ℝ) i ((0 : Fin 5 → ℝ) i + t)))
      = fun t => Fgr k m p q (t * w0) (t * w1) (t * w2) (t * w3) (t * w4) from funext fun t => by simpa using h t]
  exact (Lop_eq_deriv_Fgr_zero k m p q w0 w1 w2 w3 w4).deriv

theorem dF_zero0 : dF 0 k m p q 0 = c0 k m p := by
  rw [dF_zero_gen k m p q 0 1 0 0 0 0 (fun t => by simp [FgrV, Function.update])]
  simp [Lop]

theorem dF_zero1 : dF 1 k m p q 0 = -l1 k m q := by
  rw [dF_zero_gen k m p q 1 0 1 0 0 0 (fun t => by simp [FgrV, Function.update])]
  simp [Lop]

theorem dF_zero2 : dF 2 k m p q 0 = -k ^ 2 := by
  rw [dF_zero_gen k m p q 2 0 0 1 0 0 (fun t => by simp [FgrV, Function.update])]
  simp [Lop]

theorem dF_zero3 : dF 3 k m p q 0 = 0 := by
  rw [dF_zero_gen k m p q 3 0 0 0 1 0 (fun t => by simp [FgrV, Function.update])]
  simp [Lop]

theorem dF_zero4 : dF 4 k m p q 0 = -1 := by
  rw [dF_zero_gen k m p q 4 0 0 0 0 1 (fun t => by simp [FgrV, Function.update])]
  simp [Lop]

/-- `F` is affine in `u₃` and `u₄`. -/
theorem Fgr_quasilin (U0 U1 U2 U3 U4 w3 w4 : ℝ) :
    Fgr k m p q U0 U1 U2 (U3 + w3) (U4 + w4) = Fgr k m p q U0 U1 U2 U3 U4
      + Cof c001 k m p q U0 U1 * w4 + (Cof c010 k m p q U0 U1 + Cof c110 k m p q U0 U1 * U2) * w3 := by
  simp only [Fgr, Fcurv, Fcore, Cof]; ring

end zero

section jet

variable (S : Shrinker) (D : SlowData)

theorem aV_vals (α x : ℝ) : aV D α x 0 = u0 D α x ∧ aV D α x 1 = deriv (u0 D α) x ∧
    aV D α x 2 = iteratedDeriv 2 (u0 D α) x ∧ aV D α x 3 = iteratedDeriv 3 (u0 D α) x ∧
    aV D α x 4 = iteratedDeriv 4 (u0 D α) x := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · show iteratedDeriv 0 (u0 D α) x = _; simp
  · show iteratedDeriv 1 (u0 D α) x = _; simp

/-- **The jet identity** (pure algebra, at every `x`). -/
theorem N_jet (α : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    NAt S D α w x = Rr S D α x (w x) (deriv w x) (iteratedDeriv 2 w x)
      + D4f S D α x (w x) (deriv w x) * iteratedDeriv 4 w x
      + D3f S D α x (w x) (deriv w x) (iteratedDeriv 2 w x) * iteratedDeriv 3 w x
      + (dCf S D 0 α x * w x + dCf S D 1 α x * deriv w x + dCf S D 2 α x * iteratedDeriv 2 w x
        + dCf S D 3 α x * iteratedDeriv 3 w x + dCf S D 4 α x * iteratedDeriv 4 w x) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := aV_vals D α x
  obtain ⟨s0, s1, s2, s3, s4⟩ := shift3_apply (aV D α x) (w x) (deriv w x) (iteratedDeriv 2 w x)
  obtain ⟨t0, t1, t2, t3, t4⟩ := shift3_apply (aV D α x) (w x) (deriv w x) 0
  unfold NAt Nop Rr D4f D3f dCf FX dFX
  rw [Fgr_quasilin, dF_zero0, dF_zero1, dF_zero2, dF_zero3, dF_zero4]
  simp only [dF3_eq, dF4_eq, FgrV, cU, s0, s1, s2, s3, s4, t0, t1, t2, t3, t4, e0, e1, e2, e3, e4]
  unfold Lop
  ring

end jet

/-- info: 'CWFlow.Hairclip.ModM.N_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_jet

end CWFlow.Hairclip.ModM
