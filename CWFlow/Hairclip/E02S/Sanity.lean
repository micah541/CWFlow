import CWFlow.Hairclip.E02S.ProofsA
import CWFlow.Hairclip.GraphOpAlgebra

/-!
# WP-20-S2: non-vacuity of the state hypotheses of the E0/E2 statements (review §2, §6 item 7)

For any profile `S`, slow data `D` (with the `EIReg` regularity of `ψ̂₃, ĥ₂`) and constants, the **zero state**
`w = 0`, `α = a = b = β = 0`, with all sups `0`, satisfies every state hypothesis of `E02Common` and all the boxes
(`E0Box`, `H8Box`, `E2Box`, `JetBox16`): `Constraints`, `ModEq` (by `F(0) = 0`, `GraphOp.Fgr_zero`), `ModBounds`,
`EIReg`, `E02Tip`, `SupHyp`, `RegSupHyp`, `EIBox`. So `E02Common` is non-vacuous as soon as its numeric parts
(`NumSpectral`, `E02Arith`, the tip enclosure) hold, which are certified facts about `S₁` (not constructible here).
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

/-- The zero sups. -/
def zeroSup : EISup := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- The zero region sups. -/
def zeroRSup : E02Sup := ⟨fun _ _ => 0, 0⟩

theorem iteratedDeriv_zeroF (n : ℕ) : iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih]; funext x; simp

theorem wTilde_zero (S : Shrinker) : wTilde S (fun _ => 0) = fun _ => 0 := by
  funext x; simp [wTilde]

theorem vOf_zero : vOf (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
  funext x; simp [vOf]

theorem normsOf_zero (S : Shrinker) : normsOf S (fun _ => 0) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  simp [normsOf, shapeRhoSq, normRhoSq, VSq, wTilde_zero, vOf_zero, iteratedDeriv_zeroF]

theorem u0_zero (D : SlowData) : u0 D 0 = fun _ => 0 := by funext x; simp [u0]

theorem wRHS1_zero (S : Shrinker) (D : SlowData) (x : ℝ) : wRHS1 S D 0 0 0 0 (fun _ => 0) x = 0 := by
  simp only [wRHS1, LAt, PhiF, NAt, MAt, FAt, u0_zero, uOf, iteratedDeriv_zeroF, Nop, Lop, add_zero, mul_zero,
    zero_mul, sub_zero, neg_zero, zero_add]
  simp
  exact Fgr_zero _ _ _ _

theorem e02_zero_state (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C)
    (hspec : NumSpectral S D C) (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (harith : E02Arith CE C)
    (hB : xIR0 ∈ B ∧ xIR1 ∈ B ∧ xOR0 ∈ B ∧ xOR1 ∈ B)
    (hs5 : ∀ x ∈ Ioo (-1 : ℝ) 61, x ∉ B → ContDiffAt ℝ 5 D.psi3 x ∧ ContDiffAt ℝ 5 D.h2 x)
    (hs5b : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 60, x ∉ B → |iteratedDeriv 5 D.psi3 x| ≤ M ∧ |iteratedDeriv 5 D.h2 x| ≤ M) :
    E02Common S D B CE C 0 0 0 0 (fun _ => 0) zeroSup zeroRSup ∧ E0Box 0 (fun _ => 0) ∧ H8Box 0 (fun _ => 0) ∧
      E2Box 0 (fun _ => 0) ∧ JetBox16 (fun _ => 0) := by
  have hz : ∀ f : ℝ → ℝ, ipRho S (fun _ => 0) f = 0 := fun f => by simp [ipRho]
  have hw : wtTau S D 0 0 0 0 (fun _ => 0) = fun _ => 0 := by
    funext x; simp [wtTau, wRHS1_zero]
  refine ⟨⟨hspec, hlo, hhi, ⟨contDiffOn_const, fun _ _ _ => contDiffAt_const, ⟨0, fun x _ _ => by
      simp [iteratedDeriv_zeroF]⟩, hs5, hs5b, hB, by simp, by simp [iteratedDeriv_zeroF]⟩,
    fun x _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, harith⟩, ?_, ?_, ?_, ?_⟩
  · simp [Constraints, wTilde_zero, hz]
  · simp [ModEq, hw, hz]
  · rw [normsOf_zero]
    refine ⟨?_, ?_⟩ <;> simp [AB, ABx, ABc, ABs, BTx, BTc, BTs, Fn, Qs, zeroSup]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [zeroSup, vOf_zero]
  · exact ⟨fun _ _ _ => by simp [zeroRSup, iteratedDeriv_zeroF], fun _ _ => by simp [zeroRSup, iteratedDeriv_zeroF]⟩
  · refine ⟨by norm_num, fun _ _ => by norm_num, fun _ _ => by norm_num, ⟨fun _ _ => by norm_num, fun _ _ => by norm_num⟩, ?_⟩
    refine ⟨by norm_num, ?_, ?_, fun _ _ => ?_⟩
    · norm_num [shapeRhoSq, normRhoSq, wTilde_zero, iteratedDeriv_zeroF]
    · norm_num [shapeRhoSq, normRhoSq, wTilde_zero, iteratedDeriv_zeroF]
    · norm_num [wD1, wD2, iteratedDerivWithin_const]
  · exact ⟨by norm_num, fun _ _ => by norm_num⟩
  · exact ⟨⟨by norm_num, fun _ _ => by norm_num⟩, by norm_num, fun _ _ => by norm_num [iteratedDeriv_zeroF]⟩
  · exact ⟨by norm_num, fun _ _ => by norm_num⟩
  · exact fun _ _ => by norm_num

/-- info: 'CWFlow.Hairclip.E02S.e02_zero_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e02_zero_state

end CWFlow.Hairclip.E02S
