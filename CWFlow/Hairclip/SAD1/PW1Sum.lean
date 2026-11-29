import CWFlow.Hairclip.SAD1.PW1Base

/-!
# D1_L1 (unit B): `SumSpec` — the three level-1 divergence-form integrals are `∫ Qs1`

Records `writeup/lean_wp/D1_L1/` (`LOG_B.md`). New file. Mirror of `PW0Final.sum3` at level 1: `CZ_1_0`, `CZ_1_1` are
continuous; `CZ_1_2` = continuous part (`XiC`) + `Ξ₃·(2 A₂ ε z₁ z₂)` (`czSplit_1_2`), integrable by
`Cut.Xi3_mul_intervalIntegrable`; the sum is `Qs1` pointwise (`CZ1_decomp`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

open Cut (epsF om rem1 rem2 tin tout XiJ XiC)
open CWFlow.Hairclip.Step3.SA.D1.Div
open PW0 (Th K0 cz ca)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

theorem czSplit_1_2 (e : ℝ) (a z : ℕ → ℝ) (s : ℝ) :
    CZ_1_2 e (fun m => XiJ m s) a z = CZ_1_2 e (fun m => XiC m s) a z + Cut.Xi3 s * (2 * (a 0) * e * (z 1) * (z 2)) := by
  simp only [CZ_1_2, XiJ, XiC]; ring

/-- **Unit B, sum.** -/
theorem sumSpec_holds : SumSpec := by
  intro S D B τ' N2 h hlt τ hτ
  have c0 : ContinuousOn (fun s => CZ_1_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s)
      (fun k => zJ B τ' τ k s)) (Icc lo hi) := by
    simp only [CZ_1_0, XiJ]
    have := Cut.continuous_epsF.continuousOn (s := Icc lo hi)
    have := continuous_wA.continuousOn (s := Icc lo hi); have := Cut.continuous_Xi1.continuousOn (s := Icc lo hi)
    have := cz h hlt hτ 0; have := cz h hlt hτ 1; have := cz h hlt hτ 2
    have := ca h hlt hτ 0 0; have := ca h hlt hτ 0 1; have := ca h hlt hτ 0 2
    fun_prop
  have c1 : ContinuousOn (fun s => CZ_1_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s)
      (fun k => zJ B τ' τ k s)) (Icc lo hi) := by
    simp only [CZ_1_1, XiJ]
    have := Cut.continuous_epsF.continuousOn (s := Icc lo hi)
    have := continuous_wA.continuousOn (s := Icc lo hi); have := Cut.continuous_Xi1.continuousOn (s := Icc lo hi)
    have := Cut.continuous_Xi2.continuousOn (s := Icc lo hi)
    have := cz h hlt hτ 1; have := cz h hlt hτ 2
    have := ca h hlt hτ 1 0; have := ca h hlt hτ 1 1; have := ca h hlt hτ 1 2
    fun_prop
  have c2 : ContinuousOn (fun s => CZ_1_2 (epsF s) (fun m => XiC m s) (fun r => aJ B τ 2 r s)
      (fun k => zJ B τ' τ k s)) (Icc lo hi) := by
    simp only [CZ_1_2, XiC]
    have := Cut.continuous_epsF.continuousOn (s := Icc lo hi)
    have := continuous_wA.continuousOn (s := Icc lo hi); have := Cut.continuous_Xi1.continuousOn (s := Icc lo hi)
    have := Cut.continuous_Xi2.continuousOn (s := Icc lo hi)
    have := cz h hlt hτ 1; have := cz h hlt hτ 2; have := cz h hlt hτ 3
    have := ca h hlt hτ 2 0; have := ca h hlt hτ 2 1; have := ca h hlt hτ 2 2
    simp only [mul_zero, zero_mul, add_zero, sub_zero]
    fun_prop
  have c3 : ContinuousOn (fun s => 2 * aJ B τ 2 0 s * epsF s * zJ B τ' τ 1 s * zJ B τ' τ 2 s) (Icc lo hi) := by
    have := Cut.continuous_epsF.continuousOn (s := Icc lo hi)
    have := cz h hlt hτ 1; have := cz h hlt hτ 2; have := ca h hlt hτ 2 0
    fun_prop
  have i3 := Cut.Xi3_mul_intervalIntegrable c3
  have i0 := c0.intervalIntegrable_of_Icc (μ := volume) Cut.lohi
  have i1 := c1.intervalIntegrable_of_Icc (μ := volume) Cut.lohi
  have i2 : IntervalIntegrable (fun s => CZ_1_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s)
      (fun k => zJ B τ' τ k s)) volume lo hi := by
    have e : (fun s => CZ_1_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s))
        = fun s => CZ_1_2 (epsF s) (fun m => XiC m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)
          + Cut.Xi3 s * (2 * aJ B τ 2 0 s * epsF s * zJ B τ' τ 1 s * zJ B τ' τ 2 s) := by
      funext s; rw [czSplit_1_2]
    rw [e]; exact (c2.intervalIntegrable_of_Icc Cut.lohi).add i3
  have eQ : (fun s => CZ_1_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s)
      + CZ_1_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s)
      + CZ_1_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)) = Qs1 B τ' τ := by
    funext s; rw [CZ1_decomp]; rfl
  have iQ : IntervalIntegrable (Qs1 B τ' τ) volume lo hi := by rw [← eQ]; exact (i0.add i1).add i2
  refine ⟨?_, iQ, ?_⟩
  · rw [← intervalIntegral.integral_add i0 i1, ← intervalIntegral.integral_add (i0.add i1) i2]
    exact congrArg (fun f => ∫ s in lo..hi, f s) eQ
  · unfold bQ1 baseQ1
    have := PW0.continuous_Th.continuousOn (s := Icc lo hi)
    have := cz h hlt hτ 0; have := cz h hlt hτ 1; have := cz h hlt hτ 2; have := cz h hlt hτ 3
    have := ca h hlt hτ 0 0; have := ca h hlt hτ 0 1; have := ca h hlt hτ 0 2
    have := ca h hlt hτ 1 0; have := ca h hlt hτ 1 1; have := ca h hlt hτ 1 2
    have := ca h hlt hτ 2 0; have := ca h hlt hτ 2 1; have := ca h hlt hτ 2 2
    fun_prop

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.sumSpec_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sumSpec_holds

end CWFlow.Hairclip.Step3.SA.D1.PW1
