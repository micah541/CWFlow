import CWFlow.Hairclip.SAD1.DivCut
import CWFlow.Hairclip.SAD1.DivAlg2

/-!
# D1_L2 fork A: the level-2 divergence forms with the real cutoff

Records `writeup/lean_wp/D1_L2/LOG_A.md`. New file. Level-2 analogue of the `j = 1` part of `DivCut.lean`
(`tInt_1_i`, `divCut_1_i`): `Div.divForm_2_i` (`DivAlg2.lean`) with `e = ε`, `X = XiJ`, break set `brk`.
Jets: `JetOn a 4` (one coefficient `A_i`), `JetOn z 6`.
-/

open Set Real MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm2.A

open CWFlow.Hairclip.Step3.SA.D1.Div
open CWFlow.Hairclip.Step3.SA.D1.Cut

/-- `T_2_0` with the real cutoff is interval integrable on `[ln 14, ln 700]` (continuous). -/
theorem tInt_2_0 {a z : ℕ → ℝ → ℝ} (ha : JetOn a 4 (Real.log 14) (Real.log 700))
    (hz : JetOn z 6 (Real.log 14) (Real.log 700)) :
    IntervalIntegrable (fun s => T_2_0 (epsF s) (fun m => XiJ m s) (fun r => a r s) (fun k => z k s)) volume (Real.log 14) (Real.log 700) := by
  refine ContinuousOn.intervalIntegrable_of_Icc lohi ?_
  simp only [T_2_0]
  have := continuous_epsF.continuousOn (s := Icc (Real.log 14) (Real.log 700))
  have := (XiJ_continuous 0 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
  have := (XiJ_continuous 1 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
  have := (XiJ_continuous 2 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
  have := ha.1 0 (by norm_num)
  have := ha.1 1 (by norm_num)
  have := ha.1 2 (by norm_num)
  have := ha.1 3 (by norm_num)
  have := ha.1 4 (by norm_num)
  have := hz.1 0 (by norm_num)
  have := hz.1 1 (by norm_num)
  have := hz.1 2 (by norm_num)
  have := hz.1 3 (by norm_num)
  have := hz.1 4 (by norm_num)
  have := hz.1 5 (by norm_num)
  have := hz.1 6 (by norm_num)
  fun_prop

/-- **`∫ T_2_0 = ∫ CZ_2_0` with the real cutoff** on `[ln 14, ln 700]`. -/
theorem divCut_2_0 {a z : ℕ → ℝ → ℝ} (ha : JetOn a 4 (Real.log 14) (Real.log 700))
    (hz : JetOn z 6 (Real.log 14) (Real.log 700)) :
    ∫ s in (Real.log 14)..(Real.log 700), T_2_0 (epsF s) (fun m => XiJ m s) (fun r => a r s) (fun k => z k s)
      = ∫ s in (Real.log 14)..(Real.log 700), CZ_2_0 (epsF s) (fun m => XiJ m s) (fun r => a r s) (fun k => z k s) := by
  refine divForm_2_0 lohi brk (fun s hs hb => ⟨hasDerivAt_epsF s, fun m hm => XiJ_hasDerivAt hb m (by omega),
      fun r hr => ha.2 r (by omega) s hs, fun k hk => hz.2 k (by omega) s hs⟩)
    continuous_epsF.continuousOn (fun m hm => (XiJ_continuous m (by omega)).continuousOn)
    (fun r hr => ha.1 r (by omega)) (fun k hk => hz.1 k (by omega)) (fun m hm => XiJ_lo m (by omega))
    (fun m hm => XiJ_hi m (by omega)) (tInt_2_0 ha hz) ?_
  · refine ContinuousOn.intervalIntegrable_of_Icc lohi ?_
    simp only [CZ_2_0]
    have := continuous_epsF.continuousOn (s := Icc (Real.log 14) (Real.log 700))
    have := (XiJ_continuous 0 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
    have := (XiJ_continuous 1 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
    have := (XiJ_continuous 2 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
    have := ha.1 0 (by norm_num)
    have := ha.1 1 (by norm_num)
    have := ha.1 2 (by norm_num)
    have := ha.1 3 (by norm_num)
    have := ha.1 4 (by norm_num)
    have := hz.1 0 (by norm_num)
    have := hz.1 1 (by norm_num)
    have := hz.1 2 (by norm_num)
    have := hz.1 3 (by norm_num)
    have := hz.1 4 (by norm_num)
    have := hz.1 5 (by norm_num)
    have := hz.1 6 (by norm_num)
    fun_prop

/-- `T_2_1` with the real cutoff is interval integrable on `[ln 14, ln 700]` (continuous). -/
theorem tInt_2_1 {a z : ℕ → ℝ → ℝ} (ha : JetOn a 4 (Real.log 14) (Real.log 700))
    (hz : JetOn z 6 (Real.log 14) (Real.log 700)) :
    IntervalIntegrable (fun s => T_2_1 (epsF s) (fun m => XiJ m s) (fun r => a r s) (fun k => z k s)) volume (Real.log 14) (Real.log 700) := by
  refine ContinuousOn.intervalIntegrable_of_Icc lohi ?_
  simp only [T_2_1]
  have := continuous_epsF.continuousOn (s := Icc (Real.log 14) (Real.log 700))
  have := (XiJ_continuous 0 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
  have := (XiJ_continuous 1 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
  have := (XiJ_continuous 2 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
  have := ha.1 0 (by norm_num)
  have := ha.1 1 (by norm_num)
  have := ha.1 2 (by norm_num)
  have := ha.1 3 (by norm_num)
  have := ha.1 4 (by norm_num)
  have := hz.1 0 (by norm_num)
  have := hz.1 1 (by norm_num)
  have := hz.1 2 (by norm_num)
  have := hz.1 3 (by norm_num)
  have := hz.1 4 (by norm_num)
  have := hz.1 5 (by norm_num)
  have := hz.1 6 (by norm_num)
  fun_prop

/-- **`∫ T_2_1 = ∫ CZ_2_1` with the real cutoff** on `[ln 14, ln 700]`. -/
theorem divCut_2_1 {a z : ℕ → ℝ → ℝ} (ha : JetOn a 4 (Real.log 14) (Real.log 700))
    (hz : JetOn z 6 (Real.log 14) (Real.log 700)) :
    ∫ s in (Real.log 14)..(Real.log 700), T_2_1 (epsF s) (fun m => XiJ m s) (fun r => a r s) (fun k => z k s)
      = ∫ s in (Real.log 14)..(Real.log 700), CZ_2_1 (epsF s) (fun m => XiJ m s) (fun r => a r s) (fun k => z k s) := by
  refine divForm_2_1 lohi brk (fun s hs hb => ⟨hasDerivAt_epsF s, fun m hm => XiJ_hasDerivAt hb m (by omega),
      fun r hr => ha.2 r (by omega) s hs, fun k hk => hz.2 k (by omega) s hs⟩)
    continuous_epsF.continuousOn (fun m hm => (XiJ_continuous m (by omega)).continuousOn)
    (fun r hr => ha.1 r (by omega)) (fun k hk => hz.1 k (by omega)) (fun m hm => XiJ_lo m (by omega))
    (fun m hm => XiJ_hi m (by omega)) (tInt_2_1 ha hz) ?_
  · refine ContinuousOn.intervalIntegrable_of_Icc lohi ?_
    simp only [CZ_2_1]
    have := continuous_epsF.continuousOn (s := Icc (Real.log 14) (Real.log 700))
    have := (XiJ_continuous 0 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
    have := (XiJ_continuous 1 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
    have := (XiJ_continuous 2 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
    have := ha.1 0 (by norm_num)
    have := ha.1 1 (by norm_num)
    have := ha.1 2 (by norm_num)
    have := ha.1 3 (by norm_num)
    have := ha.1 4 (by norm_num)
    have := hz.1 0 (by norm_num)
    have := hz.1 1 (by norm_num)
    have := hz.1 2 (by norm_num)
    have := hz.1 3 (by norm_num)
    have := hz.1 4 (by norm_num)
    have := hz.1 5 (by norm_num)
    have := hz.1 6 (by norm_num)
    fun_prop

/-- `T_2_2` with the real cutoff is interval integrable on `[ln 14, ln 700]` (continuous). -/
theorem tInt_2_2 {a z : ℕ → ℝ → ℝ} (ha : JetOn a 4 (Real.log 14) (Real.log 700))
    (hz : JetOn z 6 (Real.log 14) (Real.log 700)) :
    IntervalIntegrable (fun s => T_2_2 (epsF s) (fun m => XiJ m s) (fun r => a r s) (fun k => z k s)) volume (Real.log 14) (Real.log 700) := by
  refine ContinuousOn.intervalIntegrable_of_Icc lohi ?_
  simp only [T_2_2]
  have := continuous_epsF.continuousOn (s := Icc (Real.log 14) (Real.log 700))
  have := (XiJ_continuous 0 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
  have := (XiJ_continuous 1 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
  have := (XiJ_continuous 2 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
  have := ha.1 0 (by norm_num)
  have := ha.1 1 (by norm_num)
  have := ha.1 2 (by norm_num)
  have := ha.1 3 (by norm_num)
  have := ha.1 4 (by norm_num)
  have := hz.1 0 (by norm_num)
  have := hz.1 1 (by norm_num)
  have := hz.1 2 (by norm_num)
  have := hz.1 3 (by norm_num)
  have := hz.1 4 (by norm_num)
  have := hz.1 5 (by norm_num)
  have := hz.1 6 (by norm_num)
  fun_prop

/-- The `Ξ₃`-split of `CZ_2_2`. -/
theorem czSplit_2_2 (e : ℝ) (a z : ℕ → ℝ) (s : ℝ) :
    CZ_2_2 e (fun m => XiJ m s) a z = CZ_2_2 e (fun m => XiC m s) a z + Xi3 s * (2 * (a 0) * e * (z 2) * (z 3)) := by
  simp only [CZ_2_2, XiJ, XiC]; ring

/-- **`∫ T_2_2 = ∫ CZ_2_2` with the real cutoff** on `[ln 14, ln 700]`. -/
theorem divCut_2_2 {a z : ℕ → ℝ → ℝ} (ha : JetOn a 4 (Real.log 14) (Real.log 700))
    (hz : JetOn z 6 (Real.log 14) (Real.log 700)) :
    ∫ s in (Real.log 14)..(Real.log 700), T_2_2 (epsF s) (fun m => XiJ m s) (fun r => a r s) (fun k => z k s)
      = ∫ s in (Real.log 14)..(Real.log 700), CZ_2_2 (epsF s) (fun m => XiJ m s) (fun r => a r s) (fun k => z k s) := by
  refine divForm_2_2 lohi brk (fun s hs hb => ⟨hasDerivAt_epsF s, fun m hm => XiJ_hasDerivAt hb m (by omega),
      fun r hr => ha.2 r (by omega) s hs, fun k hk => hz.2 k (by omega) s hs⟩)
    continuous_epsF.continuousOn (fun m hm => (XiJ_continuous m (by omega)).continuousOn)
    (fun r hr => ha.1 r (by omega)) (fun k hk => hz.1 k (by omega)) (fun m hm => XiJ_lo m (by omega))
    (fun m hm => XiJ_hi m (by omega)) (tInt_2_2 ha hz) ?_
  · have e : (fun s => CZ_2_2 (epsF s) (fun m => XiJ m s) (fun r => a r s) (fun k => z k s)) = fun s =>
        CZ_2_2 (epsF s) (fun m => XiC m s) (fun r => a r s) (fun k => z k s) + Xi3 s * (2 * (a 0 s) * epsF s * (z 2 s) * (z 3 s)) := by
      funext s; exact czSplit_2_2 _ _ _ s
    rw [e]
    refine IntervalIntegrable.add (ContinuousOn.intervalIntegrable_of_Icc lohi ?_) (Xi3_mul_intervalIntegrable ?_)
    · simp only [CZ_2_2]
      have := continuous_epsF.continuousOn (s := Icc (Real.log 14) (Real.log 700))
      have := (XiJ_continuous 0 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
      have := (XiJ_continuous 1 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
      have := (XiJ_continuous 2 (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))
      have := ha.1 0 (by norm_num)
      have := ha.1 1 (by norm_num)
      have := ha.1 2 (by norm_num)
      have := ha.1 3 (by norm_num)
      have := ha.1 4 (by norm_num)
      have := hz.1 0 (by norm_num)
      have := hz.1 1 (by norm_num)
      have := hz.1 2 (by norm_num)
      have := hz.1 3 (by norm_num)
      have := hz.1 4 (by norm_num)
      have := hz.1 5 (by norm_num)
      have := hz.1 6 (by norm_num)
      have := (XiC_continuous 0).continuousOn (s := Icc (Real.log 14) (Real.log 700))
      have := (XiC_continuous 1).continuousOn (s := Icc (Real.log 14) (Real.log 700))
      have := (XiC_continuous 2).continuousOn (s := Icc (Real.log 14) (Real.log 700))
      have := (XiC_continuous 3).continuousOn (s := Icc (Real.log 14) (Real.log 700))
      fun_prop
    · have := continuous_epsF.continuousOn (s := Icc (Real.log 14) (Real.log 700))
      have := ha.1 0 (by norm_num)
      have := hz.1 2 (by norm_num)
      have := hz.1 3 (by norm_num)
      fun_prop

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.A.divCut_2_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divCut_2_0
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.A.divCut_2_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divCut_2_1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.A.divCut_2_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divCut_2_2

end CWFlow.Hairclip.Step3.SA.D1.Asm2.A
