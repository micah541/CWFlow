import CWFlow.Hairclip.SAD1.NumD1L2
import CWFlow.Hairclip.SAD1.NumD1Link

/-!
# WP23b_S: link lemmas of the level-2 Num fields (`NumD1L2`)

Records `writeup/lean_wp/WP23b_S/`. New file; nothing existing is edited.

* The level-2 bases agree with the level-0/1 bases on the common keys (`BR_eq_DR`, `BR3_eq_D3R`, `BO_eq_DO`, `BO3_eq_DO3`).
* The quotient bases are the stated quotients (`BR_eq_t3`, `BO_eq_env`, `BO_eq_t3`): `BR = t³·BR3`, `BO = t(1−t)⁴·BOE`,
  `BO = (1−t)³·BO3` on their keys (polynomial identities, `ring`).
* `rampTab2_link`, `rampQ2_link`, `rampYoung2_link`: each level-2 ramp table field gives exactly the `htab` hypothesis
  `F y·y^(2M−1)/wW(y + yShift) ≤ tab M` of `Conv.ConvRampStatementT` for every weight `F ≤` the field profile
  (via `NumD1.tab_of_field`, as `NumD1.rampTab_link` at levels 0, 1).
* `rampPlain2_link`: a `RampPlain2` field bounds the class weight per `εω` on `y ∈ [14, 28]`.
* `outerEnv_link`: an `OuterEnv` field gives `|Σ c·BO| ≤ K·t(1 − t)⁴` on `[0, 1]`, i.e. `|w| ≤ K e` with `e = εω t(1−t)⁴`.
* `prof_major2`: `NumD1.prof_major` for the level-2 bases (entrywise `|c_true| ≤ c_lit`).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.NumD1L2

open NumD1 (Comps prof yR epsOmY convY tOfR)
open LemmaO (sPoly)

/-! ### Bases -/

theorem BR_eq_DR (t : ℝ) : BR 1 0 t = NumD1.DR 1 0 t ∧ BR 1 1 t = NumD1.DR 1 1 t ∧ BR 2 0 t = NumD1.DR 2 0 t ∧
    BR 2 1 t = NumD1.DR 2 1 t ∧ BR 3 0 t = NumD1.DR 3 0 t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show BR_1_0 t = NumD1.DR_1_0 t; unfold BR_1_0 NumD1.DR_1_0; ring
  · show BR_1_1 t = NumD1.DR_1_1 t; unfold BR_1_1 NumD1.DR_1_1; ring
  · show BR_2_0 t = NumD1.DR_2_0 t; unfold BR_2_0 NumD1.DR_2_0; ring
  · show BR_2_1 t = NumD1.DR_2_1 t; unfold BR_2_1 NumD1.DR_2_1; ring
  · show BR_3_0 t = NumD1.DR_3_0 t; unfold BR_3_0 NumD1.DR_3_0; ring

theorem BR3_eq_D3R (t : ℝ) : BR3 1 0 t = NumD1.D3R 1 0 t ∧ BR3 2 0 t = NumD1.D3R 2 0 t := by
  refine ⟨?_, ?_⟩
  · show BR3_1_0 t = NumD1.D3R_1_0 t; unfold BR3_1_0 NumD1.D3R_1_0; ring
  · show BR3_2_0 t = NumD1.D3R_2_0 t; unfold BR3_2_0 NumD1.D3R_2_0; ring

theorem BO_eq_DO (t : ℝ) : BO 1 0 t = NumD1.DO 1 0 t ∧ BO 2 0 t = NumD1.DO 2 0 t ∧ BO 3 0 t = NumD1.DO 3 0 t := by
  refine ⟨?_, ?_, ?_⟩
  · show BO_1_0 t = NumD1.DO_1_0 t; unfold BO_1_0 NumD1.DO_1_0; ring
  · show BO_2_0 t = NumD1.DO_2_0 t; unfold BO_2_0 NumD1.DO_2_0; ring
  · show BO_3_0 t = NumD1.DO_3_0 t; unfold BO_3_0 NumD1.DO_3_0; ring

theorem BO3_eq_DO3 (t : ℝ) : BO3 1 0 t = NumD1.DO3 1 0 t := by
  show BO3_1_0 t = NumD1.DO3_1_0 t; unfold BO3_1_0 NumD1.DO3_1_0; ring

theorem BR_eq_t3 (t : ℝ) : BR 1 0 t = t ^ 3 * BR3 1 0 t ∧ BR 2 0 t = t ^ 3 * BR3 2 0 t := by
  refine ⟨?_, ?_⟩
  · show BR_1_0 t = t ^ 3 * BR3_1_0 t; unfold BR_1_0 BR3_1_0; ring
  · show BR_2_0 t = t ^ 3 * BR3_2_0 t; unfold BR_2_0 BR3_2_0; ring

theorem BO_eq_env (t : ℝ) : BO 1 0 t = t * (1 - t) ^ 4 * BOE 1 0 t ∧ BO 1 1 t = t * (1 - t) ^ 4 * BOE 1 1 t ∧
    BO 2 0 t = t * (1 - t) ^ 4 * BOE 2 0 t := by
  refine ⟨?_, ?_, ?_⟩
  · show BO_1_0 t = t * (1 - t) ^ 4 * BOE_1_0 t; unfold BO_1_0 BOE_1_0; ring
  · show BO_1_1 t = t * (1 - t) ^ 4 * BOE_1_1 t; unfold BO_1_1 BOE_1_1; ring
  · show BO_2_0 t = t * (1 - t) ^ 4 * BOE_2_0 t; unfold BO_2_0 BOE_2_0; ring

theorem BO_eq_t3 (t : ℝ) : BO 1 0 t = (1 - t) ^ 3 * BO3 1 0 t ∧ BO 2 0 t = (1 - t) ^ 3 * BO3 2 0 t := by
  refine ⟨?_, ?_⟩
  · show BO_1_0 t = (1 - t) ^ 3 * BO3_1_0 t; unfold BO_1_0 BO3_1_0; ring
  · show BO_2_0 t = (1 - t) ^ 3 * BO3_2_0 t; unfold BO_2_0 BO3_2_0; ring

/-! ### Ramp tables → the `htab` hypothesis of `ConvRampStatementT` -/

theorem rampTab2_link {l : Comps} {M : ℕ} {lit : ℝ} (h : RampTab2 l M lit) {F : ℝ → ℝ}
    (hF : ∀ y ∈ Icc (14 : ℝ) 28, F y ≤ prof BR l (tOfR y) * epsOmY y) :
    ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * (M : ℤ) - 1) / wW (y + yShift) ≤ lit :=
  NumD1.tab_of_field (g := fun t => prof BR l t * epsOmY (yR t)) h fun y hy => by
    simpa only [NumD1.yR_tOfR (by linarith [hy.1] : (0 : ℝ) < y)] using hF y hy

theorem rampQ2_link {l : Comps} {Ghat YC : ℝ} {M : ℕ} {lit : ℝ} (h : RampQ2 l Ghat YC M lit) {F : ℝ → ℝ}
    (hF : ∀ y ∈ Icc (14 : ℝ) 28, F y ≤ prof BR l (tOfR y) * epsOmY y
      + (Ghat * (epsOmY y * sPoly (tOfR y) ^ 2) + YC * (epsOmY y * |NumD1.rhoR (tOfR y)| / 2))) :
    ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * (M : ℤ) - 1) / wW (y + yShift) ≤ lit :=
  NumD1.tab_of_field (g := fun t => prof BR l t * epsOmY (yR t)
      + (Ghat * (epsOmY (yR t) * sPoly t ^ 2) + YC * (epsOmY (yR t) * |NumD1.rhoR t| / 2))) h fun y hy => by
    simpa only [NumD1.yR_tOfR (by linarith [hy.1] : (0 : ℝ) < y)] using hF y hy

theorem rampYoung2_link {l : Comps} {M : ℕ} {lit : ℝ} (h : RampYoung2 l M lit) {F : ℝ → ℝ}
    (hF : ∀ y ∈ Icc (14 : ℝ) 28,
      F y ≤ (prof BR3 l (tOfR y) / (10 - 15 * tOfR y + 6 * tOfR y ^ 2)) ^ 2 * epsOmY y) :
    ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * (M : ℤ) - 1) / wW (y + yShift) ≤ lit :=
  NumD1.tab_of_field (g := fun t => (prof BR3 l t / (10 - 15 * t + 6 * t ^ 2)) ^ 2 * epsOmY (yR t)) h fun y hy => by
    simpa only [NumD1.yR_tOfR (by linarith [hy.1] : (0 : ℝ) < y)] using hF y hy

/-- A plain ramp class sup bounds the class weight per `εω` on the ramp. -/
theorem rampPlain2_link {l : Comps} {lit : ℝ} (h : RampPlain2 l lit) {y : ℝ} (hy : y ∈ Icc (14 : ℝ) 28) :
    prof BR l (tOfR y) ≤ lit :=
  h _ (NumD1.tOfR_mem hy)

/-! ### Outer envelope -/

theorem prof_nonneg (B : ℕ → ℕ → ℝ → ℝ) {l : Comps} (hl : ∀ c ∈ l, 0 ≤ c.2.2) (t : ℝ) : 0 ≤ prof B l t := by
  unfold prof
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  exact mul_nonneg (hl c hc) (abs_nonneg _)

/-- `prof BO l t = t(1 − t)⁴·prof BOE l t` on `[0, 1]` for lists on the envelope keys. -/
theorem prof_BO_eq_env {l : Comps} (hl : ∀ c ∈ l, (c.1 = 1 ∧ c.2.1 = 0) ∨ (c.1 = 1 ∧ c.2.1 = 1) ∨ (c.1 = 2 ∧ c.2.1 = 0))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : prof BO l t = t * (1 - t) ^ 4 * prof BOE l t := by
  have he : 0 ≤ t * (1 - t) ^ 4 := mul_nonneg ht.1 (pow_nonneg (by linarith [ht.2]) _)
  unfold prof
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  obtain ⟨e1, e2, e3⟩ := BO_eq_env t
  rcases hl c hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, e1, abs_mul, abs_of_nonneg he]; ring
  · rw [h1, h2, e2, abs_mul, abs_of_nonneg he]; ring
  · rw [h1, h2, e3, abs_mul, abs_of_nonneg he]; ring

/-- **Envelope link**: an `OuterEnv l K` field gives `prof BO l t ≤ K·t(1 − t)⁴` on `[0, 1]`, i.e. `|w| ≤ K·e` with
`e = εω·t(1 − t)⁴` (`outer_L2.supEnv`). -/
theorem outerEnv_link {l : Comps} {K : ℝ} (h : OuterEnv l K)
    (hl : ∀ c ∈ l, (c.1 = 1 ∧ c.2.1 = 0) ∨ (c.1 = 1 ∧ c.2.1 = 1) ∨ (c.1 = 2 ∧ c.2.1 = 0))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : prof BO l t ≤ K * (t * (1 - t) ^ 4) := by
  have he : 0 ≤ t * (1 - t) ^ 4 := mul_nonneg ht.1 (pow_nonneg (by linarith [ht.2]) _)
  rw [prof_BO_eq_env hl ht, mul_comm K]
  exact mul_le_mul_of_nonneg_left (h t ht) he

/-- `NumD1.prof_major` for any basis (re-exported for the level-2 bases). -/
theorem prof_major2 (B : ℕ → ℕ → ℝ → ℝ) {lt l : Comps}
    (h : List.Forall₂ (fun a e => a.1 = e.1 ∧ a.2.1 = e.2.1 ∧ |a.2.2| ≤ e.2.2) lt l) (t : ℝ) :
    |(lt.map fun c => c.2.2 * B c.1 c.2.1 t).sum| ≤ prof B l t :=
  NumD1.prof_major B h t

set_option pp.parens true in
#check @outerEnv_link

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1L2.BR_eq_DR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BR_eq_DR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1L2.BO_eq_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BO_eq_env
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1L2.rampQ2_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampQ2_link
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1L2.outerEnv_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outerEnv_link

end CWFlow.Hairclip.Step3.SA.D1.NumD1L2
