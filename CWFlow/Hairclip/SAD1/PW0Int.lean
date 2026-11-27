import CWFlow.Hairclip.SAD1.PW0Pt

/-!
# D1_PW0: the level-0 integrals piece by piece (Steps 2–5 of `SA:` §A:sec:proof)

Records `writeup/lean_wp/D1_PW0/`. New file. At a fixed interior time, with `z_k = zJ`, `A_i^{(r)} = aJ`:

* `Qs` = the PW0 integrand `Σ_i CZ_{0,i}` (`Qs_int`: interval integrable on `[ln 14, ln 700]`);
* `ibp_half`: `∫ G z₀z₁ = −½ ∫ G′ z₀²` for `G` vanishing at both ends;
* `Gr`, `Grd`: the ramp coefficient `εω(rem₁P₁ + rem₂P₂)` of pair (0,1), `m ≤ 2`, and its derivative in the basis
  `DR` (`Gr_hasDerivAt`); `Gr` vanishes at `ln 14`, `ln 28` (Lemma P case (iii): no point term);
* `piece_mid`: on a piece of the core `[ln 28, ln 350]` (no cutoff), `∫ Qs ≤ ∫ΘỸz₁² + YC₀∫Θz₀² − D∫Θz₂²`;
* `piece_ramp`, `piece_out`: the same plus the ramp source terms and the outer T2 terms.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW0

open Cut (epsF om rem1 rem2 tin tout XiJ XiC)
open CWFlow.Hairclip.Step3.SA.D1.Div

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- The PW0 integrand. -/
def Qs (B : BSData) (τ' τ s : ℝ) : ℝ :=
  CZ_0_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s)
    + CZ_0_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s)
    + CZ_0_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)

/-- The base part `Θ·baseQ`. -/
def bQ (B : BSData) (τ' τ s : ℝ) : ℝ :=
  Th s * baseQ (aJ B τ 0 0 s) (aJ B τ 0 1 s) (aJ B τ 0 2 s) (aJ B τ 1 0 s) (aJ B τ 1 1 s) (aJ B τ 2 0 s)
    (aJ B τ 2 1 s) (zJ B τ' τ 0 s) (zJ B τ' τ 1 s) (zJ B τ' τ 2 s)

/-- The cutoff part `εω·cutQ`. -/
def cQ (B : BSData) (τ' τ s : ℝ) : ℝ :=
  K0 s * cutQ (rem1 s) (rem2 s) (R3 s) (aJ B τ 0 0 s) (aJ B τ 1 0 s) (aJ B τ 2 0 s) (aJ B τ 2 1 s)
    (zJ B τ' τ 0 s) (zJ B τ' τ 1 s)

theorem Qs_eq (B : BSData) (τ' τ s : ℝ) : Qs B τ' τ s = bQ B τ' τ s + cQ B τ' τ s := by
  unfold Qs bQ cQ; exact CZ_decomp s _ _ _ _

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

theorem cz (k : ℕ) : ContinuousOn (zJ B τ' τ k) (Icc lo hi) := (jetOn_zJR h.toReg hlt hτ (k + 1)).1 k (by omega)
theorem ca (i r : ℕ) : ContinuousOn (aJ B τ i r) (Icc lo hi) := (jetOn_aJR h.toReg hτ i (r + 1)).1 r (by omega)
theorem dz (k : ℕ) {s : ℝ} (hs : s ∈ Ioo lo hi) : HasDerivAt (zJ B τ' τ k) (zJ B τ' τ (k + 1) s) s :=
  (jetOn_zJR h.toReg hlt hτ (k + 1)).2 k (by omega) s hs
theorem da (i r : ℕ) {s : ℝ} (hs : s ∈ Ioo lo hi) : HasDerivAt (aJ B τ i r) (aJ B τ i (r + 1) s) s :=
  (jetOn_aJR h.toReg hτ i (r + 1)).2 r (by omega) s hs

theorem bQ_cont : ContinuousOn (bQ B τ' τ) (Icc lo hi) := by
  unfold bQ baseQ
  have := cz h hlt hτ 0; have := cz h hlt hτ 1; have := cz h hlt hτ 2
  have := ca h hlt hτ 0 0; have := ca h hlt hτ 0 1; have := ca h hlt hτ 0 2; have := ca h hlt hτ 1 0
  have := ca h hlt hτ 1 1; have := ca h hlt hτ 2 0; have := ca h hlt hτ 2 1
  have := continuous_Th.continuousOn (s := Icc lo hi)
  fun_prop

theorem Qs_int : IntervalIntegrable (Qs B τ' τ) volume lo hi := by
  -- integrability of the `CZ` forms from the split of `CZ_0_2` and continuity
  have c0 : ContinuousOn (fun s => CZ_0_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s)
      (fun k => zJ B τ' τ k s)) (Icc lo hi) := by
    simp only [CZ_0_0, XiJ]
    have := Cut.continuous_epsF.continuousOn (s := Icc lo hi)
    have := continuous_wA.continuousOn (s := Icc lo hi); have := Cut.continuous_Xi1.continuousOn (s := Icc lo hi)
    have := cz h hlt hτ 0; have := cz h hlt hτ 1; have := cz h hlt hτ 2
    have := ca h hlt hτ 0 0; have := ca h hlt hτ 0 1; have := ca h hlt hτ 0 2
    fun_prop
  have c1 : ContinuousOn (fun s => CZ_0_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s)
      (fun k => zJ B τ' τ k s)) (Icc lo hi) := by
    simp only [CZ_0_1, XiJ]
    have := Cut.continuous_epsF.continuousOn (s := Icc lo hi)
    have := continuous_wA.continuousOn (s := Icc lo hi); have := Cut.continuous_Xi1.continuousOn (s := Icc lo hi)
    have := Cut.continuous_Xi2.continuousOn (s := Icc lo hi)
    have := cz h hlt hτ 0; have := cz h hlt hτ 1
    have := ca h hlt hτ 1 0; have := ca h hlt hτ 1 1
    fun_prop
  have c2 : ContinuousOn (fun s => CZ_0_2 (epsF s) (fun m => XiC m s) (fun r => aJ B τ 2 r s)
      (fun k => zJ B τ' τ k s)) (Icc lo hi) := by
    simp only [CZ_0_2, XiC]
    have := Cut.continuous_epsF.continuousOn (s := Icc lo hi)
    have := continuous_wA.continuousOn (s := Icc lo hi); have := Cut.continuous_Xi1.continuousOn (s := Icc lo hi)
    have := Cut.continuous_Xi2.continuousOn (s := Icc lo hi)
    have := cz h hlt hτ 0; have := cz h hlt hτ 1; have := cz h hlt hτ 2
    have := ca h hlt hτ 2 0; have := ca h hlt hτ 2 1
    simp only [mul_zero, zero_mul, add_zero, sub_zero]
    fun_prop
  have c3 : ContinuousOn (fun s => 2 * aJ B τ 2 0 s * epsF s * zJ B τ' τ 0 s * zJ B τ' τ 1 s) (Icc lo hi) := by
    have := Cut.continuous_epsF.continuousOn (s := Icc lo hi)
    have := cz h hlt hτ 0; have := cz h hlt hτ 1; have := ca h hlt hτ 2 0
    fun_prop
  have i3 := Cut.Xi3_mul_intervalIntegrable c3
  have e : Qs B τ' τ = fun s => CZ_0_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s)
      + CZ_0_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s)
      + (CZ_0_2 (epsF s) (fun m => XiC m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)
        + Cut.Xi3 s * (2 * aJ B τ 2 0 s * epsF s * zJ B τ' τ 0 s * zJ B τ' τ 1 s)) := by
    funext s; unfold Qs; rw [Cut.czSplit_0_2]
  rw [e]
  exact ((c0.intervalIntegrable_of_Icc Cut.lohi).add (c1.intervalIntegrable_of_Icc Cut.lohi)).add
    ((c2.intervalIntegrable_of_Icc Cut.lohi).add i3)

end Fixed

/-! ### One integration by parts -/

theorem ibp_half {G Gd z0 z1 : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (cG : ContinuousOn G (Icc a b))
    (cGd : ContinuousOn Gd (Icc a b)) (cz0 : ContinuousOn z0 (Icc a b)) (cz1 : ContinuousOn z1 (Icc a b))
    (dG : ∀ x ∈ Ioo a b, HasDerivAt G (Gd x) x) (dz0 : ∀ x ∈ Ioo a b, HasDerivAt z0 (z1 x) x)
    (hGa : G a = 0) (hGb : G b = 0) :
    (∫ x in a..b, G x * (z0 x * z1 x)) = ∫ x in a..b, (-(1 / 2)) * Gd x * z0 x ^ 2 := by
  have hF : ∀ x ∈ Ioo a b, HasDerivAt (fun x => G x * z0 x ^ 2 / 2)
      (Gd x * z0 x ^ 2 / 2 + G x * (z0 x * z1 x)) x := fun x hx => by
    have := ((dG x hx).mul ((dz0 x hx).pow 2)).div_const 2
    exact this.congr_deriv (by simp; ring)
  have cF : ContinuousOn (fun x => G x * z0 x ^ 2 / 2) (Icc a b) := (cG.mul (cz0.pow 2)).div_const _
  have i1 : IntervalIntegrable (fun x => Gd x * z0 x ^ 2 / 2) volume a b :=
    ((cGd.mul (cz0.pow 2)).div_const _).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun x => G x * (z0 x * z1 x)) volume a b :=
    (cG.mul (cz0.mul cz1)).intervalIntegrable_of_Icc hab
  have := integral_eq_sub_of_hasDerivAt_of_le hab cF hF (i1.add i2)
  rw [hGa, hGb, intervalIntegral.integral_add i1 i2] at this
  simp only [zero_mul, zero_div, sub_zero] at this
  have e : (∫ x in a..b, (-(1 / 2)) * Gd x * z0 x ^ 2) = -(∫ x in a..b, Gd x * z0 x ^ 2 / 2) := by
    rw [← intervalIntegral.integral_neg]; congr 1; funext x; ring
  rw [e]; linarith

/-! ### The ramp coefficient of pair (0,1), `m ≤ 2` -/

def P1f (B : BSData) (τ s : ℝ) : ℝ := 2 * aJ B τ 0 0 s + 6 * aJ B τ 1 0 s + 28 * aJ B τ 2 0 s - 6 * aJ B τ 2 1 s
def P2f (B : BSData) (τ s : ℝ) : ℝ := -2 * aJ B τ 1 0 s - 14 * aJ B τ 2 0 s + 2 * aJ B τ 2 1 s
def P1d (B : BSData) (τ s : ℝ) : ℝ := 2 * aJ B τ 0 1 s + 6 * aJ B τ 1 1 s + 28 * aJ B τ 2 1 s - 6 * aJ B τ 2 2 s
def P2d (B : BSData) (τ s : ℝ) : ℝ := -2 * aJ B τ 1 1 s - 14 * aJ B τ 2 1 s + 2 * aJ B τ 2 2 s

def Gr (B : BSData) (τ s : ℝ) : ℝ := K0 s * (rem1 s * P1f B τ s + rem2 s * P2f B τ s)
def Grd (B : BSData) (τ s : ℝ) : ℝ :=
  K0 s * (NumD1.DR_1_1 (tin s) * P1f B τ s - 4 * NumD1.DR_1_0 (tin s) * P1f B τ s
    + NumD1.DR_1_0 (tin s) * P1d B τ s + NumD1.DR_2_1 (tin s) * P2f B τ s
    - 4 * NumD1.DR_2_0 (tin s) * P2f B τ s + NumD1.DR_2_0 (tin s) * P2d B τ s)

theorem hasDerivAt_K0 (s : ℝ) : HasDerivAt K0 (-5 * K0 s) s :=
  ((Cut.hasDerivAt_epsF s).mul (Cut.hasDerivAt_om s)).congr_deriv (by simp only [K0]; ring)

theorem lo_lt_l28 : lo < Real.log 28 := Real.log_lt_log (by norm_num) (by norm_num)
theorem l28_lt_hi : Real.log 28 < hi := Real.log_lt_log (by norm_num) (by norm_num)

theorem ramp_sub {s : ℝ} (hs : s ∈ Ioo lo (Real.log 28)) : s ∈ Ioo lo hi := ⟨hs.1, hs.2.trans l28_lt_hi⟩

theorem ramp_not_brk {s : ℝ} (hs : s ∈ Ioo lo (Real.log 28)) : s ∉ Cut.brk := by
  have := NumD1.log28_lt_log350; have := Real.log_lt_log (by norm_num : (0 : ℝ) < 350) (by norm_num : (350 : ℝ) < 700)
  simp only [Cut.brk, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨hs.1.ne', hs.2.ne, ?_, ?_⟩ <;> intro e <;> linarith [hs.2]

section Fixed2

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

theorem Gr_hasDerivAt {s : ℝ} (hs : s ∈ Ioo lo (Real.log 28)) : HasDerivAt (Gr B τ) (Grd B τ s) s := by
  have hs' := ramp_sub hs
  obtain ⟨b1, b2, -, b11, b21, -, -⟩ := ramp_basis hs
  have d00 := da h hlt hτ 0 0 hs'; have d10 := da h hlt hτ 1 0 hs'; have d20 := da h hlt hτ 2 0 hs'
  have d21 := da h hlt hτ 2 1 hs'
  have hP1 : HasDerivAt (P1f B τ) (P1d B τ s) s := by
    have := (((d00.const_mul 2).add (d10.const_mul 6)).add (d20.const_mul 28)).sub (d21.const_mul 6)
    exact this.congr_deriv (by simp only [P1d]; try ring)
  have hP2 : HasDerivAt (P2f B τ) (P2d B τ s) s := by
    have := (((d10.const_mul (-2)).sub (d20.const_mul 14)).add (d21.const_mul 2))
    exact this.congr_deriv (by simp only [P2d]; try ring)
  have hr1 := NumD1.hasDerivAt_rem1 s
  have hr2 := NumD1.hasDerivAt_rem2 (ramp_not_brk hs)
  have := (hasDerivAt_K0 s).mul ((hr1.mul hP1).add (hr2.mul hP2))
  refine this.congr_deriv ?_
  simp only [Grd, Pi.add_apply, Pi.mul_apply]
  rw [← b11, ← b21, ← b1, ← b2]
  ring

theorem Gr_cont : ContinuousOn (Gr B τ) (Icc lo (Real.log 28)) := by
  have hsub : Icc lo (Real.log 28) ⊆ Icc lo hi := Icc_subset_Icc le_rfl l28_lt_hi.le
  have := (ca h hlt hτ 0 0).mono hsub; have := (ca h hlt hτ 1 0).mono hsub
  have := (ca h hlt hτ 2 0).mono hsub; have := (ca h hlt hτ 2 1).mono hsub
  have := continuous_K0.continuousOn (s := Icc lo (Real.log 28))
  have hr1 : Continuous rem1 := by unfold rem1; exact (continuous_const.mul Cut.continuous_eta).mul Cut.continuous_eta1
  have hr2 : Continuous rem2 := by
    unfold rem2
    exact (((continuous_const.mul Cut.continuous_eta).mul Cut.continuous_eta1).add
      (continuous_const.mul (Cut.continuous_eta1.pow 2))).add ((continuous_const.mul Cut.continuous_eta).mul Cut.continuous_eta2)
  have := hr1.continuousOn (s := Icc lo (Real.log 28)); have := hr2.continuousOn (s := Icc lo (Real.log 28))
  unfold Gr P1f P2f
  fun_prop

theorem Grd_cont : ContinuousOn (Grd B τ) (Icc lo (Real.log 28)) := by
  have hsub : Icc lo (Real.log 28) ⊆ Icc lo hi := Icc_subset_Icc le_rfl l28_lt_hi.le
  have := (ca h hlt hτ 0 0).mono hsub; have := (ca h hlt hτ 1 0).mono hsub
  have := (ca h hlt hτ 2 0).mono hsub; have := (ca h hlt hτ 2 1).mono hsub
  have := (ca h hlt hτ 0 1).mono hsub; have := (ca h hlt hτ 1 1).mono hsub
  have := (ca h hlt hτ 2 2).mono hsub
  have := continuous_K0.continuousOn (s := Icc lo (Real.log 28))
  have ht : Continuous tin := by unfold tin; fun_prop
  have := ((by unfold NumD1.DR_1_0; fun_prop : Continuous NumD1.DR_1_0).comp ht).continuousOn
    (s := Icc lo (Real.log 28))
  have := ((by unfold NumD1.DR_1_1; fun_prop : Continuous NumD1.DR_1_1).comp ht).continuousOn
    (s := Icc lo (Real.log 28))
  have := ((by unfold NumD1.DR_2_0; fun_prop : Continuous NumD1.DR_2_0).comp ht).continuousOn
    (s := Icc lo (Real.log 28))
  have := ((by unfold NumD1.DR_2_1; fun_prop : Continuous NumD1.DR_2_1).comp ht).continuousOn
    (s := Icc lo (Real.log 28))
  unfold Grd P1f P2f P1d P2d
  fun_prop

end Fixed2

theorem Gr_ends (B : BSData) (τ : ℝ) : Gr B τ lo = 0 ∧ Gr B τ (Real.log 28) = 0 := by
  obtain ⟨e0, e1, e2⟩ := Cut.eta_14
  have h1 : NumD1.DR_1_0 1 = Cut.rem1 (NumD1.sR 1) := NumD1.DR_1_0_eq ⟨zero_le_one, le_rfl⟩
  have h2 : NumD1.DR_2_0 1 = Cut.rem2 (NumD1.sR 1) := NumD1.DR_2_0_eq ⟨zero_le_one, le_rfl⟩
  have hs : NumD1.sR 1 = Real.log 28 := by unfold NumD1.sR; rw [Cut.log28_eq]; ring
  rw [hs] at h1 h2
  have v1 : NumD1.DR_1_0 1 = 0 := by unfold NumD1.DR_1_0; norm_num
  have v2 : NumD1.DR_2_0 1 = 0 := by unfold NumD1.DR_2_0; norm_num
  refine ⟨?_, ?_⟩
  · simp [Gr, rem1, rem2, e0, e1, e2]
  · simp [Gr, ← h1, ← h2, v1, v2]

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.Qs_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Qs_int
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.ibp_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ibp_half
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.Gr_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Gr_hasDerivAt
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.Gr_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Gr_ends

end CWFlow.Hairclip.Step3.SA.D1.PW0
