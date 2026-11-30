import CWFlow.Hairclip.E02S.NlAsm1

/-!
# WP20R, E0_nl unit N9: assembly

* `NlHyp.reg_full`: one region of the core, `∫_r(F₁ + F₂) ≤ cubGen_r + ∫_r ρ qf(palin)`;
* `NlHyp.core_bound`: `∫₀^{x_χ₀}(F₁ + F₂) ≤ cubE0 + alinE0 + C_dr|α|A²`;
* `NlHyp.strip_bound`: `∫_strip(F₁ + F₂) ≤ 𝓗₈ + 𝓗₁` (needs `0 ≤ IRW`);
* **`E0_nl_of_IRW`**: `E0_nl_statement` with the one extra hypothesis `0 ≤ C.IRW` (the statement's own `NumE0T.strip`
  gives `∫ρ²/W ≤ IRW²` only); **`E0_nl_hair`**: the hair instance (`eiC`, `e02C`), where `0 ≤ IRW` is a `norm_num`
  fact, i.e. `E0_nl_statement` specialised to the verifier's constants, with no extra hypothesis.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S.NlJ

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : E02C} {α : ℝ} {w : ℝ → ℝ}

/-- `ρ qf(palin)` along `x`. -/
def nlQ (C : E02C) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := rho x * qf (palin C |α|) (w x) (deriv w x) (iteratedDeriv 2 w x)

theorem NlHyp.contQ (h : NlHyp S D (B := B) C α (w := w)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S.xChi1) :
    IntervalIntegrable (nlQ C α w) volume a b := by
  have c0 : ContinuousOn w (Icc a b) := by simpa using h.contOn_w (j := 0) (by norm_num) ha hb
  have c1 : ContinuousOn (deriv w) (Icc a b) := by simpa using h.contOn_w (j := 1) (by norm_num) ha hb
  have c2 : ContinuousOn (iteratedDeriv 2 w) (Icc a b) := h.contOn_w (j := 2) (by norm_num) ha hb
  have cr : ContinuousOn rho (Icc a b) := EI.continuous_rho.continuousOn
  exact ContinuousOn.intervalIntegrable_of_Icc hab (by unfold nlQ qf; fun_prop)

theorem NlHyp.F_int (h : NlHyp S D (B := B) C α (w := w)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S.xChi1) :
    IntervalIntegrable (fun x => nlF1 S D α w x + nlF2 S D α w x) volume a b :=
  ii_mono ha hab hb (h.f1_int.add h.f2_int)

/-- **One core region.** -/
theorem NlHyp.reg_full (h : NlHyp S D (B := B) C α (w := w)) {lo hi : ℝ} (hlo : 0 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ S.xChi0) {c : CubC} (hc : c.Nonneg) {s0 s1 : ℝ}
    (hs : ∀ x ∈ Icc lo hi, |w x| ≤ s0 ∧ |deriv w x| ≤ s1)
    (hcf : ∀ x ∈ Icc lo hi, |R3 S D 1 0 0 α x (w x) (deriv w x) (iteratedDeriv 2 w x)|
      ≤ 1 / 2 * cfGen c (w x) (deriv w x) (iteratedDeriv 2 w x)) :
    ∫ x in lo..hi, (nlF1 S D α w x + nlF2 S D α w x)
      ≤ cubGen c (normsOf S w).A (normsOf S w).W1 (normsOf S w).B s0 s1 + ∫ x in lo..hi, nlQ C α w x := by
  have hb := hhi.trans h.xChi0_le_b
  have c0 : ContinuousOn w (Icc lo hi) := by simpa using h.contOn_w (j := 0) (by norm_num) hlo hb
  have c1 : ContinuousOn (deriv w) (Icc lo hi) := by simpa using h.contOn_w (j := 1) (by norm_num) hlo hb
  have c2 : ContinuousOn (iteratedDeriv 2 w) (Icc lo hi) := h.contOn_w (j := 2) (by norm_num) hlo hb
  have cr : ContinuousOn rho (Icc lo hi) := EI.continuous_rho.continuousOn
  have iG : IntervalIntegrable (fun x => rho x * (1 / 2 * cfGen c (w x) (deriv w x) (iteratedDeriv 2 w x)))
      volume lo hi := ContinuousOn.intervalIntegrable_of_Icc hlh (by simp only [cfGen]; fun_prop)
  have iQ := h.contQ hlo hlh hb
  have m : ∫ x in lo..hi, (nlF1 S D α w x + nlF2 S D α w x)
      ≤ ∫ x in lo..hi, (rho x * (1 / 2 * cfGen c (w x) (deriv w x) (iteratedDeriv 2 w x)) + nlQ C α w x) := by
    refine integral_mono_on hlh (h.F_int hlo hlh hb) (iG.add iQ) fun x hx => ?_
    have hx0 : x ≤ S.xChi0 := hx.2.trans hhi
    have hxc : x ∈ Icc 0 S.xChi0 := ⟨hlo.trans hx.1, hx0⟩
    have al := h.alin_pt hxc (w x) (deriv w x) (iteratedDeriv 2 w x)
    have r := (rho_pos x).le
    have tR := (le_abs_self (R3 S D 1 0 0 α x (w x) (deriv w x) (iteratedDeriv 2 w x))).trans (hcf x hx)
    simp only [nlF1, nlF2, nlQ, chiSq0_core S hx0, chiSq_core S (j := 1) le_rfl (by norm_num) hx0,
      chiSq_core S (j := 2) (by norm_num) (by norm_num) hx0]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add tR al) r]
  refine m.trans ?_
  rw [integral_add iG iQ]
  linarith [h.reg_cub hlo hlh hhi hc hs]

/-- **The core.** -/
theorem NlHyp.core_bound (h : NlHyp S D (B := B) C α (w := w)) {CE : EIC} {P : EISup} {R : E02Sup}
    (hP : SupHyp w P) (hR : RegSupHyp w R) (hJ : JetBox16 w) (h8 : H8Box α w) (hs : E02Signs C) :
    ∫ x in (0 : ℝ)..S.xChi0, (nlF1 S D α w x + nlF2 S D α w x)
      ≤ cubE0 C CE (normsOf S w) P R + alinE0 C |α| (normsOf S w) + C.C_DR_CORE * |α| * (normsOf S w).A ^ 2 := by
  have hx0 := h.xChi0_pos
  have hc0lo : (16.25 : ℝ) ≤ S.xChi0 := by have := h.tipHi; unfold Shrinker.xChi0; linarith
  have hc0hi : S.xChi0 ≤ 31.25 := by have := h.tipLo; unfold Shrinker.xChi0; linarith
  have hb := h.xChi0_le_b
  have hα : |α| ≤ 1e-3 := h.box.1.trans (by norm_num)
  -- region data
  have cfr : ∀ (r : Fin 7) (lo hi : ℝ) (c : CubC), cfLo r = lo → cfHi S r = hi →
      (∀ h0 h1 h2, cfSum C r h0 h1 h2 = cfGen c h0 h1 h2) →
      (∀ x ∈ Icc lo hi, |w x| ≤ 0.01 ∧ |deriv w x| ≤ 0.01) →
      ∀ x ∈ Icc lo hi, |R3 S D 1 0 0 α x (w x) (deriv w x) (iteratedDeriv 2 w x)|
        ≤ 1 / 2 * cfGen c (w x) (deriv w x) (iteratedDeriv 2 w x) := by
    intro r lo hi c hlo hhi hcs hbx x hx
    have := h.t.cf r x (by rw [hlo, hhi]; exact hx) α (w x) (deriv w x) (iteratedDeriv 2 w x) hα (hbx x hx).1 (hbx x hx).2
    rwa [hcs] at this
  have jb : ∀ x ∈ Icc (0 : ℝ) 16.25, |w x| ≤ 0.01 ∧ |deriv w x| ≤ 0.01 := fun x hx =>
    ⟨(hJ x hx).1.trans (by norm_num), (hJ x hx).2.trans (by norm_num)⟩
  have jb6 : ∀ x ∈ Icc (16.25 : ℝ) S.xChi0, |w x| ≤ 0.01 ∧ |deriv w x| ≤ 0.01 := fun x hx =>
    h8.1.2 x ⟨by rw [xIR1_eq]; exact hx.1, hx.2.trans hc0hi⟩
  have sub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 16.25 → ∀ x ∈ Icc a b, x ∈ Icc (0 : ℝ) 16.25 :=
    fun ha hb x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
  have rs : ∀ r : Fin 6, ∀ x ∈ Icc (regLo r) (regHi r), |w x| ≤ R.rs r 0 ∧ |deriv w x| ≤ R.rs r 1 := by
    intro r x hx
    have a := hR.rs r 0 x hx
    have b := hR.rs r 1 x hx
    simp only [Fin.val_zero, iteratedDeriv_zero, Fin.val_one, iteratedDeriv_one] at a b
    exact ⟨a, b⟩
  have rs6 : ∀ x ∈ Icc (16.25 : ℝ) S.xChi0, |w x| ≤ sFar CE P 0 ∧ |deriv w x| ≤ sFar CE P 1 := by
    intro x hx
    have hx' : x ∈ Icc xIR1 34.25 := ⟨by rw [xIR1_eq]; exact hx.1, hx.2.trans (by linarith)⟩
    have v := (EI.v_Z1 h.reg ⟨hx'.1, by norm_num [xOR0]; linarith [hx'.2]⟩).1
    refine ⟨by simpa [sFar] using hP.S0s x hx', ?_⟩
    have := hP.sI1r x hx'
    rw [v] at this
    simp only [sFar, Matrix.cons_val_one, Matrix.head_cons]
    exact this.trans (le_max_left _ _)
  -- the seven regions
  have b0 := h.reg_full (lo := 0) (hi := 1) le_rfl (by norm_num) (by linarith) (cubC0_nonneg hs)
    (by simpa [regLo, regHi] using rs 0) (cfr 0 0 1 (cubC0 C) (by simp [cfLo]) (by simp [cfHi])
      (fun _ _ _ => by simp [cfSum, cfSum0_eq]) fun x hx => jb x (sub le_rfl (by norm_num) x hx))
  have b1 := h.reg_full (lo := 1) (hi := 2) (by norm_num) (by norm_num) (by linarith) (cubC1_nonneg hs)
    (by simpa [regLo, regHi] using rs 1) (cfr 1 1 2 (cubC1 C) (by simp [cfLo]) (by simp [cfHi])
      (fun _ _ _ => by simp [cfSum, cfSum1_eq]) fun x hx => jb x (sub (by norm_num) (by norm_num) x hx))
  have b2 := h.reg_full (lo := 2) (hi := 4) (by norm_num) (by norm_num) (by linarith) (cubC2_nonneg hs)
    (by simpa [regLo, regHi] using rs 2) (cfr 2 2 4 (cubC2 C) (by simp [cfLo]) (by simp [cfHi])
      (fun _ _ _ => by simp [cfSum, cfSum2_eq]) fun x hx => jb x (sub (by norm_num) (by norm_num) x hx))
  have b3 := h.reg_full (lo := 4) (hi := 8) (by norm_num) (by norm_num) (by linarith) (cubC3_nonneg hs)
    (by simpa [regLo, regHi] using rs 3) (cfr 3 4 8 (cubC3 C) (by simp [cfLo]) (by simp [cfHi])
      (fun _ _ _ => by simp [cfSum, cfSum3_eq]) fun x hx => jb x (sub (by norm_num) (by norm_num) x hx))
  have b4 := h.reg_full (lo := 8) (hi := 12) (by norm_num) (by norm_num) (by linarith) (cubC4_nonneg hs)
    (by simpa [regLo, regHi] using rs 4) (cfr 4 8 12 (cubC4 C) (by simp [cfLo]) (by simp [cfHi])
      (fun _ _ _ => by simp [cfSum, cfSum4_eq]) fun x hx => jb x (sub (by norm_num) (by norm_num) x hx))
  have b5 := h.reg_full (lo := 12) (hi := 16.25) (by norm_num) (by norm_num) hc0lo (cubC5_nonneg hs)
    (by simpa [regLo, regHi] using rs 5) (cfr 5 12 16.25 (cubC5 C) (by simp [cfLo]) (by simp [cfHi])
      (fun _ _ _ => by simp [cfSum, cfSum5_eq]) fun x hx => jb x (sub (by norm_num) le_rfl x hx))
  have b6 := h.reg_full (lo := 16.25) (hi := S.xChi0) (by norm_num) hc0lo le_rfl (cubC6_nonneg hs)
    rs6 (cfr 6 16.25 S.xChi0 (cubC6 C) (by simp [cfLo]) (by simp [cfHi])
      (fun _ _ _ => by simp [cfSum, cfSum6_eq]) jb6)
  -- adjacent intervals
  have iF := fun a b (ha : (0 : ℝ) ≤ a) (hab : a ≤ b) (hb' : b ≤ S.xChi0) => h.F_int ha hab (hb'.trans hb)
  have iQ := fun a b (ha : (0 : ℝ) ≤ a) (hab : a ≤ b) (hb' : b ≤ S.xChi0) => h.contQ ha hab (hb'.trans hb)
  have sF : ∫ x in (0 : ℝ)..S.xChi0, (nlF1 S D α w x + nlF2 S D α w x)
      = (∫ x in (0 : ℝ)..1, (nlF1 S D α w x + nlF2 S D α w x)) + (∫ x in (1 : ℝ)..2, (nlF1 S D α w x + nlF2 S D α w x))
        + (∫ x in (2 : ℝ)..4, (nlF1 S D α w x + nlF2 S D α w x)) + (∫ x in (4 : ℝ)..8, (nlF1 S D α w x + nlF2 S D α w x))
        + (∫ x in (8 : ℝ)..12, (nlF1 S D α w x + nlF2 S D α w x))
        + (∫ x in (12 : ℝ)..16.25, (nlF1 S D α w x + nlF2 S D α w x))
        + ∫ x in (16.25 : ℝ)..S.xChi0, (nlF1 S D α w x + nlF2 S D α w x) := by
    rw [integral_add_adjacent_intervals (iF 0 1 le_rfl (by norm_num) (by linarith)) (iF 1 2 (by norm_num) (by norm_num) (by linarith)),
      integral_add_adjacent_intervals (iF 0 2 le_rfl (by norm_num) (by linarith)) (iF 2 4 (by norm_num) (by norm_num) (by linarith)),
      integral_add_adjacent_intervals (iF 0 4 le_rfl (by norm_num) (by linarith)) (iF 4 8 (by norm_num) (by norm_num) (by linarith)),
      integral_add_adjacent_intervals (iF 0 8 le_rfl (by norm_num) (by linarith)) (iF 8 12 (by norm_num) (by norm_num) (by linarith)),
      integral_add_adjacent_intervals (iF 0 12 le_rfl (by norm_num) (by linarith)) (iF 12 16.25 (by norm_num) (by norm_num) hc0lo),
      integral_add_adjacent_intervals (iF 0 16.25 le_rfl (by norm_num) hc0lo) (iF 16.25 S.xChi0 (by norm_num) hc0lo le_rfl)]
  have sQ : ∫ x in (0 : ℝ)..S.xChi0, nlQ C α w x
      = (∫ x in (0 : ℝ)..1, nlQ C α w x) + (∫ x in (1 : ℝ)..2, nlQ C α w x) + (∫ x in (2 : ℝ)..4, nlQ C α w x)
        + (∫ x in (4 : ℝ)..8, nlQ C α w x) + (∫ x in (8 : ℝ)..12, nlQ C α w x) + (∫ x in (12 : ℝ)..16.25, nlQ C α w x)
        + ∫ x in (16.25 : ℝ)..S.xChi0, nlQ C α w x := by
    rw [integral_add_adjacent_intervals (iQ 0 1 le_rfl (by norm_num) (by linarith)) (iQ 1 2 (by norm_num) (by norm_num) (by linarith)),
      integral_add_adjacent_intervals (iQ 0 2 le_rfl (by norm_num) (by linarith)) (iQ 2 4 (by norm_num) (by norm_num) (by linarith)),
      integral_add_adjacent_intervals (iQ 0 4 le_rfl (by norm_num) (by linarith)) (iQ 4 8 (by norm_num) (by norm_num) (by linarith)),
      integral_add_adjacent_intervals (iQ 0 8 le_rfl (by norm_num) (by linarith)) (iQ 8 12 (by norm_num) (by norm_num) (by linarith)),
      integral_add_adjacent_intervals (iQ 0 12 le_rfl (by norm_num) (by linarith)) (iQ 12 16.25 (by norm_num) (by norm_num) hc0lo),
      integral_add_adjacent_intervals (iQ 0 16.25 le_rfl (by norm_num) hc0lo) (iQ 16.25 S.xChi0 (by norm_num) hc0lo le_rfl)]
  -- the global quadratic form
  have qB : ∫ x in (0 : ℝ)..S.xChi0, nlQ C α w x
      ≤ alinE0 C |α| (normsOf S w) + C.C_DR_CORE * |α| * (normsOf S w).A ^ 2 := by
    have c0 : ContinuousOn w (Icc 0 S.xChi0) := by simpa using h.contOn_w (j := 0) (by norm_num) le_rfl hb
    have c1 : ContinuousOn (deriv w) (Icc 0 S.xChi0) := by simpa using h.contOn_w (j := 1) (by norm_num) le_rfl hb
    have c2 : ContinuousOn (iteratedDeriv 2 w) (Icc 0 S.xChi0) := h.contOn_w (j := 2) (by norm_num) le_rfl hb
    have q := int_qf_le hx0.le (fun x _ => (rho_pos x).le) EI.continuous_rho.continuousOn c0 c1 c2 h.palin_nonneg
      (N0 := (normsOf S w).A) (N1 := (normsOf S w).W1) (N2 := (normsOf S w).B)
      (by have := h.core_norm (j := 0) (by norm_num) le_rfl hx0.le le_rfl
          rw [iteratedDeriv_zero, iteratedDeriv_zero] at this
          exact this.trans_eq (by simp [normsOf, shapeRhoSq, normRhoSq, wl2]))
      (by have := h.core_norm (j := 1) (by norm_num) le_rfl hx0.le le_rfl
          rw [iteratedDeriv_one, iteratedDeriv_one] at this
          exact this.trans_eq (by simp [normsOf, shapeRhoSq, normRhoSq, wl2]))
      ((h.core_norm (j := 2) (by norm_num) le_rfl hx0.le le_rfl).trans_eq
          (by simp [normsOf, shapeRhoSq, normRhoSq, wl2]))
    refine q.trans (le_of_eq ?_)
    simp only [qfN, palin, alinE0]; ring
  have e0 : cubE0 C CE (normsOf S w) P R
      = cubGen (cubC0 C) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B (R.rs 0 0) (R.rs 0 1)
        + cubGen (cubC1 C) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B (R.rs 1 0) (R.rs 1 1)
        + cubGen (cubC2 C) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B (R.rs 2 0) (R.rs 2 1)
        + cubGen (cubC3 C) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B (R.rs 3 0) (R.rs 3 1)
        + cubGen (cubC4 C) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B (R.rs 4 0) (R.rs 4 1)
        + cubGen (cubC5 C) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B (R.rs 5 0) (R.rs 5 1)
        + cubGen (cubC6 C) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B (sFar CE P 0) (sFar CE P 1) := by
    simp only [cubE0, cubReg0_eq, cubReg1_eq, cubReg2_eq, cubReg3_eq, cubReg4_eq, cubReg5_eq, cubReg6_eq]
  rw [sF, e0]
  linarith [b0, b1, b2, b3, b4, b5, b6, sQ, qB]

/-- info: 'CWFlow.Hairclip.E02S.NlJ.NlHyp.core_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NlHyp.core_bound

end CWFlow.Hairclip.E02S.NlJ
