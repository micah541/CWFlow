import CWFlow.Hairclip.E02S.NlCubData

/-!
# WP20R, E0_nl unit N7: the core `[0, x_χ₀]`

On the core `χ = 1`, so the weight jets are `(1, 0, 0)`, `w̃ = w` (with derivatives up to order 2) and

  `∫₀^{x_χ₀} ρ(R3 + Σ acoef wᵢwⱼ) + ∫₀^{x_χ₀} ρ c_dr w² ≤ cubE0 + alinE0 + C_dr|α|A²`

(`core_bound`), from the fields `NumE0T.cf` (seven regions, `cfGen_le`, `int_qf_le`), `NumE0T.alin`, `NumE0T.cdr`,
the region sups (`RegSupHyp`, and on `[16.25, x_χ₀]` the base sups `S0s`, `sI1r`, `sI2r` through `v = w′` on `Z₁`),
the jet boxes `JetBox16` (regions 0–5) and `H8Box` (region 6), and `E02Signs`.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S.NlJ

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : E02C} {α : ℝ} {w : ℝ → ℝ}

theorem eq_of_left {f g : ℝ → ℝ} {c : ℝ} (hf : ContinuousAt f c) (hg : ContinuousAt g c)
    (h : ∀ y < c, f y = g y) : f c = g c := by
  have t1 : Tendsto f (𝓝[<] c) (𝓝 (f c)) := hf.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto f (𝓝[<] c) (𝓝 (g c)) := by
    refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using (h y hy).symm
  exact tendsto_nhds_unique t1 t2

theorem NlHyp.contDiffOn_wTilde (h : NlHyp S D (B := B) C α (w := w)) : ContDiffOn ℝ 3 (wTilde S w) EI.O61 :=
  ((EI.contDiff_chi S).contDiffOn).mul (h.reg.w4.of_le (by norm_num))

theorem NlHyp.xChi0_le_b (h : NlHyp S D (B := B) C α (w := w)) : S.xChi0 ≤ S.xChi1 := by
  unfold Shrinker.xChi0 Shrinker.xChi1; linarith

theorem NlHyp.wTilde_core (h : NlHyp S D (B := B) C α (w := w)) {j : ℕ} (hj : j ≤ 3) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ S.xChi0) : iteratedDeriv j (wTilde S w) x = iteratedDeriv j w x := by
  rcases lt_or_eq_of_le hx with hl | he
  · exact EI.iteratedDeriv_wTilde_of_ltL0 S hl j
  · subst he
    have hb1 := h.b_le
    have hb2 := h.xChi0_le_b
    have hO : S.xChi0 ∈ EI.O61 := ⟨by linarith, by linarith⟩
    refine eq_of_left ?_ ?_ fun y hy => EI.iteratedDeriv_wTilde_of_ltL0 S hy j
    · exact (EI.continuousOn_iteratedDeriv_of EI.isOpen_O61 h.contDiffOn_wTilde hj).continuousAt
        (EI.isOpen_O61.mem_nhds hO)
    · exact (EI.continuousOn_wj h.reg (by omega)).continuousAt (EI.isOpen_O61.mem_nhds hO)

theorem NlHyp.contOn_w (h : NlHyp S D (B := B) C α (w := w)) {j : ℕ} (hj : j ≤ 4) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ S.xChi1) : ContinuousOn (iteratedDeriv j w) (Icc a b) :=
  (EI.continuousOn_wj h.reg hj).mono fun x hx => h.mem61 ⟨ha.trans hx.1, hx.2.trans hb⟩

/-- `‖w^{(j)}‖_{ρ,[lo,hi]} ≤ ‖w̃^{(j)}‖_{ρ,[0,x_χ₁]}` on the core. -/
theorem NlHyp.core_norm (h : NlHyp S D (B := B) C α (w := w)) {j : ℕ} (hj : j ≤ 2) {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hlh : lo ≤ hi) (hhi : hi ≤ S.xChi0) :
    wl2 rho lo hi (iteratedDeriv j w) ≤ wl2 rho 0 S.xChi1 (iteratedDeriv j (wTilde S w)) := by
  have e : wl2 rho lo hi (iteratedDeriv j w) = wl2 rho lo hi (iteratedDeriv j (wTilde S w)) := by
    unfold wl2; congr 1
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hlh] at hx
    rw [h.wTilde_core (hj.trans (by norm_num)) (hlo.trans hx.1) (hx.2.trans hhi)]
  rw [e]
  refine wl2_mono_interval hlo hlh (hhi.trans h.xChi0_le_b) (fun x _ => (rho_pos x).le) ?_
  refine ii_W_sq_of_continuousOn h.b_pos EI.continuous_rho.continuousOn ?_
  exact (EI.continuousOn_iteratedDeriv_of (n := 3) EI.isOpen_O61 h.contDiffOn_wTilde (hj.trans (by norm_num))).mono
    fun x hx => h.mem61 hx

/-- **One region of the cubic table.** -/
theorem NlHyp.reg_cub (h : NlHyp S D (B := B) C α (w := w)) {lo hi : ℝ} (hlo : 0 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ S.xChi0) {c : CubC} (hc : c.Nonneg) {s0 s1 : ℝ}
    (hs : ∀ x ∈ Icc lo hi, |w x| ≤ s0 ∧ |deriv w x| ≤ s1) :
    ∫ x in lo..hi, rho x * (1 / 2 * cfGen c (w x) (deriv w x) (iteratedDeriv 2 w x))
      ≤ cubGen c (normsOf S w).A (normsOf S w).W1 (normsOf S w).B s0 s1 := by
  have hs0 : 0 ≤ s0 := (abs_nonneg _).trans (hs lo ⟨le_rfl, hlh⟩).1
  have hs1 : 0 ≤ s1 := (abs_nonneg _).trans (hs lo ⟨le_rfl, hlh⟩).2
  have hb := hhi.trans h.xChi0_le_b
  have c0 : ContinuousOn w (Icc lo hi) := by simpa using h.contOn_w (j := 0) (by norm_num) hlo hb
  have c1 : ContinuousOn (deriv w) (Icc lo hi) := by simpa using h.contOn_w (j := 1) (by norm_num) hlo hb
  have c2 : ContinuousOn (iteratedDeriv 2 w) (Icc lo hi) := h.contOn_w (j := 2) (by norm_num) hlo hb
  have cr : ContinuousOn rho (Icc lo hi) := EI.continuous_rho.continuousOn
  have i1 : IntervalIntegrable (fun x => rho x * (1 / 2 * cfGen c (w x) (deriv w x) (iteratedDeriv 2 w x)))
      volume lo hi := by
    refine ContinuousOn.intervalIntegrable_of_Icc hlh ?_
    simp only [cfGen]; fun_prop
  have i2 : IntervalIntegrable (fun x => rho x * qf (pc c s0 s1) (w x) (deriv w x) (iteratedDeriv 2 w x))
      volume lo hi := by
    refine ContinuousOn.intervalIntegrable_of_Icc hlh ?_
    simp only [qf]; fun_prop
  calc ∫ x in lo..hi, rho x * (1 / 2 * cfGen c (w x) (deriv w x) (iteratedDeriv 2 w x))
      ≤ ∫ x in lo..hi, rho x * qf (pc c s0 s1) (w x) (deriv w x) (iteratedDeriv 2 w x) := by
        refine integral_mono_on hlh i1 i2 fun x hx => ?_
        exact mul_le_mul_of_nonneg_left (cfGen_le hc (hs x hx).1 (hs x hx).2) (rho_pos x).le
    _ ≤ qfN (pc c s0 s1) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B := by
        refine int_qf_le hlh (fun x _ => (rho_pos x).le) cr c0 c1 c2 (pc_nonneg hc hs0 hs1) ?_ ?_ ?_
        · have := h.core_norm (j := 0) (by norm_num) hlo hlh hhi
          rw [iteratedDeriv_zero, iteratedDeriv_zero] at this
          exact this.trans_eq (by simp [normsOf, shapeRhoSq, normRhoSq, wl2])
        · have := h.core_norm (j := 1) (by norm_num) hlo hlh hhi
          rw [iteratedDeriv_one, iteratedDeriv_one] at this
          exact this.trans_eq (by simp [normsOf, shapeRhoSq, normRhoSq, wl2])
        · exact (h.core_norm (j := 2) (by norm_num) hlo hlh hhi).trans_eq
            (by simp [normsOf, shapeRhoSq, normRhoSq, wl2])
    _ = _ := (cubGen_eq _ _ _ _ _ _).symm

/-! ### The `α`-linear and drift coefficients on the core -/

/-- `(|α|(ALIN_sq + C_dr), 0, |α|ALIN_sq, |α|ALIN_AB, |α|ALIN_W1B, |α|ALIN_BB)`. -/
def palin (C : E02C) (al : ℝ) : PC :=
  ⟨al * C.ALIN_sq + C.C_DR_CORE * al, 0, al * C.ALIN_sq, al * C.ALIN_AB, al * C.ALIN_W1B, al * C.ALIN_BB⟩

theorem NlHyp.palin_nonneg (h : NlHyp S D (B := B) C α (w := w)) : (palin C |α|).Nonneg := by
  have h0 : (0 : ℝ) ∈ Icc 0 S.xChi0 := ⟨le_rfl, h.xChi0_pos.le⟩
  obtain ⟨q, aAB, aWB, aBB⟩ := h.t.alin 0 h0 1e-3 (by norm_num)
  have dr := h.t.cdr 0 h0 2.5e-4 (by norm_num)
  have sq := q 1 0
  simp only [abs_of_pos (by norm_num : (0 : ℝ) < 1e-3), abs_of_pos (by norm_num : (0 : ℝ) < 2.5e-4)] at sq aAB aWB aBB dr
  have nsq : 0 ≤ C.ALIN_sq := by nlinarith [abs_nonneg (acoef S D 1 0 0 1e-3 0 0 0 * 1 ^ 2 +
      (acoef S D 1 0 0 1e-3 0 0 1 + acoef S D 1 0 0 1e-3 0 1 0) * (1 * 0) + acoef S D 1 0 0 1e-3 0 1 1 * 0 ^ 2)]
  have nAB : 0 ≤ C.ALIN_AB := by nlinarith [abs_nonneg (acoef S D 1 0 0 1e-3 0 0 2 + acoef S D 1 0 0 1e-3 0 2 0)]
  have nWB : 0 ≤ C.ALIN_W1B := by nlinarith [abs_nonneg (acoef S D 1 0 0 1e-3 0 1 2 + acoef S D 1 0 0 1e-3 0 2 1)]
  have nBB : 0 ≤ C.ALIN_BB := by nlinarith [abs_nonneg (acoef S D 1 0 0 1e-3 0 2 2)]
  have nDR : 0 ≤ C.C_DR_CORE := by nlinarith [abs_nonneg (cdrAt S D 1 0 2.5e-4 0)]
  have ha := abs_nonneg α
  exact ⟨add_nonneg (mul_nonneg ha nsq) (mul_nonneg nDR ha), le_rfl, mul_nonneg ha nsq, mul_nonneg ha nAB,
    mul_nonneg ha nWB, mul_nonneg ha nBB⟩

/-- Pointwise: `Σ acoef hᵢhⱼ + c_dr h₀² ≤ qf (palin)` on the core. -/
theorem NlHyp.alin_pt (h : NlHyp S D (B := B) C α (w := w)) {x : ℝ} (hx : x ∈ Icc 0 S.xChi0) (h0 h1 h2 : ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, acoef S D 1 0 0 α x i j * ![h0, h1, h2] i * ![h0, h1, h2] j)
        + cdrAt S D 1 0 α x * h0 ^ 2 ≤ qf (palin C |α|) h0 h1 h2 := by
  have hα : |α| ≤ 1e-3 := h.box.1.trans (by norm_num)
  obtain ⟨q, aAB, aWB, aBB⟩ := h.t.alin x hx α hα
  have dr := h.t.cdr x hx α h.box.1
  have q' := q h0 h1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, qf, palin]
  set a00 := acoef S D 1 0 0 α x 0 0
  set a01 := acoef S D 1 0 0 α x 0 1
  set a02 := acoef S D 1 0 0 α x 0 2
  set a10 := acoef S D 1 0 0 α x 1 0
  set a11 := acoef S D 1 0 0 α x 1 1
  set a12 := acoef S D 1 0 0 α x 1 2
  set a20 := acoef S D 1 0 0 α x 2 0
  set a21 := acoef S D 1 0 0 α x 2 1
  set a22 := acoef S D 1 0 0 α x 2 2
  set cd := cdrAt S D 1 0 α x
  have b1 : a00 * h0 ^ 2 + (a01 + a10) * (h0 * h1) + a11 * h1 ^ 2 ≤ C.ALIN_sq * |α| * (h0 ^ 2 + h1 ^ 2) :=
    (le_abs_self _).trans q'
  have b2 : (a02 + a20) * (h0 * h2) ≤ |α| * C.ALIN_AB * (|h0| * |h2|) := by
    calc (a02 + a20) * (h0 * h2) ≤ |(a02 + a20) * (h0 * h2)| := le_abs_self _
      _ = |a02 + a20| * (|h0| * |h2|) := by rw [abs_mul, abs_mul]
      _ ≤ C.ALIN_AB * |α| * (|h0| * |h2|) := mul_le_mul_of_nonneg_right aAB (by positivity)
      _ = _ := by ring
  have b3 : (a12 + a21) * (h1 * h2) ≤ |α| * C.ALIN_W1B * (|h1| * |h2|) := by
    calc (a12 + a21) * (h1 * h2) ≤ |(a12 + a21) * (h1 * h2)| := le_abs_self _
      _ = |a12 + a21| * (|h1| * |h2|) := by rw [abs_mul, abs_mul]
      _ ≤ C.ALIN_W1B * |α| * (|h1| * |h2|) := mul_le_mul_of_nonneg_right aWB (by positivity)
      _ = _ := by ring
  have b4 : a22 * h2 ^ 2 ≤ |α| * C.ALIN_BB * h2 ^ 2 := by
    calc a22 * h2 ^ 2 ≤ |a22| * h2 ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ C.ALIN_BB * |α| * h2 ^ 2 := mul_le_mul_of_nonneg_right aBB (sq_nonneg _)
      _ = _ := by ring
  have b5 : cd * h0 ^ 2 ≤ C.C_DR_CORE * |α| * h0 ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right dr (sq_nonneg _))
  nlinarith [b1, b2, b3, b4, b5]

end CWFlow.Hairclip.E02S.NlJ
