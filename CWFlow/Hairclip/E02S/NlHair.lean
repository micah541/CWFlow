import CWFlow.Hairclip.E02S.NlDrift
import CWFlow.Hairclip.E02S.Gard2
import CWFlow.Hairclip.EI.L0Reg
import CWFlow.Hairclip.EI.SupsCut
import CWFlow.Hairclip.EI.SupsCalc
import CWFlow.Hairclip.K6.CLink

/-!
# WP20R, E0_nl unit N3 (hair instance) and the identity of the `nl` pairing

For the state `(α, w)` on `[0, x_χ₁]`, with `X = χ²` (`NumE0T.chiSq`), `a_j = u₀^{(j)}` (`u0d`):

  `⟨χN(w), w̃⟩_ρ = ∫ρ(R3 + Σ acoef wᵢwⱼ) + ∫ρ c_dr w² + ∫ρχ²w D_quad`   (**`nl_identity`**),

from `N(w) = [F_curv(a+w) − F_curv(a) − L_curv w] + D_lin + D_quad` (`Lop_split`, `drift_split`), the divergence form
at `u = a + w` and at `u = a` (`ibp_curv`), the linear flux (`int_Q0`, `Q0_eq`), the drift integration by parts
(`int_dlin`) and the Taylor split (`taylor_split`). Hypotheses: `σ_tip` box, `EIReg`, the drift table
(`NumE0T.drift`: `al ≥ AG_MIN > 0` at `a` and at `a + w` for `|w| ≤ 0.02`), `E0Box`. Tip parity:
`Step3.SlowData.psi3_even`, `h2_even` (so `u₀` is even) and `EIReg.even` (`w′(0) = w‴(0) = 0`).
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S.NlJ

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS

/-! ### The weight `χ²` -/

section chi

variable (S : Shrinker)

theorem contDiff_chiSq : ContDiff ℝ 3 (fun y => S.chi y ^ 2) := (EI.contDiff_chi S).pow 2

theorem hasDerivAt_chiSq {j : ℕ} (hj : j < 3) (x : ℝ) : HasDerivAt (chiSq S j) (chiSq S (j + 1) x) x :=
  EI.hasDerivAt_iteratedDeriv_of isOpen_univ (contDiff_chiSq S).contDiffOn (mem_univ x) hj

theorem continuous_chiSq {j : ℕ} (hj : j ≤ 3) : Continuous (chiSq S j) :=
  (contDiff_chiSq S).continuous_iteratedDeriv j (by exact_mod_cast hj)

theorem chiSq0 (x : ℝ) : chiSq S 0 x = S.chi x ^ 2 := by simp [chiSq]

theorem chiSq_end {j : ℕ} (hj : j ≤ 3) : chiSq S j S.xChi1 = 0 := by
  unfold chiSq
  exact EI.iteratedDeriv_eq_zero_of_Ioi ((continuous_chiSq S hj).continuousAt)
    fun y hy => by simp [S.chi_of_ge (le_of_lt hy)]

theorem chiSq_core_lt {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : x < S.xChi0) : chiSq S j x = 0 := by
  unfold chiSq
  have he : (fun y => S.chi y ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    simp [S.chi_of_le (le_of_lt hy)]
  rw [he.iteratedDeriv_eq]
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [iteratedDeriv_succ']
  simp

theorem chiSq_core {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) {x : ℝ} (hx : x ≤ S.xChi0) : chiSq S j x = 0 := by
  rcases lt_or_eq_of_le hx with h | h
  · exact chiSq_core_lt S hj1 h
  · subst h
    have hc := (continuous_chiSq S hj3).continuousAt (x := S.xChi0)
    have t1 : Tendsto (chiSq S j) (𝓝[<] S.xChi0) (𝓝 (chiSq S j S.xChi0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (chiSq S j) (𝓝[<] S.xChi0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using (chiSq_core_lt S hj1 hy).symm
    exact tendsto_nhds_unique t1 t2

theorem chiSq0_core {x : ℝ} (hx : x ≤ S.xChi0) : chiSq S 0 x = 1 := by
  rw [chiSq0, S.chi_of_le hx]; norm_num

end chi

/-! ### Jets of `u₀` and of `u₀ + w` -/

section jets

variable (D : SlowData) (α : ℝ) (w : ℝ → ℝ)

/-- `a_j = u₀^{(j)}`. -/
def aJ (j : ℕ) (x : ℝ) : ℝ := iteratedDeriv j (u0 D α) x
/-- `U_j = a_j + w^{(j)}`. -/
def UJ (j : ℕ) (x : ℝ) : ℝ := aJ D α j x + iteratedDeriv j w x

theorem aJ_eq (j : ℕ) (x : ℝ) : aJ D α j x = u0d D α x j := rfl

theorem hasDerivAt_aJ {j : ℕ} (hj : j < 4) (x : ℝ) : HasDerivAt (aJ D α j) (aJ D α (j + 1) x) x :=
  K6.hasDerivAt_u0j D α x j hj

theorem continuous_aJ {j : ℕ} (hj : j ≤ 4) : Continuous (aJ D α j) := K6.continuous_u0j D α j hj

theorem u0_even : ∀ x ∈ Ioo (-1 : ℝ) 1, u0 D α (-x) = u0 D α x := by
  intro x _; simp [u0, D.psi3_even, D.h2_even]

theorem aJ_odd_zero {n : ℕ} (hn : (-1 : ℝ) ^ n = -1) : aJ D α n 0 = 0 :=
  iteratedDeriv_odd_zero (u0_even D α) n hn

end jets

/-! ### Continuity of the integrands of the divergence form -/

section intg

variable {S : Shrinker} {U0 U1 U2 U3 U4 X0 X1 X2 W0 W1 W2 : ℝ → ℝ}

theorem ibp_curv_int {b : ℝ} (hb : 0 ≤ b) (h : ∀ x ∈ Icc 0 b, CurvPt S U0 U1 U2 U3 U4 X0 X1 X2 W0 W1 W2 x) :
    IntervalIntegrable (fun x => rho x * X0 x * W0 x
        * GraphOp.Fcurv (S.k x) (S.m x) (S.p x) (S.q x) (U0 x) (U1 x) (U2 x) (U3 x) (U4 x)) volume 0 b ∧
      IntervalIntegrable (fun x => rho x * (TcC0 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (X0 x) (X1 x) (X2 x)
            (U0 x) (U1 x) (U2 x) * W0 x
          + TcC1 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (X0 x) (X1 x) (X2 x) (U0 x) (U1 x) (U2 x) * W1 x
          + TcC2 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (X0 x) (X1 x) (X2 x) (U0 x) (U1 x) (U2 x) * W2 x))
        volume 0 b := by
  have hu : uIcc (0 : ℝ) b = Icc 0 b := uIcc_of_le hb
  constructor
  · have c : ContinuousOn (fun x => -(rho x * X0 x * W0 x / al (S.k x) (U0 x)
        * G1j (S.k x) (S.m x) (S.p x) (S.q x) (U0 x) (U1 x) (U2 x) (U3 x) (U4 x))) (Icc 0 b) := by
      intro x hx
      have hx' := h x hx
      exact ((d_F S hx'.al hx'.u.d0 hx'.x0 hx'.w.d0).continuousAt.mul (cont_pieces hx').2.2.1).neg.continuousWithinAt
    refine (c.congr ?_).intervalIntegrable_of_Icc hb
    intro x hx
    have hal := (h x hx).al
    simp only
    rw [fcurv_jet _ _ _ _ _ _ _ _ _ hal]; field_simp
  · have c : ContinuousOn (fun x => -(rho x * Hd (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (X0 x) (X1 x) (X2 x)
        (U0 x) (U1 x) (U2 x) (W0 x) (W1 x) (W2 x) * kap (S.k x) (S.m x) (U0 x) (U1 x) (U2 x))) (Icc 0 b) := by
      intro x hx
      have hx' := h x hx
      exact ((cont_pieces hx').2.2.2.mul (d_kap S hx'.al hx'.u).continuousAt).neg.continuousWithinAt
    refine (c.congr ?_).intervalIntegrable_of_Icc hb
    intro x hx
    have hal := (h x hx).al
    simp only
    rw [← tc_jet _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal]; ring

end intg

/-! ### The hair instance -/

section hair

variable (S : Shrinker) (D : SlowData) {B : Finset ℝ} (C : E02C) (α : ℝ) {w : ℝ → ℝ}

/-- The common hypotheses of this file. -/
structure NlHyp : Prop where
  tipLo : -2.25 ≤ S.sigmaTip
  tipHi : S.sigmaTip ≤ -2.249
  reg : EIReg D B w
  t : NumE0T S D C
  ag : 0 < C.AG_MIN
  box : E0Box α w

variable {S D C α}

theorem NlHyp.b_le (h : NlHyp S D (B := B) C α (w := w)) : S.xChi1 ≤ 34.25 := EI.xChi1_le S h.tipLo
theorem NlHyp.b_pos (h : NlHyp S D (B := B) C α (w := w)) : 0 ≤ S.xChi1 := by
  have := h.tipHi; unfold Shrinker.xChi1; linarith
theorem NlHyp.xChi0_pos (h : NlHyp S D (B := B) C α (w := w)) : 0 < S.xChi0 := by
  have := h.tipHi; unfold Shrinker.xChi0; linarith

theorem NlHyp.mem61 (h : NlHyp S D (B := B) C α (w := w)) {x : ℝ} (hx : x ∈ Icc 0 S.xChi1) : x ∈ EI.O61 :=
  ⟨by linarith [hx.1], by linarith [hx.2, h.b_le]⟩

theorem NlHyp.al_a (h : NlHyp S D (B := B) C α (w := w)) {x : ℝ} (hx : x ∈ Icc 0 S.xChi1) :
    0 < al (S.k x) (aJ D α 0 x) := by
  have h1 := (h.t.drift x hx α h.box.1).1
  have := ag_le0 (S.k x) (aJ D α 0 x)
  unfold al; rw [aJ_eq] at this ⊢; linarith [h.ag]

theorem NlHyp.al_u (h : NlHyp S D (B := B) C α (w := w)) {x : ℝ} (hx : x ∈ Icc 0 S.xChi1) :
    0 < al (S.k x) (UJ D α w 0 x) := by
  have h1 := (h.t.drift x hx α h.box.1).1
  have hw : |iteratedDeriv 0 w x| ≤ 0.02 := by
    simpa using h.box.2 x ⟨hx.1, hx.2.trans h.b_le⟩
  have := ag_le (S.k x) (aJ D α 0 x) (iteratedDeriv 0 w x) hw
  unfold al UJ; rw [aJ_eq] at this ⊢; linarith [h.ag]

theorem NlHyp.curvPt_u (h : NlHyp S D (B := B) C α (w := w)) {x : ℝ} (hx : x ∈ Icc 0 S.xChi1) :
    CurvPt S (UJ D α w 0) (UJ D α w 1) (UJ D α w 2) (UJ D α w 3) (UJ D α w 4) (chiSq S 0) (chiSq S 1) (chiSq S 2)
      (iteratedDeriv 0 w) (iteratedDeriv 1 w) (iteratedDeriv 2 w) x where
  u := ⟨(hasDerivAt_aJ D α (by norm_num) x).add (EI.hasDerivAt_wj h.reg (h.mem61 hx) (by norm_num)),
    (hasDerivAt_aJ D α (by norm_num) x).add (EI.hasDerivAt_wj h.reg (h.mem61 hx) (by norm_num)),
    (hasDerivAt_aJ D α (by norm_num) x).add (EI.hasDerivAt_wj h.reg (h.mem61 hx) (by norm_num)),
    (hasDerivAt_aJ D α (by norm_num) x).add (EI.hasDerivAt_wj h.reg (h.mem61 hx) (by norm_num))⟩
  x0 := hasDerivAt_chiSq S (by norm_num) x
  x1 := hasDerivAt_chiSq S (by norm_num) x
  w := ⟨EI.hasDerivAt_wj h.reg (h.mem61 hx) (by norm_num), EI.hasDerivAt_wj h.reg (h.mem61 hx) (by norm_num)⟩
  cU4 := (continuous_aJ D α le_rfl).continuousAt.add
    ((EI.continuousOn_wj h.reg le_rfl).continuousAt (EI.isOpen_O61.mem_nhds (h.mem61 hx)))
  cX2 := (continuous_chiSq S (by norm_num)).continuousAt
  cW2 := (EI.continuousOn_wj h.reg (by norm_num)).continuousAt (EI.isOpen_O61.mem_nhds (h.mem61 hx))
  al := (h.al_u hx).ne'

theorem NlHyp.curvPt_a (h : NlHyp S D (B := B) C α (w := w)) {x : ℝ} (hx : x ∈ Icc 0 S.xChi1) :
    CurvPt S (aJ D α 0) (aJ D α 1) (aJ D α 2) (aJ D α 3) (aJ D α 4) (chiSq S 0) (chiSq S 1) (chiSq S 2)
      (iteratedDeriv 0 w) (iteratedDeriv 1 w) (iteratedDeriv 2 w) x where
  u := ⟨hasDerivAt_aJ D α (by norm_num) x, hasDerivAt_aJ D α (by norm_num) x, hasDerivAt_aJ D α (by norm_num) x,
    hasDerivAt_aJ D α (by norm_num) x⟩
  x0 := hasDerivAt_chiSq S (by norm_num) x
  x1 := hasDerivAt_chiSq S (by norm_num) x
  w := ⟨EI.hasDerivAt_wj h.reg (h.mem61 hx) (by norm_num), EI.hasDerivAt_wj h.reg (h.mem61 hx) (by norm_num)⟩
  cU4 := (continuous_aJ D α le_rfl).continuousAt
  cX2 := (continuous_chiSq S (by norm_num)).continuousAt
  cW2 := (EI.continuousOn_wj h.reg (by norm_num)).continuousAt (EI.isOpen_O61.mem_nhds (h.mem61 hx))
  al := (h.al_a hx).ne'

theorem NlHyp.linPt (h : NlHyp S D (B := B) C α (w := w)) {x : ℝ} (hx : x ∈ Icc 0 S.xChi1) :
    LinPt (chiSq S 0) (chiSq S 1) (chiSq S 2) (iteratedDeriv 0 w) (iteratedDeriv 1 w) (iteratedDeriv 2 w)
      (iteratedDeriv 3 w) (iteratedDeriv 4 w) x where
  x0 := hasDerivAt_chiSq S (by norm_num) x
  x1 := hasDerivAt_chiSq S (by norm_num) x
  cX2 := (continuous_chiSq S (by norm_num)).continuousAt
  w0 := EI.hasDerivAt_wj h.reg (h.mem61 hx) (by norm_num)
  w1 := EI.hasDerivAt_wj h.reg (h.mem61 hx) (by norm_num)
  w2 := EI.hasDerivAt_wj h.reg (h.mem61 hx) (by norm_num)
  w3 := EI.hasDerivAt_wj h.reg (h.mem61 hx) (by norm_num)
  cW4 := (EI.continuousOn_wj h.reg le_rfl).continuousAt (EI.isOpen_O61.mem_nhds (h.mem61 hx))

theorem NlHyp.driftPt (h : NlHyp S D (B := B) C α (w := w)) {x : ℝ} (hx : x ∈ Icc 0 S.xChi1) :
    DriftPt S (aJ D α 0) (aJ D α 1) (chiSq S 0) (chiSq S 1) (iteratedDeriv 0 w) (iteratedDeriv 1 w) x where
  a0 := hasDerivAt_aJ D α (by norm_num) x
  cA1 := (continuous_aJ D α (by norm_num)).continuousAt
  x0 := hasDerivAt_chiSq S (by norm_num) x
  cX1 := (continuous_chiSq S (by norm_num)).continuousAt
  w0 := EI.hasDerivAt_wj h.reg (h.mem61 hx) (by norm_num)
  cW1 := (EI.continuousOn_wj h.reg (by norm_num)).continuousAt (EI.isOpen_O61.mem_nhds (h.mem61 hx))
  al := by have := (h.al_a hx).ne'; unfold al at this; exact this

/-- Tip facts. -/
theorem NlHyp.tip (h : NlHyp S D (B := B) C α (w := w)) :
    aJ D α 1 0 = 0 ∧ aJ D α 3 0 = 0 ∧ iteratedDeriv 1 w 0 = 0 ∧ iteratedDeriv 3 w 0 = 0 ∧ chiSq S 1 0 = 0 := by
  refine ⟨aJ_odd_zero D α (by norm_num), aJ_odd_zero D α (by norm_num), ?_, h.reg.even.2,
    chiSq_core_lt S le_rfl h.xChi0_pos⟩
  rw [iteratedDeriv_one]; exact h.reg.even.1

end hair

end CWFlow.Hairclip.E02S.NlJ
