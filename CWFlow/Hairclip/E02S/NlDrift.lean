import CWFlow.Hairclip.E02S.NlLin

/-!
# WP20R, E0_nl unit N5b: the drift part (`tc_weighted.py` (3), `e0_strip_drift.py`)

`F_quar(u) = ¼(p + u − u′q/al)`; with `G(u) = ku/(1 − ku)`, `D(u) = −(q/4)u′G(u)`:
`F_quar(a + w) − F_quar(a) − ¼(w − qw′) = D(a + w) − D(a) = D_lin(w) + D_quad(w)`,
`D_lin = −(q/4)[G(a₀)w′ + a₁G_u(a₀)w]`,
`D_quad = −(q/4)[w′·kw/((1 − k(a₀+w))(1 − ka₀)) + a₁k²w²/((1 − ka₀)²(1 − k(a₀+w)))]`.

* `drift_split`, `dquad_eq` (jets);
* `dquad_bound`: `|D_quad| ≤ c₁|w||w′| + c₀w²` with `c₁ = |q||k|/(4ag²)`, `c₀ = |q||a₁|k²/(4ag³)`,
  `ag = 1 − |k|(|a₀| + 0.02)` (the `NumE0T.drift` sups `CD1`, `CD0`), for `|w| ≤ 0.02`, `ag > 0`;
* `int_dlin`: `∫₀ᵇ ρX w D_lin(w) = ∫₀ᵇ ρ c_dr w²` (one integration by parts, flux `−⅛ρqXG(a₀)w²`; `q(0) = 0`,
  `X(b) = 0`), `c_dr = NumE0T.cdrAt`'s `cdrF`.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S.NlJ

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS

/-- `D_lin`. -/
def DlinJ (k q a0 a1 w0 w1 : ℝ) : ℝ := -(q / 4) * (k * a0 / (1 - k * a0) * w1 + a1 * (k / (1 - k * a0) ^ 2) * w0)

/-- `D_quad` (closed form). -/
def DquadJ (k q a0 a1 w0 w1 : ℝ) : ℝ :=
  -(q / 4) * (w1 * (k * w0 / ((1 - k * (a0 + w0)) * (1 - k * a0)))
    + a1 * (k ^ 2 * w0 ^ 2 / ((1 - k * a0) ^ 2 * (1 - k * (a0 + w0)))))

theorem drift_split (k p q a0 a1 w0 w1 : ℝ) (h1 : 1 - k * a0 ≠ 0) (h2 : 1 - k * (a0 + w0) ≠ 0) :
    GraphOp.Fquar k p q (a0 + w0) (a1 + w1) - GraphOp.Fquar k p q a0 a1 - (w0 - q * w1) / 4
      = DlinJ k q a0 a1 w0 w1 + DquadJ k q a0 a1 w0 w1 := by
  simp only [GraphOp.Fquar, GraphOp.alG, DlinJ, DquadJ]
  have eG : k * a0 / (1 - k * a0) = 1 / (1 - k * a0) - 1 := by field_simp; ring
  have eB : 1 - k * (a0 + w0) = (1 - k * a0) - k * w0 := by ring
  rw [eG, eB]
  rw [eB] at h2
  generalize 1 - k * a0 = A at h1 h2 ⊢
  have h2' : A - w0 * k ≠ 0 := by rwa [mul_comm w0 k]
  field_simp
  ring

/-- `1 − k(a₀ + w) ≥ ag` for `|w| ≤ 0.02`. -/
theorem ag_le (k a0 w0 : ℝ) (hw : |w0| ≤ 0.02) : 1 - |k| * (|a0| + 0.02) ≤ 1 - k * (a0 + w0) := by
  have h1 : k * (a0 + w0) ≤ |k| * (|a0| + 0.02) := by
    calc k * (a0 + w0) ≤ |k * (a0 + w0)| := le_abs_self _
      _ = |k| * |a0 + w0| := abs_mul _ _
      _ ≤ |k| * (|a0| + 0.02) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg k)
        exact (abs_add_le _ _).trans (by linarith)
  linarith

theorem ag_le0 (k a0 : ℝ) : 1 - |k| * (|a0| + 0.02) ≤ 1 - k * a0 := by
  have := ag_le k a0 0 (by norm_num); simpa using this

/-- **The quadratic drift remainder, pointwise.** -/
theorem dquad_bound (k q a0 a1 w0 w1 : ℝ) (hw : |w0| ≤ 0.02) (hag : 0 < 1 - |k| * (|a0| + 0.02)) :
    |DquadJ k q a0 a1 w0 w1|
      ≤ |q| * |k| / (4 * (1 - |k| * (|a0| + 0.02)) ^ 2) * (|w0| * |w1|)
        + |q| * |a1| * k ^ 2 / (4 * (1 - |k| * (|a0| + 0.02)) ^ 3) * w0 ^ 2 := by
  set g := 1 - |k| * (|a0| + 0.02) with hg
  have e1 : g ≤ 1 - k * a0 := ag_le0 k a0
  have e2 : g ≤ 1 - k * (a0 + w0) := ag_le k a0 w0 hw
  have p1 : 0 < 1 - k * a0 := hag.trans_le e1
  have p2 : 0 < 1 - k * (a0 + w0) := hag.trans_le e2
  have hA : |k * w0 / ((1 - k * (a0 + w0)) * (1 - k * a0))| ≤ |k| * |w0| / g ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos p1, abs_of_pos p2]
    apply div_le_div₀ (by positivity) le_rfl (by positivity)
    nlinarith [mul_le_mul e2 e1 hag.le p2.le]
  have hB : |k ^ 2 * w0 ^ 2 / ((1 - k * a0) ^ 2 * (1 - k * (a0 + w0)))| ≤ k ^ 2 * w0 ^ 2 / g ^ 3 := by
    rw [abs_div, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
    apply div_le_div₀ (by positivity) le_rfl (by positivity)
    have := mul_le_mul (pow_le_pow_left₀ hag.le e1 2) e2 (hag.le) (by positivity)
    nlinarith [this]
  unfold DquadJ
  rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc |q| / 4 * |w1 * (k * w0 / ((1 - k * (a0 + w0)) * (1 - k * a0)))
          + a1 * (k ^ 2 * w0 ^ 2 / ((1 - k * a0) ^ 2 * (1 - k * (a0 + w0))))|
      ≤ |q| / 4 * (|w1| * (|k| * |w0| / g ^ 2) + |a1| * (k ^ 2 * w0 ^ 2 / g ^ 3)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hB (abs_nonneg _))
    _ = _ := by field_simp; try ring

/-! ### The integration by parts of `D_lin` -/

/-- Hypotheses at a point: jets `A₀, A₁` of `u₀`, `W₀, W₁` of `w`, `X₀, X₁` of the weight, `al(A₀) ≠ 0`. -/
structure DriftPt (S : Shrinker) (A0 A1 X0 X1 W0 W1 : ℝ → ℝ) (x : ℝ) : Prop where
  a0 : HasDerivAt A0 (A1 x) x
  cA1 : ContinuousAt A1 x
  x0 : HasDerivAt X0 (X1 x) x
  cX1 : ContinuousAt X1 x
  w0 : HasDerivAt W0 (W1 x) x
  cW1 : ContinuousAt W1 x
  al : 1 - S.k x * A0 x ≠ 0

theorem d_dflux (S : Shrinker) {A0 A1 X0 X1 W0 W1 : ℝ → ℝ} {x : ℝ} (h : DriftPt S A0 A1 X0 X1 W0 W1 x) :
    HasDerivAt (fun y => -(1 / 8) * rho y * S.q y * X0 y * (S.k y * A0 y / (1 - S.k y * A0 y)) * W0 y ^ 2)
      (rho x * (X0 x * W0 x * DlinJ (S.k x) (S.q x) (A0 x) (A1 x) (W0 x) (W1 x)
        - cdrF (dphi x) (S.k x) (S.m x) (S.p x) (S.q x) (X0 x) (X1 x) (A0 x) (A1 x) * W0 x ^ 2)) x := by
  have hk := GraphOp.Fr.hasDerivAt_k S x
  have hq := GraphOp.Fr.hasDerivAt_q S x
  have hal := h.al
  have hG := (hk.mul h.a0).div ((hasDerivAt_const x (1 : ℝ)).sub (hk.mul h.a0)) hal
  have hR := ((((((EI.hasDerivAt_rho x).const_mul (-(1 / 8 : ℝ))).mul hq).mul h.x0).mul hG).mul (h.w0.pow 2))
  refine hR.congr_deriv ?_
  simp only [DlinJ, cdrF, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Nat.cast_ofNat]
  rw [show (1 + -1 * A0 x * S.k x) = 1 - S.k x * A0 x by ring]
  field_simp
  ring

/-- **N5b.** `∫₀ᵇ ρX₀W₀D_lin = ∫₀ᵇ ρ c_dr W₀²`. -/
theorem int_dlin (S : Shrinker) {b : ℝ} (hb : 0 ≤ b) {A0 A1 X0 X1 W0 W1 : ℝ → ℝ}
    (h : ∀ x ∈ Icc 0 b, DriftPt S A0 A1 X0 X1 W0 W1 x) (tq : S.q 0 = 0) (eX : X0 b = 0) :
    ∫ x in (0 : ℝ)..b, rho x * X0 x * W0 x * DlinJ (S.k x) (S.q x) (A0 x) (A1 x) (W0 x) (W1 x)
      = ∫ x in (0 : ℝ)..b,
          rho x * cdrF (dphi x) (S.k x) (S.m x) (S.p x) (S.q x) (X0 x) (X1 x) (A0 x) (A1 x) * W0 x ^ 2 := by
  have hu : uIcc (0 : ℝ) b = Icc 0 b := uIcc_of_le hb
  have cpt : ∀ x ∈ Icc 0 b,
      ContinuousAt (fun y => rho y * X0 y * W0 y * DlinJ (S.k y) (S.q y) (A0 y) (A1 y) (W0 y) (W1 y)) x ∧
      ContinuousAt (fun y => rho y * cdrF (dphi y) (S.k y) (S.m y) (S.p y) (S.q y) (X0 y) (X1 y) (A0 y) (A1 y)
        * W0 y ^ 2) x := by
    intro x hx
    have hx' := h x hx
    have ck : ContinuousAt S.k x := (GraphOp.Fr.hasDerivAt_k S x).continuousAt
    have cm : ContinuousAt S.m x := (GraphOp.Fr.hasDerivAt_m S x).continuousAt
    have cp : ContinuousAt S.p x := (GraphOp.Fr.hasDerivAt_p S x).continuousAt
    have cq : ContinuousAt S.q x := (GraphOp.Fr.hasDerivAt_q S x).continuousAt
    have cr : ContinuousAt rho x := (EI.hasDerivAt_rho x).continuousAt
    have cd1 : ContinuousAt dphi x := ((EI.rho_wJet2 (x - 1) (x + 1)).p1.d x ⟨by linarith, by linarith⟩).continuousAt
    have c0 := hx'.a0.continuousAt
    have c1 := hx'.cA1
    have x0 := hx'.x0.continuousAt
    have x1 := hx'.cX1
    have w0 := hx'.w0.continuousAt
    have w1 := hx'.cW1
    have hal := hx'.al
    have hal' : 1 + -1 * A0 x * S.k x ≠ 0 := by intro hh; apply hal; linarith
    constructor
    · simp only [DlinJ]; fun_prop (disch := first | assumption | (apply pow_ne_zero; assumption))
    · simp only [cdrF]; fun_prop (disch := first | assumption | (apply pow_ne_zero; assumption))
  have iOf : ∀ f : ℝ → ℝ, (∀ x ∈ Icc 0 b, ContinuousAt f x) → IntervalIntegrable f volume 0 b := by
    intro f hf
    exact (ContinuousOn.intervalIntegrable (by rw [hu]; exact fun x hx => (hf x hx).continuousWithinAt))
  have i1 := iOf _ fun x hx => (cpt x hx).1
  have i2 := iOf _ fun x hx => (cpt x hx).2
  have hF : ∫ x in (0 : ℝ)..b, rho x * (X0 x * W0 x * DlinJ (S.k x) (S.q x) (A0 x) (A1 x) (W0 x) (W1 x)
      - cdrF (dphi x) (S.k x) (S.m x) (S.p x) (S.q x) (X0 x) (X1 x) (A0 x) (A1 x) * W0 x ^ 2) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun x hx => d_dflux S (h x (hu ▸ hx)))]
    · simp only [tq, eX]; ring
    · refine (i1.sub i2).congr ?_
      intro y _; simp only [Pi.sub_apply]; ring
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  refine Eq.trans (intervalIntegral.integral_congr (fun y _ => ?_)) hF
  ring

/-- info: 'CWFlow.Hairclip.E02S.NlJ.int_dlin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms int_dlin

/-- info: 'CWFlow.Hairclip.E02S.NlJ.dquad_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dquad_bound

end CWFlow.Hairclip.E02S.NlJ
