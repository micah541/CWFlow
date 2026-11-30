import CWFlow.Hairclip.E02S.NlStrip
import CWFlow.Hairclip.E02S.E0Comm

/-!
# WP20R, E0_nl unit N8/N9 (part 1): integrability, the drift remainder `𝓗₂`, and `‖χw′‖_ρ ≤ W₁X`

* `nlF1`, `nlF2`, `nlF3`: the three integrands of `nl_identity`; `f1_int`, `f2_int`, `f3_int`: interval integrable.
* `chiw1_le`: `‖χw′‖_ρ ≤ W₁ + X_W S₀ₛ` (`W1X`; `χw′ = w̃′ − χ′w`, `χ′ = 0` on the core, `|χ′| ≤ 35/48`,
  `|w| ≤ S0s`, `∫_strip ρ ≤ IR`, `(35/48)²IR ≤ X_W²`).
* `dq_bound`: `∫ρχ²w D_quad ≤ S_all(CD1·A·W1X + CD0·A²)` (the second line of `R0nlAdd`).
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S.NlJ

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : E02C} {α : ℝ} {w : ℝ → ℝ}

/-- The curvature remainder integrand. -/
def nlF1 (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  rho x * (R3 S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x (w x) (deriv w x) (iteratedDeriv 2 w x)
    + ∑ i : Fin 3, ∑ j : Fin 3, acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x i j
        * ![w x, deriv w x, iteratedDeriv 2 w x] i * ![w x, deriv w x, iteratedDeriv 2 w x] j)
/-- The drift `α`-form integrand. -/
def nlF2 (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  rho x * cdrAt S D (chiSq S 0 x) (chiSq S 1 x) α x * w x ^ 2
/-- The drift remainder integrand. -/
def nlF3 (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  rho x * chiSq S 0 x * w x * DquadJ (S.k x) (S.q x) (u0d D α x 0) (u0d D α x 1) (w x) (deriv w x)

theorem NlHyp.f1_int (h : NlHyp S D (B := B) C α (w := w)) : IntervalIntegrable (nlF1 S D α w) volume 0 S.xChi1 := by
  have hb := h.b_pos
  obtain ⟨-, iTu⟩ := ibp_curv_int hb (fun x hx => h.curvPt_u hx)
  obtain ⟨-, iTa⟩ := ibp_curv_int hb (fun x hx => h.curvPt_a hx)
  have iQ := intOf hb fun x hx => (h.cont_rest hx).2.1
  refine ((iTu.sub iTa).sub iQ).congr ?_
  intro x hx
  rw [uIoc_of_le hb] at hx
  have hx' : x ∈ Icc 0 S.xChi1 := Ioc_subset_Icc_self hx
  have hal : al (S.k x) (u0d D α x 0) ≠ 0 := (h.al_a hx').ne'
  have ts := taylor_split S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x (w x) (deriv w x) (iteratedDeriv 2 w x) hal
  rw [Q0_eq] at ts
  simp only [TcXat] at ts
  simp only [nlF1, Pi.sub_apply, UJ, aJ_eq, iteratedDeriv_zero, iteratedDeriv_one]
  linear_combination (rho x) * ts

theorem NlHyp.f2_int (h : NlHyp S D (B := B) C α (w := w)) : IntervalIntegrable (nlF2 S D α w) volume 0 S.xChi1 := by
  refine (intOf h.b_pos fun x hx => (h.cont_rest hx).2.2.2.1).congr ?_
  intro x _
  simp [nlF2, cdrAt, aJ_eq]

theorem NlHyp.f3_int (h : NlHyp S D (B := B) C α (w := w)) : IntervalIntegrable (nlF3 S D α w) volume 0 S.xChi1 := by
  refine (intOf h.b_pos fun x hx => (h.cont_rest hx).2.2.2.2).congr ?_
  intro x _
  simp [nlF3, aJ_eq]

theorem NlHyp.nl_identity' (h : NlHyp S D (B := B) C α (w := w)) :
    ipRho S (pNl S D α w) (wTilde S w)
      = (∫ x in (0 : ℝ)..S.xChi1, nlF1 S D α w x) + (∫ x in (0 : ℝ)..S.xChi1, nlF2 S D α w x)
        + ∫ x in (0 : ℝ)..S.xChi1, nlF3 S D α w x := nl_identity h

/-! ### `‖χw′‖_ρ ≤ W₁X` -/

theorem deriv_chi_core {x : ℝ} (hx : x ≤ S.xChi0) : deriv S.chi x = 0 := by
  rcases lt_or_eq_of_le hx with hl | he
  · have he : S.chi =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hl) fun z hz => S.chi_of_le (le_of_lt hz)
    rw [he.deriv_eq]; simp
  · subst he
    have := chi_jet_zero_left (S := S) (k := 1) le_rfl (by norm_num)
    rwa [iteratedDeriv_one] at this

theorem NlHyp.chiw1_le (h : NlHyp S D (B := B) C α (w := w)) {P : EISup} (hP : SupHyp w P)
    (hT : NumE0T S D C) {CE : EIC} (hA : E02Arith CE C) :
    wl2 rho 0 S.xChi1 (fun x => S.chi x * deriv w x) ≤ W1X C (normsOf S w) P := by
  have hb := h.b_pos
  have hW : ∀ x ∈ Icc (0 : ℝ) S.xChi1, 0 ≤ rho x := fun x _ => (rho_pos x).le
  have cχ : Continuous S.chi := (EI.contDiff_chi S).continuous
  have cχ1 : Continuous (deriv S.chi) := (EI.contDiff_chi S).continuous_deriv (by norm_num)
  have cw : ContinuousOn w (Icc 0 S.xChi1) := by simpa using h.contOn_w (j := 0) (by norm_num) le_rfl le_rfl
  have cw1 : ContinuousOn (deriv w) (Icc 0 S.xChi1) := by simpa using h.contOn_w (j := 1) (by norm_num) le_rfl le_rfl
  have cr : ContinuousOn rho (Icc 0 S.xChi1) := EI.continuous_rho.continuousOn
  -- w̃′ = χ′w + χw′
  have dwt : ∀ x ∈ Icc 0 S.xChi1, deriv (wTilde S w) x = deriv S.chi x * w x + S.chi x * deriv w x := by
    intro x hx
    have hw := EI.hasDerivAt_w h.reg (h.mem61 hx)
    have hc := ((EI.contDiff_chi S).differentiable (by norm_num) x).hasDerivAt
    exact ((hc.mul hw).deriv)
  set f := fun x => deriv (wTilde S w) x
  set g := fun x => -(deriv S.chi x * w x)
  have cf : ContinuousOn f (Icc 0 S.xChi1) := by
    have := (EI.continuousOn_iteratedDeriv_of (n := 3) EI.isOpen_O61 h.contDiffOn_wTilde (j := 1) (by norm_num)).mono
      fun x hx => h.mem61 hx
    simpa [iteratedDeriv_one] using this
  have cg : ContinuousOn g (Icc 0 S.xChi1) := (cχ1.continuousOn.mul cw).neg
  have e1 : wl2 rho 0 S.xChi1 (fun x => S.chi x * deriv w x) = wl2 rho 0 S.xChi1 (fun x => f x + g x) := by
    unfold wl2; congr 1; refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hb] at hx; simp only [f, g, dwt x hx]; ring
  have m := wl2_add_le hb hW (ii_W_sq_of_continuousOn hb cr cf) (ii_W_sq_of_continuousOn hb cr cg)
    (ContinuousOn.intervalIntegrable_of_Icc hb ((cr.mul cf).mul cg))
  have nf : wl2 rho 0 S.xChi1 f = (normsOf S w).W1 := by simp [normsOf, shapeRhoSq, normRhoSq, wl2, f]
  have hS0 : 0 ≤ P.S0s := (abs_nonneg _).trans (hP.S0s xIR1 ⟨le_rfl, by norm_num [xIR1]⟩)
  obtain ⟨-, -, -, -, -, -, -, -, hXW, hXW0, -⟩ := hA
  have ng : wl2 rho 0 S.xChi1 g ≤ C.XW_COEF * P.S0s := by
    refine wl2_le_of_sq_le (mul_nonneg hXW0 hS0) ?_
    have hstrip := hT.strip.1
    have hc0 := h.xChi0_le_b
    have i0 : IntervalIntegrable (fun x => rho x * g x ^ 2) volume 0 S.xChi1 := ii_W_sq_of_continuousOn hb cr cg
    rw [← integral_add_adjacent_intervals (ii_mono le_rfl h.xChi0_pos.le hc0 i0)
      (ii_mono h.xChi0_pos.le hc0 le_rfl i0)]
    have z : ∫ x in (0 : ℝ)..S.xChi0, rho x * g x ^ 2 = 0 := by
      refine (integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_).trans (by simp)
      rw [uIcc_of_le h.xChi0_pos.le] at hx
      simp [g, deriv_chi_core hx.2]
    rw [z, zero_add]
    have bnd : ∫ x in S.xChi0..S.xChi1, rho x * g x ^ 2 ≤ ∫ x in S.xChi0..S.xChi1, (35 / 48) ^ 2 * P.S0s ^ 2 * rho x := by
      refine integral_mono_on hc0 (ii_mono h.xChi0_pos.le hc0 le_rfl i0)
        ((EI.continuous_rho.intervalIntegrable S.xChi0 S.xChi1).const_mul ((35 / 48) ^ 2 * P.S0s ^ 2))
        fun x hx => ?_
      have hd := hT.strip.2.2.2 x
      have hx1 : xIR1 ≤ x := by
        have h1 := hx.1; have h2 := h.tipHi; unfold Shrinker.xChi0 at h1; norm_num [xIR1]; linarith
      have hwx : |w x| ≤ P.S0s := hP.S0s x ⟨hx1, hx.2.trans h.b_le⟩
      have : g x ^ 2 ≤ (35 / 48) ^ 2 * P.S0s ^ 2 := by
        simp only [g, neg_sq, mul_pow]
        exact mul_le_mul (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2)
          (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hwx 2) (sq_nonneg _) (by positivity)
      nlinarith [rho_pos x]
    refine bnd.trans ?_
    rw [intervalIntegral.integral_const_mul]
    calc (35 / 48) ^ 2 * P.S0s ^ 2 * ∫ x in S.xChi0..S.xChi1, rho x ≤ (35 / 48) ^ 2 * P.S0s ^ 2 * C.IR :=
          mul_le_mul_of_nonneg_left hstrip (by positivity)
      _ = P.S0s ^ 2 * ((35 / 48) ^ 2 * C.IR) := by ring
      _ ≤ P.S0s ^ 2 * C.XW_COEF ^ 2 := mul_le_mul_of_nonneg_left hXW (sq_nonneg _)
      _ = _ := by ring
  rw [e1]; unfold W1X; linarith [m, nf, ng]

/-! ### The drift remainder -/

theorem NlHyp.dq_bound (h : NlHyp S D (B := B) C α (w := w)) {P : EISup} (hP : SupHyp w P)
    {CE : EIC} (hA : E02Arith CE C) :
    ∫ x in (0 : ℝ)..S.xChi1, nlF3 S D α w x
      ≤ P.Sall34 * (C.CD1 * (normsOf S w).A * W1X C (normsOf S w) P + C.CD0 * (normsOf S w).A ^ 2) := by
  have hb := h.b_pos
  have cr : ContinuousOn rho (Icc 0 S.xChi1) := EI.continuous_rho.continuousOn
  have cχ : Continuous S.chi := (EI.contDiff_chi S).continuous
  have cw : ContinuousOn w (Icc 0 S.xChi1) := by simpa using h.contOn_w (j := 0) (by norm_num) le_rfl le_rfl
  have cw1 : ContinuousOn (deriv w) (Icc 0 S.xChi1) := by simpa using h.contOn_w (j := 1) (by norm_num) le_rfl le_rfl
  have hSa : 0 ≤ P.Sall34 := (abs_nonneg _).trans (hP.Sall34 0 ⟨le_rfl, by norm_num⟩)
  have x0 : (0 : ℝ) ∈ Icc 0 S.xChi1 := ⟨le_rfl, hb⟩
  obtain ⟨ag0, d1, d0, -⟩ := h.t.drift 0 x0 α h.box.1
  have hg0 : 0 < 1 - |S.k 0| * (|u0d D α 0 0| + 0.02) := h.ag.trans_le ag0
  have hCD1 : 0 ≤ C.CD1 := le_trans (div_nonneg (by positivity) (mul_nonneg (by norm_num) (pow_nonneg hg0.le 2))) d1
  have hCD0 : 0 ≤ C.CD0 := le_trans (div_nonneg (by positivity) (mul_nonneg (by norm_num) (pow_nonneg hg0.le 3))) d0
  -- pointwise
  have pt : ∀ x ∈ Icc (0 : ℝ) S.xChi1, nlF3 S D α w x
      ≤ P.Sall34 * (C.CD1 * (rho x * |S.chi x * w x * (S.chi x * deriv w x)|) + C.CD0 * (rho x * (S.chi x * w x) ^ 2)) := by
    intro x hx
    obtain ⟨ag, e1, e0, -⟩ := h.t.drift x hx α h.box.1
    have hw : |w x| ≤ 0.02 := h.box.2 x ⟨hx.1, hx.2.trans h.b_le⟩
    have hag : 0 < 1 - |S.k x| * (|u0d D α x 0| + 0.02) := h.ag.trans_le ag
    have dq := dquad_bound (S.k x) (S.q x) (u0d D α x 0) (u0d D α x 1) (w x) (deriv w x) hw hag
    have hsa : |w x| ≤ P.Sall34 := hP.Sall34 x ⟨hx.1, hx.2.trans h.b_le⟩
    set Q := DquadJ (S.k x) (S.q x) (u0d D α x 0) (u0d D α x 1) (w x) (deriv w x)
    have dq' : |Q| ≤ C.CD1 * (|w x| * |deriv w x|) + C.CD0 * w x ^ 2 := by
      refine dq.trans (add_le_add (mul_le_mul_of_nonneg_right e1 (by positivity))
        (mul_le_mul_of_nonneg_right e0 (sq_nonneg _)))
    have r := (rho_pos x).le
    have c2 : 0 ≤ S.chi x ^ 2 := sq_nonneg _
    simp only [nlF3, chiSq0]
    calc rho x * S.chi x ^ 2 * w x * Q ≤ rho x * S.chi x ^ 2 * (|w x| * |Q|) := by
          have := le_abs_self (w x * Q); rw [abs_mul] at this
          calc rho x * S.chi x ^ 2 * w x * Q = rho x * S.chi x ^ 2 * (w x * Q) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left this (mul_nonneg r c2)
      _ ≤ rho x * S.chi x ^ 2 * (P.Sall34 * (C.CD1 * (|w x| * |deriv w x|) + C.CD0 * w x ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg r c2)
          exact mul_le_mul hsa dq' (abs_nonneg _) hSa
      _ = _ := by
          rw [abs_mul, abs_mul, abs_mul, ← sq_abs (S.chi x)]
          have : |S.chi x| ^ 2 = S.chi x ^ 2 := sq_abs _
          ring_nf; rw [sq_abs]; ring
  have iR : IntervalIntegrable (fun x => P.Sall34 * (C.CD1 * (rho x * |S.chi x * w x * (S.chi x * deriv w x)|)
      + C.CD0 * (rho x * (S.chi x * w x) ^ 2))) volume 0 S.xChi1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc hb ?_
    have : ContinuousOn S.chi (Icc 0 S.xChi1) := cχ.continuousOn
    fun_prop
  refine (integral_mono_on hb h.f3_int iR pt).trans ?_
  have i1 : IntervalIntegrable (fun x => rho x * |S.chi x * w x * (S.chi x * deriv w x)|) volume 0 S.xChi1 :=
    ContinuousOn.intervalIntegrable_of_Icc hb (cr.mul (((cχ.continuousOn.mul cw).mul (cχ.continuousOn.mul cw1)).abs))
  have i2 : IntervalIntegrable (fun x => rho x * (S.chi x * w x) ^ 2) volume 0 S.xChi1 :=
    ContinuousOn.intervalIntegrable_of_Icc hb (cr.mul ((cχ.continuousOn.mul cw).pow 2))
  rw [intervalIntegral.integral_const_mul, integral_add (i1.const_mul _) (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hW : ∀ x ∈ Icc (0 : ℝ) S.xChi1, 0 ≤ rho x := fun x _ => (rho_pos x).le
  have nA : wl2 rho 0 S.xChi1 (fun x => S.chi x * w x) = (normsOf S w).A := by
    simp [normsOf, shapeRhoSq, normRhoSq, wl2, wTilde]
  have cs := integral_W_abs_mul_le_of_ii (f := fun x => S.chi x * w x) (g := fun x => S.chi x * deriv w x) hb hW (ii_W_sq_of_continuousOn hb cr (cχ.continuousOn.mul cw))
    (ii_W_sq_of_continuousOn hb cr (cχ.continuousOn.mul cw1)) i1
  have n1 := h.chiw1_le hP h.t hA
  have hAA : (∫ x in (0 : ℝ)..S.xChi1, rho x * (S.chi x * w x) ^ 2) = (normsOf S w).A ^ 2 := by
    rw [← nA, wl2_sq hb hW]
  have hA0 : 0 ≤ (normsOf S w).A := Real.sqrt_nonneg _
  have : ∫ x in (0 : ℝ)..S.xChi1, rho x * |S.chi x * w x * (S.chi x * deriv w x)|
      ≤ (normsOf S w).A * W1X C (normsOf S w) P := by
    refine cs.trans ?_; rw [nA]; exact mul_le_mul_of_nonneg_left n1 hA0
  rw [hAA]
  have := mul_le_mul_of_nonneg_left this hCD1
  have hfin := mul_le_mul_of_nonneg_left (add_le_add_right this (C.CD0 * (normsOf S w).A ^ 2)) hSa
  linarith

/-- info: 'CWFlow.Hairclip.E02S.NlJ.NlHyp.dq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NlHyp.dq_bound

end CWFlow.Hairclip.E02S.NlJ
