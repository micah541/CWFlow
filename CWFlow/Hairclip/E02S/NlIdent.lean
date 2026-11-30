import CWFlow.Hairclip.E02S.NlHair

/-!
# WP20R, E0_nl: the identity of the `nl` pairing (units N3–N6 assembled)

**`nl_identity`**: under `NlHyp` (σ_tip box, `EIReg`, `NumE0T` drift table with `AG_MIN > 0`, `E0Box`),

  `⟨χN(w), w̃⟩_ρ = ∫₀^{x_χ₁} ρ(R3 + Σᵢⱼ acoefᵢⱼ wᵢwⱼ) + ∫₀^{x_χ₁} ρ c_dr w² + ∫₀^{x_χ₁} ρχ²w D_quad`

with `R3`, `acoef`, `cdrAt` exactly as in `NumE0T.lean` at the weight jets `(χ², (χ²)′, (χ²)″)`.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S.NlJ

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : E02C} {α : ℝ} {w : ℝ → ℝ}

/-- `N(w) = [F_curv(a+w) − F_curv(a) − L_curv w] + D_lin + D_quad` pointwise. -/
theorem NAt_split (x : ℝ) (h1 : 1 - S.k x * aJ D α 0 x ≠ 0) (h2 : 1 - S.k x * (aJ D α 0 x + w x) ≠ 0) :
    GraphOp.NAt S D α w x
      = (GraphOp.Fcurv (S.k x) (S.m x) (S.p x) (S.q x) (UJ D α w 0 x) (UJ D α w 1 x) (UJ D α w 2 x) (UJ D α w 3 x)
            (UJ D α w 4 x)
          - GraphOp.Fcurv (S.k x) (S.m x) (S.p x) (S.q x) (aJ D α 0 x) (aJ D α 1 x) (aJ D α 2 x) (aJ D α 3 x)
            (aJ D α 4 x)
          - LcurvJ (S.k x) (S.m x) (S.p x) (iteratedDeriv 0 w x) (iteratedDeriv 1 w x) (iteratedDeriv 2 w x)
            (iteratedDeriv 4 w x))
        + DlinJ (S.k x) (S.q x) (aJ D α 0 x) (aJ D α 1 x) (iteratedDeriv 0 w x) (iteratedDeriv 1 w x)
        + DquadJ (S.k x) (S.q x) (aJ D α 0 x) (aJ D α 1 x) (iteratedDeriv 0 w x) (iteratedDeriv 1 w x) := by
  have hd := drift_split (S.k x) (S.p x) (S.q x) (aJ D α 0 x) (aJ D α 1 x) (w x) (deriv w x) h1 h2
  simp only [aJ, iteratedDeriv_zero, iteratedDeriv_one] at hd h1 h2 ⊢
  simp only [GraphOp.NAt, GraphOp.Nop, GraphOp.Fgr, Lop_split, UJ, aJ, iteratedDeriv_zero, iteratedDeriv_one]
  linear_combination hd

/-- Continuity of the remaining integrands. -/
theorem NlHyp.cont_rest (h : NlHyp S D (B := B) C α (w := w)) {x : ℝ} (hx : x ∈ Icc 0 S.xChi1) :
    ContinuousAt (fun y => rho y * chiSq S 0 y * iteratedDeriv 0 w y * LcurvJ (S.k y) (S.m y) (S.p y)
      (iteratedDeriv 0 w y) (iteratedDeriv 1 w y) (iteratedDeriv 2 w y) (iteratedDeriv 4 w y)) x ∧
    ContinuousAt (fun y => rho y * Q0J (dphi y) (dphi2 y) (S.k y) (S.m y) (S.p y) (chiSq S 0 y) (chiSq S 1 y)
      (chiSq S 2 y) (iteratedDeriv 0 w y) (iteratedDeriv 1 w y) (iteratedDeriv 2 w y)) x ∧
    ContinuousAt (fun y => rho y * chiSq S 0 y * iteratedDeriv 0 w y * DlinJ (S.k y) (S.q y) (aJ D α 0 y)
      (aJ D α 1 y) (iteratedDeriv 0 w y) (iteratedDeriv 1 w y)) x ∧
    ContinuousAt (fun y => rho y * cdrF (dphi y) (S.k y) (S.m y) (S.p y) (S.q y) (chiSq S 0 y) (chiSq S 1 y)
      (aJ D α 0 y) (aJ D α 1 y) * iteratedDeriv 0 w y ^ 2) x ∧
    ContinuousAt (fun y => rho y * chiSq S 0 y * iteratedDeriv 0 w y * DquadJ (S.k y) (S.q y) (aJ D α 0 y)
      (aJ D α 1 y) (iteratedDeriv 0 w y) (iteratedDeriv 1 w y)) x := by
  have hO := h.mem61 hx
  have ck : ContinuousAt S.k x := (GraphOp.Fr.hasDerivAt_k S x).continuousAt
  have cm : ContinuousAt S.m x := (GraphOp.Fr.hasDerivAt_m S x).continuousAt
  have cp : ContinuousAt S.p x := (GraphOp.Fr.hasDerivAt_p S x).continuousAt
  have cq : ContinuousAt S.q x := (GraphOp.Fr.hasDerivAt_q S x).continuousAt
  have cr : ContinuousAt rho x := (EI.hasDerivAt_rho x).continuousAt
  have cd1 : ContinuousAt dphi x := ((EI.rho_wJet2 (x - 1) (x + 1)).p1.d x ⟨by linarith, by linarith⟩).continuousAt
  have cd2 : ContinuousAt dphi2 x :=
    ((EI.rho_wJet2 (x - 1) (x + 1)).p1.c' x ⟨by linarith, by linarith⟩).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have x0 : ContinuousAt (chiSq S 0) x := (continuous_chiSq S (by norm_num)).continuousAt
  have x1 : ContinuousAt (chiSq S 1) x := (continuous_chiSq S (by norm_num)).continuousAt
  have x2 : ContinuousAt (chiSq S 2) x := (continuous_chiSq S (by norm_num)).continuousAt
  have wc : ∀ j, j ≤ 4 → ContinuousAt (iteratedDeriv j w) x := fun j hj =>
    (EI.continuousOn_wj h.reg hj).continuousAt (EI.isOpen_O61.mem_nhds hO)
  have w0 := wc 0 (by norm_num)
  have w1 := wc 1 (by norm_num)
  have w2 := wc 2 (by norm_num)
  have w4 := wc 4 le_rfl
  have a0 : ContinuousAt (aJ D α 0) x := (continuous_aJ D α (by norm_num)).continuousAt
  have a1 : ContinuousAt (aJ D α 1) x := (continuous_aJ D α (by norm_num)).continuousAt
  have hal : 1 - S.k x * aJ D α 0 x ≠ 0 := by have := (h.al_a hx).ne'; unfold al at this; exact this
  have hal' : 1 + -1 * aJ D α 0 x * S.k x ≠ 0 := by intro hh; apply hal; linarith
  have hau : 1 - S.k x * (aJ D α 0 x + iteratedDeriv 0 w x) ≠ 0 := by
    have := (h.al_u hx).ne'; unfold al UJ at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [LcurvJ]; fun_prop
  · simp only [Q0J]; fun_prop
  · simp only [DlinJ]; fun_prop (disch := first | assumption | (apply pow_ne_zero; assumption))
  · simp only [cdrF]; fun_prop (disch := first | assumption | (apply pow_ne_zero; assumption))
  · have hp1 : (1 - S.k x * (aJ D α 0 x + iteratedDeriv 0 w x)) * (1 - S.k x * aJ D α 0 x) ≠ 0 :=
      mul_ne_zero hau hal
    have hp2 : (1 - S.k x * aJ D α 0 x) ^ 2 * (1 - S.k x * (aJ D α 0 x + iteratedDeriv 0 w x)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hal) hau
    simp only [DquadJ]
    fun_prop (disch := first | assumption | (apply pow_ne_zero; assumption))

theorem intOf {b : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ} (hf : ∀ x ∈ Icc 0 b, ContinuousAt f x) :
    IntervalIntegrable f volume 0 b :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hb]; exact fun x hx => (hf x hx).continuousWithinAt)

/-- **The `nl` identity.** -/
theorem nl_identity (h : NlHyp S D (B := B) C α (w := w)) :
    ipRho S (pNl S D α w) (wTilde S w)
      = (∫ x in (0 : ℝ)..S.xChi1, rho x * (R3 S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x (w x) (deriv w x)
            (iteratedDeriv 2 w x)
          + ∑ i : Fin 3, ∑ j : Fin 3, acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x i j
              * ![w x, deriv w x, iteratedDeriv 2 w x] i * ![w x, deriv w x, iteratedDeriv 2 w x] j))
        + (∫ x in (0 : ℝ)..S.xChi1, rho x * cdrAt S D (chiSq S 0 x) (chiSq S 1 x) α x * w x ^ 2)
        + ∫ x in (0 : ℝ)..S.xChi1, rho x * chiSq S 0 x * w x
            * DquadJ (S.k x) (S.q x) (u0d D α x 0) (u0d D α x 1) (w x) (deriv w x) := by
  have hb := h.b_pos
  obtain ⟨ta1, ta3, tw1, tw3, tx1⟩ := h.tip
  have tm := m_zero S
  have tq := q_zero S
  have ex0 := chiSq_end S (j := 0) (by norm_num)
  have ex1 := chiSq_end S (j := 1) (by norm_num)
  -- the two divergence forms
  have Iu := ibp_curv S hb (fun x hx => h.curvPt_u hx) (by simp [UJ, ta1, tw1]) (by simp [UJ, ta3, tw3]) tw1 tx1 tm
    ex0 ex1
  have Ia := ibp_curv S hb (fun x hx => h.curvPt_a hx) ta1 ta3 tw1 tx1 tm ex0 ex1
  obtain ⟨iFu, iTu⟩ := ibp_curv_int hb (fun x hx => h.curvPt_u hx)
  obtain ⟨iFa, iTa⟩ := ibp_curv_int hb (fun x hx => h.curvPt_a hx)
  -- linear flux and drift
  have IQ := int_Q0 S hb (fun x hx => h.linPt hx)
    (by simp only [GflJ, tw1, tw3, tx1, tm, EI.dphi_zero]; ring)
    (by simp only [GflJ, ex0, ex1]; ring)
  have ID := int_dlin S hb (fun x hx => h.driftPt hx) tq ex0
  have iL := intOf hb fun x hx => (h.cont_rest hx).1
  have iQ := intOf hb fun x hx => (h.cont_rest hx).2.1
  have iDl := intOf hb fun x hx => (h.cont_rest hx).2.2.1
  have iCd := intOf hb fun x hx => (h.cont_rest hx).2.2.2.1
  have iDq := intOf hb fun x hx => (h.cont_rest hx).2.2.2.2
  -- step A: the integrand
  have eA : ipRho S (pNl S D α w) (wTilde S w)
      = ∫ x in (0 : ℝ)..S.xChi1, (((rho x * chiSq S 0 x * iteratedDeriv 0 w x * GraphOp.Fcurv (S.k x) (S.m x) (S.p x)
            (S.q x) (UJ D α w 0 x) (UJ D α w 1 x) (UJ D α w 2 x) (UJ D α w 3 x) (UJ D α w 4 x)
          - rho x * chiSq S 0 x * iteratedDeriv 0 w x * GraphOp.Fcurv (S.k x) (S.m x) (S.p x) (S.q x) (aJ D α 0 x)
            (aJ D α 1 x) (aJ D α 2 x) (aJ D α 3 x) (aJ D α 4 x)
          - rho x * chiSq S 0 x * iteratedDeriv 0 w x * LcurvJ (S.k x) (S.m x) (S.p x) (iteratedDeriv 0 w x)
            (iteratedDeriv 1 w x) (iteratedDeriv 2 w x) (iteratedDeriv 4 w x))
          + rho x * chiSq S 0 x * iteratedDeriv 0 w x * DlinJ (S.k x) (S.q x) (aJ D α 0 x) (aJ D α 1 x)
            (iteratedDeriv 0 w x) (iteratedDeriv 1 w x))
          + rho x * chiSq S 0 x * iteratedDeriv 0 w x * DquadJ (S.k x) (S.q x) (aJ D α 0 x) (aJ D α 1 x)
            (iteratedDeriv 0 w x) (iteratedDeriv 1 w x)) := by
    unfold ipRho
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hb] at hx
    have h1 : 1 - S.k x * aJ D α 0 x ≠ 0 := by have := (h.al_a hx).ne'; unfold al at this; exact this
    have h2 : 1 - S.k x * (aJ D α 0 x + w x) ≠ 0 := by
      have := (h.al_u hx).ne'; unfold al UJ at this; simpa using this
    simp only [pNl, wTilde]
    rw [NAt_split x h1 h2, chiSq0]
    simp only [iteratedDeriv_zero]
    ring
  rw [eA, integral_add ((((iFu.sub iFa).sub iL).add iDl)) iDq, integral_add (((iFu.sub iFa).sub iL)) iDl,
    integral_sub (iFu.sub iFa) iL, integral_sub iFu iFa, Iu, Ia, ← IQ, ID]
  -- step D: combine the curvature terms
  have eD : ((∫ x in (0 : ℝ)..S.xChi1, rho x * (TcC0 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (chiSq S 0 x)
          (chiSq S 1 x) (chiSq S 2 x) (UJ D α w 0 x) (UJ D α w 1 x) (UJ D α w 2 x) * iteratedDeriv 0 w x
        + TcC1 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) (UJ D α w 0 x)
          (UJ D α w 1 x) (UJ D α w 2 x) * iteratedDeriv 1 w x
        + TcC2 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) (UJ D α w 0 x)
          (UJ D α w 1 x) (UJ D α w 2 x) * iteratedDeriv 2 w x))
      - ∫ x in (0 : ℝ)..S.xChi1, rho x * (TcC0 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (chiSq S 0 x)
          (chiSq S 1 x) (chiSq S 2 x) (aJ D α 0 x) (aJ D α 1 x) (aJ D α 2 x) * iteratedDeriv 0 w x
        + TcC1 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) (aJ D α 0 x)
          (aJ D α 1 x) (aJ D α 2 x) * iteratedDeriv 1 w x
        + TcC2 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) (aJ D α 0 x)
          (aJ D α 1 x) (aJ D α 2 x) * iteratedDeriv 2 w x))
      - ∫ x in (0 : ℝ)..S.xChi1, rho x * Q0J (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (chiSq S 0 x) (chiSq S 1 x)
          (chiSq S 2 x) (iteratedDeriv 0 w x) (iteratedDeriv 1 w x) (iteratedDeriv 2 w x)
      = ∫ x in (0 : ℝ)..S.xChi1, rho x * (R3 S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x (w x) (deriv w x)
            (iteratedDeriv 2 w x)
          + ∑ i : Fin 3, ∑ j : Fin 3, acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x i j
              * ![w x, deriv w x, iteratedDeriv 2 w x] i * ![w x, deriv w x, iteratedDeriv 2 w x] j) := by
    rw [← integral_sub iTu iTa, ← integral_sub (iTu.sub iTa) iQ]
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hb] at hx
    have hal : al (S.k x) (u0d D α x 0) ≠ 0 := (h.al_a hx).ne'
    have ts := taylor_split S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x (w x) (deriv w x) (iteratedDeriv 2 w x) hal
    rw [Q0_eq] at ts
    simp only [TcXat] at ts
    simp only [UJ, aJ_eq, iteratedDeriv_zero, iteratedDeriv_one]
    linear_combination (rho x) * ts
  have eC : (∫ x in (0 : ℝ)..S.xChi1, rho x * cdrF (dphi x) (S.k x) (S.m x) (S.p x) (S.q x) (chiSq S 0 x)
      (chiSq S 1 x) (aJ D α 0 x) (aJ D α 1 x) * iteratedDeriv 0 w x ^ 2)
      = ∫ x in (0 : ℝ)..S.xChi1, rho x * cdrAt S D (chiSq S 0 x) (chiSq S 1 x) α x * w x ^ 2 := by
    refine integral_congr fun x _ => ?_
    simp [cdrAt, aJ_eq]
  have eQ : (∫ x in (0 : ℝ)..S.xChi1, rho x * chiSq S 0 x * iteratedDeriv 0 w x * DquadJ (S.k x) (S.q x)
      (aJ D α 0 x) (aJ D α 1 x) (iteratedDeriv 0 w x) (iteratedDeriv 1 w x))
      = ∫ x in (0 : ℝ)..S.xChi1, rho x * chiSq S 0 x * w x
          * DquadJ (S.k x) (S.q x) (u0d D α x 0) (u0d D α x 1) (w x) (deriv w x) := by
    refine integral_congr fun x _ => ?_
    simp [aJ_eq]
  rw [← eD, ← eC, ← eQ]

/-- info: 'CWFlow.Hairclip.E02S.NlJ.nl_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nl_identity

end CWFlow.Hairclip.E02S.NlJ
