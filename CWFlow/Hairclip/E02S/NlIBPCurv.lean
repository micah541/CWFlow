import CWFlow.Hairclip.E02S.NlCurvFun
import CWFlow.Hairclip.E02S.NlIBP

/-!
# WP20R, E0_nl unit N3: the curvature part in divergence form (generic jets)

`step3nl_v4c/v4bcert/tc_weighted.py` (1): for jets `U₀…U₄` of `u` (with `al = 1 − kU₀ ≠ 0` on `[0, b]`), weight jets
`X₀, X₁, X₂` and test jets `W₀, W₁, W₂`,

  `∫₀ᵇ ρ X₀ W₀ F_curv(U) = ∫₀ᵇ ρ (TcC0·W₀ + TcC1·W₁ + TcC2·W₂)`,

by the two integrations by parts of `NlIBP.ibp_two` with `F = ρX₀W₀/al`, `G = κ′/J`, `H = F′/J`
(`F_curv = −G′/al`, `NlCurvJet.fcurv_jet`; `−H′κ = ρ T_c^X/ρ`, `NlJet.tc_jet`). Boundary terms: at `x = 0`
`U₁ = U₃ = W₁ = X₁ = 0`, `m = φ′ = 0` give `κ′ = 0` and `F′ = 0`; at `x = b`, `X₀ = X₁ = 0` give `F = F′ = 0`.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S.NlJ

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS

/-- The hypotheses of the divergence form at one point `x`. -/
structure CurvPt (S : Shrinker) (U0 U1 U2 U3 U4 X0 X1 X2 W0 W1 W2 : ℝ → ℝ) (x : ℝ) : Prop where
  u : UJet U0 U1 U2 U3 U4 x
  x0 : HasDerivAt X0 (X1 x) x
  x1 : HasDerivAt X1 (X2 x) x
  w : WJ2 W0 W1 W2 x
  cU4 : ContinuousAt U4 x
  cX2 : ContinuousAt X2 x
  cW2 : ContinuousAt W2 x
  al : al (S.k x) (U0 x) ≠ 0

section cont

variable {S : Shrinker} {U0 U1 U2 U3 U4 X0 X1 X2 W0 W1 W2 : ℝ → ℝ} {x : ℝ}

theorem cont_pieces (h : CurvPt S U0 U1 U2 U3 U4 X0 X1 X2 W0 W1 W2 x) :
    ContinuousAt (fun y => rho y * F1n (S.k y) (S.m y) (X0 y) (X1 y) (dphi y) (U0 y) (U1 y) (W0 y) (W1 y)) x ∧
    ContinuousAt (fun y => kap1 (S.k y) (S.m y) (S.p y) (U0 y) (U1 y) (U2 y) (U3 y)) x ∧
    ContinuousAt (fun y => G1j (S.k y) (S.m y) (S.p y) (S.q y) (U0 y) (U1 y) (U2 y) (U3 y) (U4 y)) x ∧
    ContinuousAt (fun y => rho y * Hd (dphi y) (dphi2 y) (S.k y) (S.m y) (S.p y) (X0 y) (X1 y) (X2 y) (U0 y) (U1 y)
      (U2 y) (W0 y) (W1 y) (W2 y)) x := by
  have c0 := h.u.d0.continuousAt
  have c1 := h.u.d1.continuousAt
  have c2 := h.u.d2.continuousAt
  have c3 := h.u.d3.continuousAt
  have c4 := h.cU4
  have cx0 := h.x0.continuousAt
  have cx1 := h.x1.continuousAt
  have cx2 := h.cX2
  have cw0 := h.w.d0.continuousAt
  have cw1 := h.w.d1.continuousAt
  have cw2 := h.cW2
  have ck : ContinuousAt S.k x := (GraphOp.Fr.hasDerivAt_k S x).continuousAt
  have cm : ContinuousAt S.m x := (GraphOp.Fr.hasDerivAt_m S x).continuousAt
  have cp : ContinuousAt S.p x := (GraphOp.Fr.hasDerivAt_p S x).continuousAt
  have cq : ContinuousAt S.q x := (GraphOp.Fr.hasDerivAt_q S x).continuousAt
  have cr : ContinuousAt rho x := (EI.hasDerivAt_rho x).continuousAt
  have cd1 : ContinuousAt dphi x := ((EI.rho_wJet2 (x - 1) (x + 1)).p1.d x ⟨by linarith, by linarith⟩).continuousAt
  have cd2 : ContinuousAt dphi2 x :=
    ((EI.rho_wJet2 (x - 1) (x + 1)).p1.c' x ⟨by linarith, by linarith⟩).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hal := h.al
  have hs : sJ (S.k x) (U0 x) (U1 x) ≠ 0 := (sJ_pos hal).ne'
  simp only [al] at hal
  simp only [sJ, EJ, al] at hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [F1n, Phi1, Phi, al1, al]
    fun_prop (disch := first | assumption | (apply pow_ne_zero; assumption))
  · simp only [kap1, kapN1, kapN, J1, aE, Qj, Qj1, al1, al, EJ, sJ]
    fun_prop (disch := first | assumption | (apply pow_ne_zero; assumption))
  · simp only [G1j, kap2, kap1, Jd2, J1, kapN2, kapN1, kapN, aE1, aE, Qj, Qj1, Qj2, al1, al2, al, EJ, sJ]
    fun_prop (disch := first | assumption | (apply pow_ne_zero; assumption))
  · simp only [Hd, HdC0, HdC1, HdC2, Phi2, Phi1, Phi, J1, al1, al2, al, EJ, sJ]
    fun_prop (disch := first | assumption | (apply pow_ne_zero; assumption))

end cont

/-- **N3 (generic).** The divergence form of the curvature part. -/
theorem ibp_curv (S : Shrinker) {b : ℝ} (hb : 0 ≤ b) {U0 U1 U2 U3 U4 X0 X1 X2 W0 W1 W2 : ℝ → ℝ}
    (h : ∀ x ∈ Icc 0 b, CurvPt S U0 U1 U2 U3 U4 X0 X1 X2 W0 W1 W2 x)
    (tU1 : U1 0 = 0) (tU3 : U3 0 = 0) (tW1 : W1 0 = 0) (tX1 : X1 0 = 0) (tm : S.m 0 = 0)
    (eX0 : X0 b = 0) (eX1 : X1 b = 0) :
    ∫ x in (0 : ℝ)..b, rho x * X0 x * W0 x
        * GraphOp.Fcurv (S.k x) (S.m x) (S.p x) (S.q x) (U0 x) (U1 x) (U2 x) (U3 x) (U4 x)
      = ∫ x in (0 : ℝ)..b, rho x * (TcC0 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (X0 x) (X1 x) (X2 x) (U0 x) (U1 x)
            (U2 x) * W0 x
          + TcC1 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (X0 x) (X1 x) (X2 x) (U0 x) (U1 x) (U2 x) * W1 x
          + TcC2 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (X0 x) (X1 x) (X2 x) (U0 x) (U1 x) (U2 x) * W2 x) := by
  have hu : uIcc (0 : ℝ) b = Icc 0 b := uIcc_of_le hb
  set F : ℝ → ℝ := fun y => rho y * X0 y * W0 y / al (S.k y) (U0 y) with hFd
  set F1 : ℝ → ℝ := fun y => rho y * F1n (S.k y) (S.m y) (X0 y) (X1 y) (dphi y) (U0 y) (U1 y) (W0 y) (W1 y) with hF1d
  set G : ℝ → ℝ := fun y => Gj (S.k y) (S.m y) (S.p y) (U0 y) (U1 y) (U2 y) (U3 y) with hGd
  set G1 : ℝ → ℝ := fun y => G1j (S.k y) (S.m y) (S.p y) (S.q y) (U0 y) (U1 y) (U2 y) (U3 y) (U4 y) with hG1d
  set H : ℝ → ℝ := fun y => rho y * F1n (S.k y) (S.m y) (X0 y) (X1 y) (dphi y) (U0 y) (U1 y) (W0 y) (W1 y)
    / sJ (S.k y) (U0 y) (U1 y) with hHd
  set H1 : ℝ → ℝ := fun y => rho y * Hd (dphi y) (dphi2 y) (S.k y) (S.m y) (S.p y) (X0 y) (X1 y) (X2 y) (U0 y) (U1 y)
    (U2 y) (W0 y) (W1 y) (W2 y) with hH1d
  set κ : ℝ → ℝ := fun y => kap (S.k y) (S.m y) (U0 y) (U1 y) (U2 y) with hκd
  set κ1 : ℝ → ℝ := fun y => kap1 (S.k y) (S.m y) (S.p y) (U0 y) (U1 y) (U2 y) (U3 y) with hκ1d
  have dF : ∀ x ∈ uIcc 0 b, HasDerivAt F (F1 x) x := by
    intro x hx; rw [hu] at hx; have hx' := h x hx
    exact d_F S hx'.al hx'.u.d0 hx'.x0 hx'.w.d0
  have dG : ∀ x ∈ uIcc 0 b, HasDerivAt G (G1 x) x := by
    intro x hx; rw [hu] at hx; have hx' := h x hx
    exact d_G S hx'.al hx'.u
  have dH : ∀ x ∈ uIcc 0 b, HasDerivAt H (H1 x) x := by
    intro x hx; rw [hu] at hx; have hx' := h x hx
    exact d_H S hx'.al hx'.u.d0 hx'.u.d1 hx'.x0 hx'.x1 hx'.w
  have dκ : ∀ x ∈ uIcc 0 b, HasDerivAt κ (κ1 x) x := by
    intro x hx; rw [hu] at hx; have hx' := h x hx
    exact d_kap S hx'.al hx'.u
  have cAll := fun x (hx : x ∈ Icc 0 b) => cont_pieces (h x hx)
  have iOf : ∀ f : ℝ → ℝ, (∀ x ∈ Icc 0 b, ContinuousAt f x) → IntervalIntegrable f volume 0 b := by
    intro f hf
    exact (ContinuousOn.intervalIntegrable (by rw [hu]; exact fun x hx => (hf x hx).continuousWithinAt))
  have iF1 := iOf F1 fun x hx => (cAll x hx).1
  have iκ1 := iOf κ1 fun x hx => (cAll x hx).2.1
  have iG1 := iOf G1 fun x hx => (cAll x hx).2.2.1
  have iH1 := iOf H1 fun x hx => (cAll x hx).2.2.2
  have hmid : ∀ x ∈ uIcc 0 b, F1 x * G x = H x * κ1 x := by
    intro x _; simp only [hF1d, hGd, hHd, hκ1d, Gj]; ring
  -- boundary terms
  have hG0 : G 0 = 0 := by
    simp only [hGd, Gj, kap1, kapN1, kapN, J1, aE, Qj, Qj1, al1, tU1, tU3, tm]; try ring
  have hFb : F b = 0 := by simp only [hFd, eX0]; try ring
  have hH0 : H 0 = 0 := by
    simp only [hHd, F1n, Phi1, Phi, al1, tU1, tW1, tX1, tm, EI.dphi_zero]; try ring
  have hHb : H b = 0 := by simp only [hHd, F1n, Phi1, Phi, eX0, eX1]; try ring
  have key := ibp_two dF dG dH dκ iF1 iG1 iH1 iκ1 hmid (by rw [hG0, mul_zero]) (by rw [hFb, zero_mul])
    (by rw [hH0, zero_mul]) (by rw [hHb, zero_mul])
  -- pointwise identities
  have e1 : ∀ x ∈ uIcc 0 b, rho x * X0 x * W0 x
      * GraphOp.Fcurv (S.k x) (S.m x) (S.p x) (S.q x) (U0 x) (U1 x) (U2 x) (U3 x) (U4 x) = -(F x * G1 x) := by
    intro x hx; rw [hu] at hx; have hal := (h x hx).al
    rw [fcurv_jet _ _ _ _ _ _ _ _ _ hal]; simp only [hFd, hG1d]; field_simp; try ring
  have e2 : ∀ x ∈ uIcc 0 b, H1 x * κ x = -(rho x * (TcC0 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (X0 x) (X1 x)
      (X2 x) (U0 x) (U1 x) (U2 x) * W0 x
      + TcC1 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (X0 x) (X1 x) (X2 x) (U0 x) (U1 x) (U2 x) * W1 x
      + TcC2 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (X0 x) (X1 x) (X2 x) (U0 x) (U1 x) (U2 x) * W2 x)) := by
    intro x hx; rw [hu] at hx; have hal := (h x hx).al
    rw [← tc_jet _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal]; simp only [hH1d, hκd]; ring
  rw [integral_congr e1, intervalIntegral.integral_neg, key, integral_congr e2, intervalIntegral.integral_neg, neg_neg]

/-- info: 'CWFlow.Hairclip.E02S.NlJ.ibp_curv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ibp_curv

end CWFlow.Hairclip.E02S.NlJ
