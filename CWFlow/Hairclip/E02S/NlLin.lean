import CWFlow.Hairclip.E02S.NlTaylor
import CWFlow.Hairclip.E02S.NlIBPCurv

/-!
# WP20R, E0_nl unit N5a: the linear part `∫ρ tco(0)[w,w] = ∫ρXw L_curv w`

* `tcoQ_eq`: `Σ_ij tco(c)_ij hᵢhⱼ = Σ_j ptc_j(c, h) h_j`;
* `Q0_eq`: at `c = 0` this is the explicit polynomial `Q0J` (`WP20R/tools/lin_flux.py`, `logs/lin_flux.log`);
* `d_flux`: `(ρ G)′ = ρ(Q0J − X w L_curv w)` with the flux
  `G = X w w‴ − X w′w″ − (X′ − φ′X) w w″ − 3k²X w w′ + 3(kmX − k²(X′ − φ′X)) w²` (hand-derived, checked by
  `lin_flux.py`, residual 0, and here by `ring`);
* `int_Q0`: `∫₀ᵇ ρ Q0J = ∫₀ᵇ ρ X w L_curv w` when `G` vanishes at both ends (tip: `w′ = w‴ = φ′ = m = X′ = 0`;
  right end `X = X′ = 0`);
* `Lop_split`: `GraphOp.Lop = L_curv + (w − qw′)/4`.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S.NlJ

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS

@[simp] theorem al_zero' (k : ℝ) : al k 0 = 1 := by simp [al]
@[simp] theorem al1_zero (k m : ℝ) : al1 k m 0 0 = 0 := by simp [al1]
@[simp] theorem al2_zero (k m p : ℝ) : al2 k m p 0 0 0 = 0 := by simp [al2]
@[simp] theorem EJ_zero (k : ℝ) : EJ k 0 0 = 1 := by simp [EJ]
@[simp] theorem sJ_zero (k : ℝ) : sJ k 0 0 = 1 := by simp [sJ]
@[simp] theorem J1_zero (k m : ℝ) : J1 k m 0 0 0 = 0 := by simp [J1]

/-- The curvature part of `L`: `L_curv w = −w⁗ − k²w″ − 5kmw′ − (3m² + kp)w`. -/
def LcurvJ (k m p w0 w1 w2 w4 : ℝ) : ℝ := -w4 - k ^ 2 * w2 - 5 * k * m * w1 - (3 * m ^ 2 + k * p) * w0

theorem Lop_split (k m p q w0 w1 w2 w3 w4 : ℝ) :
    GraphOp.Lop k m p q w0 w1 w2 w3 w4 = LcurvJ k m p w0 w1 w2 w4 + (w0 - q * w1) / 4 := by
  simp only [GraphOp.Lop, GraphOp.l1, GraphOp.c0, LcurvJ]; ring

/-- `Q0` (`lin_flux.py`). -/
def Q0J (f1 f2 k m p X X1 X2 W0 W1 W2 : ℝ) : ℝ :=
  -3*W0^2*X*f1^2*k^2 + 3*W0^2*X*f1*k*m + 3*W0^2*X*f2*k^2 - W0^2*X*k*p/4 + 6*W0^2*X1*f1*k^2 - 3*W0^2*X1*k*m
    - 3*W0^2*X2*k^2 + 9*W0*W1*X*f1*k^2 - 5*W0*W1*X*k*m - 9*W0*W1*X1*k^2 - W0*W2*X*f1^2 + W0*W2*X*f2
    - 4*W0*W2*X*k^2 + 2*W0*W2*X1*f1 - W0*W2*X2 - 3*W1^2*X*k^2 + 2*W1*W2*X*f1 - 2*W1*W2*X1 - W2^2*X

/-- The flux of the linear part. -/
def GflJ (X X1 f1 k m W0 W1 W2 W3 : ℝ) : ℝ :=
  X * W0 * W3 - X * W1 * W2 - (X1 - f1 * X) * W0 * W2 - 3 * k ^ 2 * X * W0 * W1
    + 3 * (k * m * X - k ^ 2 * (X1 - f1 * X)) * W0 ^ 2

section tq

variable (S : Shrinker) (X X1 X2 x c0 c1 c2 : ℝ)

theorem tcoQ_eq (hal : al (S.k x) c0 ≠ 0) (h0 h1 h2 : ℝ) :
    tcoQ S X X1 X2 x c0 c1 c2 h0 h1 h2
      = ptc0 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) X X1 X2 c0 c1 c2 h0 h1 h2 * h0
        + ptc1 (dphi x) (S.k x) (S.m x) X X1 c0 c1 c2 h0 h1 h2 * h1 + ptc2 (S.k x) (S.m x) X c0 c1 c2 h0 h1 h2 * h2 := by
  simp only [tcoQ, Fin.sum_univ_three, tco_eq S X X1 X2 x c0 c1 c2 hal]
  simp [ptcj]
  rw [ptc0_lin _ _ _ _ _ _ _ _ c0 c1 c2 h0 h1 h2 hal, ptc1_lin _ _ _ _ _ c0 c1 c2 h0 h1 h2 hal,
    ptc2_lin _ _ _ c0 c1 c2 h0 h1 h2 hal]
  ring

/-- **`Q0` at the base `c = 0`.** -/
theorem Q0_eq (h0 h1 h2 : ℝ) :
    tcoQ S X X1 X2 x 0 0 0 h0 h1 h2 = Q0J (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) X X1 X2 h0 h1 h2 := by
  rw [tcoQ_eq S X X1 X2 x 0 0 0 (by simp) h0 h1 h2]
  simp only [ptc0, ptc1, ptc2, pHdC0, pHdC1, pHdC2, pkap, pkapN, pPhi2, pPhi1, pPhi, pJ1, psJ, pal, pal1, pal2,
    HdC0, HdC1, HdC2, kap, Phi2, Phi1, Phi, al_zero', al1_zero, al2_zero, EJ_zero, sJ_zero, J1_zero, Q0J]
  ring

end tq

/-- Hypotheses of the linear flux at a point. -/
structure LinPt (X0 X1 X2 W0 W1 W2 W3 W4 : ℝ → ℝ) (x : ℝ) : Prop where
  x0 : HasDerivAt X0 (X1 x) x
  x1 : HasDerivAt X1 (X2 x) x
  cX2 : ContinuousAt X2 x
  w0 : HasDerivAt W0 (W1 x) x
  w1 : HasDerivAt W1 (W2 x) x
  w2 : HasDerivAt W2 (W3 x) x
  w3 : HasDerivAt W3 (W4 x) x
  cW4 : ContinuousAt W4 x

section flux

variable (S : Shrinker) {X0 X1 X2 W0 W1 W2 W3 W4 : ℝ → ℝ} {x : ℝ}

theorem d_flux (h : LinPt X0 X1 X2 W0 W1 W2 W3 W4 x) :
    HasDerivAt (fun y => rho y * GflJ (X0 y) (X1 y) (dphi y) (S.k y) (S.m y) (W0 y) (W1 y) (W2 y) (W3 y))
      (rho x * (Q0J (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (X0 x) (X1 x) (X2 x) (W0 x) (W1 x) (W2 x)
        - X0 x * W0 x * LcurvJ (S.k x) (S.m x) (S.p x) (W0 x) (W1 x) (W2 x) (W4 x))) x := by
  have hd : HasDerivAt dphi (dphi2 x) x := (EI.rho_wJet2 (x - 1) (x + 1)).p1.d x ⟨by linarith, by linarith⟩
  have hk := GraphOp.Fr.hasDerivAt_k S x
  have hm := GraphOp.Fr.hasDerivAt_m S x
  have hY := h.x1.sub (hd.mul h.x0)
  have hG := (((((h.x0.mul h.w0).mul h.w3).sub ((h.x0.mul h.w1).mul h.w2)).sub ((hY.mul h.w0).mul h.w2)).sub
    ((((hk.pow 2).const_mul 3).mul h.x0).mul h.w0 |>.mul h.w1)).add
    ((((hk.mul hm).mul h.x0).sub ((hk.pow 2).mul hY)).const_mul 3 |>.mul (h.w0.pow 2))
  have hR := (EI.hasDerivAt_rho x).mul hG
  refine hR.congr_deriv ?_
  simp only [Q0J, LcurvJ, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Nat.cast_ofNat]
  ring

/-- **N5a.** `∫₀ᵇ ρQ0 = ∫₀ᵇ ρX₀W₀L_curv` (generic jets; the flux vanishes at both ends). -/
theorem int_Q0 {b : ℝ} (hb : 0 ≤ b) (h : ∀ x ∈ Icc 0 b, LinPt X0 X1 X2 W0 W1 W2 W3 W4 x)
    (t0 : GflJ (X0 0) (X1 0) (dphi 0) (S.k 0) (S.m 0) (W0 0) (W1 0) (W2 0) (W3 0) = 0)
    (tb : GflJ (X0 b) (X1 b) (dphi b) (S.k b) (S.m b) (W0 b) (W1 b) (W2 b) (W3 b) = 0) :
    ∫ x in (0 : ℝ)..b, rho x * Q0J (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (X0 x) (X1 x) (X2 x) (W0 x) (W1 x) (W2 x)
      = ∫ x in (0 : ℝ)..b, rho x * X0 x * W0 x * LcurvJ (S.k x) (S.m x) (S.p x) (W0 x) (W1 x) (W2 x) (W4 x) := by
  have hu : uIcc (0 : ℝ) b = Icc 0 b := uIcc_of_le hb
  have cpt : ∀ x ∈ Icc 0 b, ContinuousAt (fun y => rho y * Q0J (dphi y) (dphi2 y) (S.k y) (S.m y) (S.p y) (X0 y)
      (X1 y) (X2 y) (W0 y) (W1 y) (W2 y)) x ∧
      ContinuousAt (fun y => rho y * X0 y * W0 y * LcurvJ (S.k y) (S.m y) (S.p y) (W0 y) (W1 y) (W2 y) (W4 y)) x := by
    intro x hx
    have hx' := h x hx
    have ck : ContinuousAt S.k x := (GraphOp.Fr.hasDerivAt_k S x).continuousAt
    have cm : ContinuousAt S.m x := (GraphOp.Fr.hasDerivAt_m S x).continuousAt
    have cp : ContinuousAt S.p x := (GraphOp.Fr.hasDerivAt_p S x).continuousAt
    have cr : ContinuousAt rho x := (EI.hasDerivAt_rho x).continuousAt
    have cd1 : ContinuousAt dphi x := ((EI.rho_wJet2 (x - 1) (x + 1)).p1.d x ⟨by linarith, by linarith⟩).continuousAt
    have cd2 : ContinuousAt dphi2 x :=
      ((EI.rho_wJet2 (x - 1) (x + 1)).p1.c' x ⟨by linarith, by linarith⟩).continuousAt
        (Icc_mem_nhds (by linarith) (by linarith))
    have c0 := hx'.x0.continuousAt
    have c1 := hx'.x1.continuousAt
    have c2 := hx'.cX2
    have e0 := hx'.w0.continuousAt
    have e1 := hx'.w1.continuousAt
    have e2 := hx'.w2.continuousAt
    have e4 := hx'.cW4
    constructor
    · simp only [Q0J]; fun_prop
    · simp only [LcurvJ]; fun_prop
  have iOf : ∀ f : ℝ → ℝ, (∀ x ∈ Icc 0 b, ContinuousAt f x) → IntervalIntegrable f volume 0 b := by
    intro f hf
    exact (ContinuousOn.intervalIntegrable (by rw [hu]; exact fun x hx => (hf x hx).continuousWithinAt))
  have i1 := iOf _ fun x hx => (cpt x hx).1
  have i2 := iOf _ fun x hx => (cpt x hx).2
  have hF : ∫ x in (0 : ℝ)..b, rho x * (Q0J (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (X0 x) (X1 x) (X2 x) (W0 x)
      (W1 x) (W2 x) - X0 x * W0 x * LcurvJ (S.k x) (S.m x) (S.p x) (W0 x) (W1 x) (W2 x) (W4 x)) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun x hx => d_flux S (h x (hu ▸ hx)))]
    · rw [t0, tb]; ring
    · have := i1.sub i2
      refine this.congr ?_
      intro y _; simp only [Pi.sub_apply]; ring
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  refine Eq.trans (intervalIntegral.integral_congr (fun y _ => ?_)) hF
  ring

end flux

/-- info: 'CWFlow.Hairclip.E02S.NlJ.int_Q0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms int_Q0

/-- info: 'CWFlow.Hairclip.E02S.NlJ.Q0_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Q0_eq

end CWFlow.Hairclip.E02S.NlJ
