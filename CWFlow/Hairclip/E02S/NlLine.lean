import CWFlow.Hairclip.E02S.NlJet

/-!
# WP20R, E0_nl unit N6 (jet level): derivatives of `T_c^X/ρ` along lines `U = c + e d`

The coefficients `TcC_j` (`E0TDefs.lean`) are differentiated along a line `e ↦ c + e d` in the jet variables
`(U₀, U₁, U₂)` at `e = 0`, profile and weight jets fixed. Route: near `e = 0`, `al ≠ 0` and `TcC_j = −HdC_j·kap`
(`NlJet.tc0_jet` …), and the structured form is differentiated piece by piece. The values `ptcj c d` are explicit
and **linear in `d`** (`ptc_lin`), so the directional derivative is `Σ_i d_i ∂_{U_i}C_j(c)` (used for `R3` and
`acoef`, unit N6) and at `c = 0` the partials are explicit polynomials (unit N5).

`p…` = derivative along the line at `e = 0` of the jet quantity `…` (`NlJet` names).
-/

open Filter Topology

noncomputable section

namespace CWFlow.Hairclip.E02S.NlJ

section line

variable (f1 f2 k m p X X1 X2 c0 c1 c2 d0 d1 d2 : ℝ)

/-- `∂al`. -/
def pal : ℝ := -(k * d0)
/-- `∂al′`. -/
def pal1 : ℝ := -(m * d0 + k * d1)
/-- `∂al″`. -/
def pal2 : ℝ := -(p / 4 * d0 + 2 * m * d1 + k * d2)
/-- `∂J`. -/
def psJ : ℝ := (al k c0 * pal k d0 + c1 * d1) / sJ k c0 c1
/-- `∂J′`. -/
def pJ1 : ℝ :=
  ((pal k d0 * al1 k m c0 c1 + al k c0 * pal1 k m d0 d1 + d1 * c2 + c1 * d2) * sJ k c0 c1
      - (al k c0 * al1 k m c0 c1 + c1 * c2) * psJ k c0 c1 d0 d1) / sJ k c0 c1 ^ 2
/-- `∂Φ`. -/
def pPhi : ℝ := -(X * pal k d0) / al k c0 ^ 2
/-- `∂Φ₁`. -/
def pPhi1 : ℝ :=
  -((-(f1 * X) + X1) * pal k d0) / al k c0 ^ 2
    - X * (pal1 k m d0 d1 / al k c0 ^ 2 - 2 * al1 k m c0 c1 * pal k d0 / al k c0 ^ 3)
/-- `∂Φ₂`. -/
def pPhi2 : ℝ :=
  (-((-(f2 * X) - f1 * X1 + X2) * pal k d0) / al k c0 ^ 2
      - (-(f1 * X) + X1) * (pal1 k m d0 d1 / al k c0 ^ 2 - 2 * al1 k m c0 c1 * pal k d0 / al k c0 ^ 3)
      - ((X1 * pal1 k m d0 d1 + X * pal2 k m p d0 d1 d2) / al k c0 ^ 2
          - 2 * (X1 * al1 k m c0 c1 + X * al2 k m p c0 c1 c2) * pal k d0 / al k c0 ^ 3)
      + 2 * X * (2 * al1 k m c0 c1 * pal1 k m d0 d1 / al k c0 ^ 3
          - 3 * al1 k m c0 c1 ^ 2 * pal k d0 / al k c0 ^ 4))
    - f1 * pPhi1 f1 k m X X1 c0 c1 d0 d1
/-- `∂(numerator of κ)`. -/
def pkapN : ℝ :=
  pal k d0 * c2 + al k c0 * d2 + k * (2 * (al k c0 * pal k d0 + c1 * d1)) + d1 * (m * c0 + k * c1)
    + c1 * (m * d0 + k * d1)
/-- `∂κ`. -/
def pkap : ℝ :=
  pkapN k m c0 c1 c2 d0 d1 d2 / sJ k c0 c1 ^ 3
    - 3 * (al k c0 * c2 + k * EJ k c0 c1 + c1 * (m * c0 + k * c1)) * psJ k c0 c1 d0 d1 / sJ k c0 c1 ^ 4
/-- `∂HdC0`. -/
def pHdC0 : ℝ :=
  (pPhi2 f1 f2 k m p X X1 X2 c0 c1 c2 d0 d1 d2 * sJ k c0 c1 + Phi2 f1 f2 k m p X X1 X2 c0 c1 c2 * psJ k c0 c1 d0 d1
      - pPhi1 f1 k m X X1 c0 c1 d0 d1 * J1 k m c0 c1 c2 - Phi1 f1 k m X X1 c0 c1 * pJ1 k m c0 c1 c2 d0 d1 d2)
      / sJ k c0 c1 ^ 2
    - (Phi2 f1 f2 k m p X X1 X2 c0 c1 c2 * sJ k c0 c1 - Phi1 f1 k m X X1 c0 c1 * J1 k m c0 c1 c2)
      * (2 * psJ k c0 c1 d0 d1) / sJ k c0 c1 ^ 3
/-- `∂HdC1`. -/
def pHdC1 : ℝ :=
  (2 * pPhi1 f1 k m X X1 c0 c1 d0 d1 * sJ k c0 c1 + 2 * Phi1 f1 k m X X1 c0 c1 * psJ k c0 c1 d0 d1
      - pPhi k X c0 d0 * J1 k m c0 c1 c2 - Phi k X c0 * pJ1 k m c0 c1 c2 d0 d1 d2) / sJ k c0 c1 ^ 2
    - (2 * Phi1 f1 k m X X1 c0 c1 * sJ k c0 c1 - Phi k X c0 * J1 k m c0 c1 c2)
      * (2 * psJ k c0 c1 d0 d1) / sJ k c0 c1 ^ 3
/-- `∂HdC2`. -/
def pHdC2 : ℝ := pPhi k X c0 d0 / sJ k c0 c1 - Phi k X c0 * psJ k c0 c1 d0 d1 / sJ k c0 c1 ^ 2
/-- `∂TcC0`. -/
def ptc0 : ℝ :=
  -(pHdC0 f1 f2 k m p X X1 X2 c0 c1 c2 d0 d1 d2 * kap k m c0 c1 c2
    + HdC0 f1 f2 k m p X X1 X2 c0 c1 c2 * pkap k m c0 c1 c2 d0 d1 d2)
/-- `∂TcC1`. -/
def ptc1 : ℝ :=
  -(pHdC1 f1 k m X X1 c0 c1 c2 d0 d1 d2 * kap k m c0 c1 c2 + HdC1 f1 k m X X1 c0 c1 c2 * pkap k m c0 c1 c2 d0 d1 d2)
/-- `∂TcC2`. -/
def ptc2 : ℝ := -(pHdC2 k X c0 c1 d0 d1 * kap k m c0 c1 c2 + HdC2 k X c0 c1 * pkap k m c0 c1 c2 d0 d1 d2)

end line

section lemmas

variable (f1 f2 k m p X X1 X2 c0 c1 c2 d0 d1 d2 : ℝ)

theorem hline (c d : ℝ) : HasDerivAt (fun e : ℝ => c + e * d) d 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c

theorem l_al : HasDerivAt (fun e : ℝ => al k (c0 + e * d0)) (pal k d0) 0 := by
  have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hline c0 d0).const_mul k)
  unfold al pal; refine h.congr_deriv ?_; ring

theorem l_al1 : HasDerivAt (fun e : ℝ => al1 k m (c0 + e * d0) (c1 + e * d1)) (pal1 k m d0 d1) 0 := by
  have h := (((hline c0 d0).const_mul m).add ((hline c1 d1).const_mul k)).neg
  unfold al1 pal1; refine h.congr_deriv ?_; ring

theorem l_al2 : HasDerivAt (fun e : ℝ => al2 k m p (c0 + e * d0) (c1 + e * d1) (c2 + e * d2))
    (pal2 k m p d0 d1 d2) 0 := by
  have h := ((((hline c0 d0).const_mul (p / 4)).add ((hline c1 d1).const_mul (2 * m))).add
    ((hline c2 d2).const_mul k)).neg
  unfold al2 pal2; refine h.congr_deriv ?_; ring

theorem l_EJ : HasDerivAt (fun e : ℝ => EJ k (c0 + e * d0) (c1 + e * d1))
    (2 * (al k c0 * pal k d0 + c1 * d1)) 0 := by
  have h := ((l_al k c0 d0).pow 2).add ((hline c1 d1).pow 2)
  unfold EJ; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    zero_mul, mul_zero, add_zero, Nat.cast_ofNat, pow_one]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem l_sJ (hal : al k c0 ≠ 0) : HasDerivAt (fun e : ℝ => sJ k (c0 + e * d0) (c1 + e * d1))
    (psJ k c0 c1 d0 d1) 0 := by
  have hs := (sJ_pos (U1 := c1) hal).ne'
  have hE : EJ k (c0 + 0 * d0) (c1 + 0 * d1) ≠ 0 := by simp only [zero_mul, add_zero]; rw [← sJ_sq]; positivity
  have h : HasDerivAt (fun e : ℝ => sJ k (c0 + e * d0) (c1 + e * d1))
      (2 * (al k c0 * pal k d0 + c1 * d1) / (2 * sJ k (c0 + 0 * d0) (c1 + 0 * d1))) 0 :=
    (l_EJ k c0 c1 d0 d1).sqrt hE
  unfold psJ; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    zero_mul, mul_zero, add_zero, Nat.cast_ofNat, pow_one]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem l_J1 (hal : al k c0 ≠ 0) : HasDerivAt (fun e : ℝ => J1 k m (c0 + e * d0) (c1 + e * d1) (c2 + e * d2))
    (pJ1 k m c0 c1 c2 d0 d1 d2) 0 := by
  have hs := (sJ_pos (U1 := c1) hal).ne'
  have hs' : sJ k (c0 + 0 * d0) (c1 + 0 * d1) ≠ 0 := by simpa using hs
  have h := (((l_al k c0 d0).mul (l_al1 k m c0 c1 d0 d1)).add ((hline c1 d1).mul (hline c2 d2))).div
    (l_sJ k c0 c1 d0 d1 hal) hs'
  unfold J1 pJ1; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    zero_mul, mul_zero, add_zero, Nat.cast_ofNat, pow_one]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem l_Phi (hal : al k c0 ≠ 0) : HasDerivAt (fun e : ℝ => Phi k X (c0 + e * d0)) (pPhi k X c0 d0) 0 := by
  have hal' : al k (c0 + 0 * d0) ≠ 0 := by simpa using hal
  have h := (hasDerivAt_const (0 : ℝ) X).div (l_al k c0 d0) hal'
  unfold Phi pPhi; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    zero_mul, mul_zero, add_zero, Nat.cast_ofNat, pow_one]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem l_Phi1 (hal : al k c0 ≠ 0) : HasDerivAt (fun e : ℝ => Phi1 f1 k m X X1 (c0 + e * d0) (c1 + e * d1))
    (pPhi1 f1 k m X X1 c0 c1 d0 d1) 0 := by
  have hal' : al k (c0 + 0 * d0) ≠ 0 := by simpa using hal
  have hA := l_al k c0 d0
  have h := ((hasDerivAt_const (0 : ℝ) (-(f1 * X) + X1)).div hA hal').sub
    (((l_al1 k m c0 c1 d0 d1).const_mul X).div (hA.pow 2) (pow_ne_zero 2 hal'))
  unfold Phi1 pPhi1; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    zero_mul, mul_zero, add_zero, Nat.cast_ofNat, pow_one]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem l_Phi2 (hal : al k c0 ≠ 0) :
    HasDerivAt (fun e : ℝ => Phi2 f1 f2 k m p X X1 X2 (c0 + e * d0) (c1 + e * d1) (c2 + e * d2))
      (pPhi2 f1 f2 k m p X X1 X2 c0 c1 c2 d0 d1 d2) 0 := by
  have hal' : al k (c0 + 0 * d0) ≠ 0 := by simpa using hal
  have hA := l_al k c0 d0
  have hA1 := l_al1 k m c0 c1 d0 d1
  have h := (((((hasDerivAt_const (0 : ℝ) (-(f2 * X) - f1 * X1 + X2)).div hA hal').sub
      ((hA1.const_mul (-(f1 * X) + X1)).div (hA.pow 2) (pow_ne_zero 2 hal'))).sub
      (((hA1.const_mul X1).add ((l_al2 k m p c0 c1 c2 d0 d1 d2).const_mul X)).div (hA.pow 2)
        (pow_ne_zero 2 hal'))).add
      (((hA1.pow 2).const_mul (2 * X)).div (hA.pow 3) (pow_ne_zero 3 hal'))).sub
      ((l_Phi1 f1 k m X X1 c0 c1 d0 d1 hal).const_mul f1)
  unfold Phi2 pPhi2; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    zero_mul, mul_zero, add_zero, Nat.cast_ofNat, pow_one]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem l_kap (hal : al k c0 ≠ 0) : HasDerivAt (fun e : ℝ => kap k m (c0 + e * d0) (c1 + e * d1) (c2 + e * d2))
    (pkap k m c0 c1 c2 d0 d1 d2) 0 := by
  have hs := (sJ_pos (U1 := c1) hal).ne'
  have hs' : sJ k (c0 + 0 * d0) (c1 + 0 * d1) ≠ 0 := by simpa using hs
  have hN : HasDerivAt (fun e : ℝ => al k (c0 + e * d0) * (c2 + e * d2) + k * EJ k (c0 + e * d0) (c1 + e * d1)
      + (c1 + e * d1) * (m * (c0 + e * d0) + k * (c1 + e * d1))) (pkapN k m c0 c1 c2 d0 d1 d2) 0 := by
    have h := (((l_al k c0 d0).mul (hline c2 d2)).add ((l_EJ k c0 c1 d0 d1).const_mul k)).add
      ((hline c1 d1).mul (((hline c0 d0).const_mul m).add ((hline c1 d1).const_mul k)))
    unfold pkapN; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    zero_mul, mul_zero, add_zero, Nat.cast_ofNat, pow_one]) <;> first | ring1 | (field_simp; ring1) | field_simp
  have h := hN.div ((l_sJ k c0 c1 d0 d1 hal).pow 3) (pow_ne_zero 3 hs')
  unfold pkap; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    zero_mul, mul_zero, add_zero, Nat.cast_ofNat, pow_one]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem l_HdC0 (hal : al k c0 ≠ 0) :
    HasDerivAt (fun e : ℝ => HdC0 f1 f2 k m p X X1 X2 (c0 + e * d0) (c1 + e * d1) (c2 + e * d2))
      (pHdC0 f1 f2 k m p X X1 X2 c0 c1 c2 d0 d1 d2) 0 := by
  have hs := (sJ_pos (U1 := c1) hal).ne'
  have hs' : sJ k (c0 + 0 * d0) (c1 + 0 * d1) ≠ 0 := by simpa using hs
  have hS := l_sJ k c0 c1 d0 d1 hal
  have h := (((l_Phi2 f1 f2 k m p X X1 X2 c0 c1 c2 d0 d1 d2 hal).mul hS).sub
    ((l_Phi1 f1 k m X X1 c0 c1 d0 d1 hal).mul (l_J1 k m c0 c1 c2 d0 d1 d2 hal))).div (hS.pow 2) (pow_ne_zero 2 hs')
  unfold HdC0 pHdC0; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    zero_mul, mul_zero, add_zero, Nat.cast_ofNat, pow_one]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem l_HdC1 (hal : al k c0 ≠ 0) :
    HasDerivAt (fun e : ℝ => HdC1 f1 k m X X1 (c0 + e * d0) (c1 + e * d1) (c2 + e * d2))
      (pHdC1 f1 k m X X1 c0 c1 c2 d0 d1 d2) 0 := by
  have hs := (sJ_pos (U1 := c1) hal).ne'
  have hs' : sJ k (c0 + 0 * d0) (c1 + 0 * d1) ≠ 0 := by simpa using hs
  have hS := l_sJ k c0 c1 d0 d1 hal
  have h := ((((l_Phi1 f1 k m X X1 c0 c1 d0 d1 hal).const_mul 2).mul hS).sub
    ((l_Phi k X c0 d0 hal).mul (l_J1 k m c0 c1 c2 d0 d1 d2 hal))).div (hS.pow 2) (pow_ne_zero 2 hs')
  unfold HdC1 pHdC1; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    zero_mul, mul_zero, add_zero, Nat.cast_ofNat, pow_one]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem l_HdC2 (hal : al k c0 ≠ 0) :
    HasDerivAt (fun e : ℝ => HdC2 k X (c0 + e * d0) (c1 + e * d1)) (pHdC2 k X c0 c1 d0 d1) 0 := by
  have hs := (sJ_pos (U1 := c1) hal).ne'
  have hs' : sJ k (c0 + 0 * d0) (c1 + 0 * d1) ≠ 0 := by simpa using hs
  have e : (fun e : ℝ => HdC2 k X (c0 + e * d0) (c1 + e * d1))
      = fun e : ℝ => Phi k X (c0 + e * d0) / sJ k (c0 + e * d0) (c1 + e * d1) := by
    funext e
    unfold HdC2
    rcases eq_or_ne (sJ k (c0 + e * d0) (c1 + e * d1)) 0 with h2 | h2
    · simp [h2]
    · field_simp
  rw [e]
  have h := (l_Phi k X c0 d0 hal).div (l_sJ k c0 c1 d0 d1 hal) hs'
  unfold pHdC2; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    zero_mul, mul_zero, add_zero, Nat.cast_ofNat, pow_one]) <;> first | ring1 | (field_simp; ring1) | field_simp

/-- eventually `al ≠ 0` along the line near `e = 0`. -/
theorem al_ev (hal : al k c0 ≠ 0) : ∀ᶠ e in 𝓝 (0 : ℝ), al k (c0 + e * d0) ≠ 0 := by
  have hc : ContinuousAt (fun e : ℝ => al k (c0 + e * d0)) 0 := by unfold al; fun_prop
  exact hc.eventually_ne (by simpa using hal)

/-- **Line derivative of `TcC0`.** -/
theorem l_tc0 (hal : al k c0 ≠ 0) :
    HasDerivAt (fun e : ℝ => TcC0 f1 f2 k m p X X1 X2 (c0 + e * d0) (c1 + e * d1) (c2 + e * d2))
      (ptc0 f1 f2 k m p X X1 X2 c0 c1 c2 d0 d1 d2) 0 := by
  have h := ((l_HdC0 f1 f2 k m p X X1 X2 c0 c1 c2 d0 d1 d2 hal).mul (l_kap k m c0 c1 c2 d0 d1 d2 hal)).neg
  have hev : (fun e : ℝ => TcC0 f1 f2 k m p X X1 X2 (c0 + e * d0) (c1 + e * d1) (c2 + e * d2)) =ᶠ[𝓝 0]
      fun e => -(HdC0 f1 f2 k m p X X1 X2 (c0 + e * d0) (c1 + e * d1) (c2 + e * d2)
        * kap k m (c0 + e * d0) (c1 + e * d1) (c2 + e * d2)) := by
    filter_upwards [al_ev k c0 d0 hal] with e he using (tc0_jet _ _ _ _ _ _ _ _ _ _ _ he).symm
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold ptc0; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    zero_mul, mul_zero, add_zero, Nat.cast_ofNat, pow_one]) <;> first | ring1 | (field_simp; ring1) | field_simp

/-- **Line derivative of `TcC1`.** -/
theorem l_tc1 (hal : al k c0 ≠ 0) :
    HasDerivAt (fun e : ℝ => TcC1 f1 f2 k m p X X1 X2 (c0 + e * d0) (c1 + e * d1) (c2 + e * d2))
      (ptc1 f1 k m X X1 c0 c1 c2 d0 d1 d2) 0 := by
  have h := ((l_HdC1 f1 k m X X1 c0 c1 c2 d0 d1 d2 hal).mul (l_kap k m c0 c1 c2 d0 d1 d2 hal)).neg
  have hev : (fun e : ℝ => TcC1 f1 f2 k m p X X1 X2 (c0 + e * d0) (c1 + e * d1) (c2 + e * d2)) =ᶠ[𝓝 0]
      fun e => -(HdC1 f1 k m X X1 (c0 + e * d0) (c1 + e * d1) (c2 + e * d2)
        * kap k m (c0 + e * d0) (c1 + e * d1) (c2 + e * d2)) := by
    filter_upwards [al_ev k c0 d0 hal] with e he using (tc1_jet _ _ _ _ _ _ _ _ _ _ _ he).symm
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold ptc1; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    zero_mul, mul_zero, add_zero, Nat.cast_ofNat, pow_one]) <;> first | ring1 | (field_simp; ring1) | field_simp

/-- **Line derivative of `TcC2`.** -/
theorem l_tc2 (hal : al k c0 ≠ 0) :
    HasDerivAt (fun e : ℝ => TcC2 f1 f2 k m p X X1 X2 (c0 + e * d0) (c1 + e * d1) (c2 + e * d2))
      (ptc2 k m X c0 c1 c2 d0 d1 d2) 0 := by
  have h := ((l_HdC2 k X c0 c1 d0 d1 hal).mul (l_kap k m c0 c1 c2 d0 d1 d2 hal)).neg
  have hev : (fun e : ℝ => TcC2 f1 f2 k m p X X1 X2 (c0 + e * d0) (c1 + e * d1) (c2 + e * d2)) =ᶠ[𝓝 0]
      fun e => -(HdC2 k X (c0 + e * d0) (c1 + e * d1) * kap k m (c0 + e * d0) (c1 + e * d1) (c2 + e * d2)) := by
    filter_upwards [al_ev k c0 d0 hal] with e he using (tc2_jet f1 f2 _ _ p _ X1 X2 _ _ _ he).symm
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold ptc2; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    zero_mul, mul_zero, add_zero, Nat.cast_ofNat, pow_one]) <;> first | ring1 | (field_simp; ring1) | field_simp

end lemmas

/-- info: 'CWFlow.Hairclip.E02S.NlJ.l_tc0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms l_tc0

end CWFlow.Hairclip.E02S.NlJ
