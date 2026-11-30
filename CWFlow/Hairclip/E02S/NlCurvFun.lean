import CWFlow.Hairclip.E02S.NlCurvJet
import CWFlow.Hairclip.GraphOpFrenet
import CWFlow.Hairclip.EI.SupsInterp

/-!
# WP20R, E0_nl units N2/N3 (function level): derivatives of the pieces of the two integrations by parts

Generic jets `U₀ … U₄` (`U_j′ = U_{j+1}` at the point), weight jets `X₀, X₁, X₂`, test jets `W₀, W₁, W₂`, the profile
`k, m, p, q` (`GraphOp.Fr`: `k′ = m`, `m′ = p/4`, `p′ = −kq`) and `ρ′ = −φ′ρ`, `φ″ = dphi2`. At a point with
`al = 1 − kU₀ ≠ 0`:

* `κ′ = kap1`, `(κ′/J)′ = G1j` (`d_kap`, `d_G`), so by `fcurv_jet` `F_curv = −G1j/al`;
* `F = ρX₀W₀/al`: `F′ = ρ(Phi1·W₀ + Phi·W₁)` (`d_F`); `H = F′/J`: `H′ = ρ·Hd` (`d_H`), so by `tc_jet` `−H′κ = ρ T_c^X/ρ`.

All derivative values are checked by `field_simp; ring` against the jet definitions of `NlJet`, `NlCurvJet`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.E02S.NlJ

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS

/-- Derivatives of the jets of a `C⁴` function at `x`. -/
structure UJet (U0 U1 U2 U3 U4 : ℝ → ℝ) (x : ℝ) : Prop where
  d0 : HasDerivAt U0 (U1 x) x
  d1 : HasDerivAt U1 (U2 x) x
  d2 : HasDerivAt U2 (U3 x) x
  d3 : HasDerivAt U3 (U4 x) x

/-- Derivatives of the jets of a `C²` function at `x`. -/
structure WJ2 (W0 W1 W2 : ℝ → ℝ) (x : ℝ) : Prop where
  d0 : HasDerivAt W0 (W1 x) x
  d1 : HasDerivAt W1 (W2 x) x

section pt

variable (S : Shrinker) {U0 U1 U2 U3 U4 : ℝ → ℝ} {x : ℝ}

theorem d_al (h0 : HasDerivAt U0 (U1 x) x) :
    HasDerivAt (fun y => al (S.k y) (U0 y)) (al1 (S.k x) (S.m x) (U0 x) (U1 x)) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub ((GraphOp.Fr.hasDerivAt_k S x).mul h0)
  unfold al al1; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem d_al1 (h0 : HasDerivAt U0 (U1 x) x) (h1 : HasDerivAt U1 (U2 x) x) :
    HasDerivAt (fun y => al1 (S.k y) (S.m y) (U0 y) (U1 y)) (al2 (S.k x) (S.m x) (S.p x) (U0 x) (U1 x) (U2 x)) x := by
  have h := (((GraphOp.Fr.hasDerivAt_m S x).mul h0).add ((GraphOp.Fr.hasDerivAt_k S x).mul h1)).neg
  unfold al1 al2; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem d_Qj (h0 : HasDerivAt U0 (U1 x) x) (h1 : HasDerivAt U1 (U2 x) x) :
    HasDerivAt (fun y => Qj (S.k y) (S.m y) (U0 y) (U1 y)) (Qj1 (S.k x) (S.m x) (S.p x) (U0 x) (U1 x) (U2 x)) x := by
  have h := ((GraphOp.Fr.hasDerivAt_m S x).mul h0).add ((GraphOp.Fr.hasDerivAt_k S x).mul h1)
  unfold Qj Qj1; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem d_Qj1 (h0 : HasDerivAt U0 (U1 x) x) (h1 : HasDerivAt U1 (U2 x) x) (h2 : HasDerivAt U2 (U3 x) x) :
    HasDerivAt (fun y => Qj1 (S.k y) (S.m y) (S.p y) (U0 y) (U1 y) (U2 y))
      (Qj2 (S.k x) (S.m x) (S.p x) (S.q x) (U0 x) (U1 x) (U2 x) (U3 x)) x := by
  have h := ((((GraphOp.Fr.hasDerivAt_p S x).div_const 4).mul h0).add
    (((GraphOp.Fr.hasDerivAt_m S x).const_mul 2).mul h1)).add ((GraphOp.Fr.hasDerivAt_k S x).mul h2)
  unfold Qj1 Qj2; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem d_EJ (h0 : HasDerivAt U0 (U1 x) x) (h1 : HasDerivAt U1 (U2 x) x) :
    HasDerivAt (fun y => EJ (S.k y) (U0 y) (U1 y)) (2 * aE (S.k x) (S.m x) (U0 x) (U1 x) (U2 x)) x := by
  have h := ((d_al S h0).pow 2).add (h1.pow 2)
  unfold EJ aE; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem d_aE (h0 : HasDerivAt U0 (U1 x) x) (h1 : HasDerivAt U1 (U2 x) x) (h2 : HasDerivAt U2 (U3 x) x) :
    HasDerivAt (fun y => aE (S.k y) (S.m y) (U0 y) (U1 y) (U2 y))
      (aE1 (S.k x) (S.m x) (S.p x) (U0 x) (U1 x) (U2 x) (U3 x)) x := by
  have h := ((d_al S h0).mul (d_al1 S h0 h1)).add (h1.mul h2)
  unfold aE aE1; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem d_sJ (hal : al (S.k x) (U0 x) ≠ 0) (h0 : HasDerivAt U0 (U1 x) x) (h1 : HasDerivAt U1 (U2 x) x) :
    HasDerivAt (fun y => sJ (S.k y) (U0 y) (U1 y)) (J1 (S.k x) (S.m x) (U0 x) (U1 x) (U2 x)) x := by
  have hs := (sJ_pos (U1 := U1 x) hal).ne'
  have hE : EJ (S.k x) (U0 x) (U1 x) ≠ 0 := by rw [← sJ_sq]; positivity
  have h : HasDerivAt (fun y => sJ (S.k y) (U0 y) (U1 y))
      (2 * aE (S.k x) (S.m x) (U0 x) (U1 x) (U2 x) / (2 * sJ (S.k x) (U0 x) (U1 x))) x :=
    (d_EJ S h0 h1).sqrt hE
  refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem d_kapN (hU : UJet U0 U1 U2 U3 U4 x) :
    HasDerivAt (fun y => kapN (S.k y) (S.m y) (U0 y) (U1 y) (U2 y))
      (kapN1 (S.k x) (S.m x) (S.p x) (U0 x) (U1 x) (U2 x) (U3 x)) x := by
  have h := (((d_al S hU.d0).mul hU.d2).add ((GraphOp.Fr.hasDerivAt_k S x).mul (d_EJ S hU.d0 hU.d1))).add
    (hU.d1.mul (d_Qj S hU.d0 hU.d1))
  unfold kapN kapN1; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem d_kapN1 (hU : UJet U0 U1 U2 U3 U4 x) :
    HasDerivAt (fun y => kapN1 (S.k y) (S.m y) (S.p y) (U0 y) (U1 y) (U2 y) (U3 y))
      (kapN2 (S.k x) (S.m x) (S.p x) (S.q x) (U0 x) (U1 x) (U2 x) (U3 x) (U4 x)) x := by
  have h := ((((((d_al1 S hU.d0 hU.d1).mul hU.d2).add ((d_al S hU.d0).mul hU.d3)).add
    ((GraphOp.Fr.hasDerivAt_m S x).mul (d_EJ S hU.d0 hU.d1))).add
    (((GraphOp.Fr.hasDerivAt_k S x).const_mul 2).mul (d_aE S hU.d0 hU.d1 hU.d2))).add
    (hU.d2.mul (d_Qj S hU.d0 hU.d1))).add (hU.d1.mul (d_Qj1 S hU.d0 hU.d1 hU.d2))
  unfold kapN1 kapN2; refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem d_J1 (hal : al (S.k x) (U0 x) ≠ 0) (hU : UJet U0 U1 U2 U3 U4 x) :
    HasDerivAt (fun y => J1 (S.k y) (S.m y) (U0 y) (U1 y) (U2 y))
      (Jd2 (S.k x) (S.m x) (S.p x) (U0 x) (U1 x) (U2 x) (U3 x)) x := by
  have hs := (sJ_pos (U1 := U1 x) hal).ne'
  have h := (d_aE S hU.d0 hU.d1 hU.d2).div (d_sJ S hal hU.d0 hU.d1) hs
  unfold Jd2
  refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem d_kap (hal : al (S.k x) (U0 x) ≠ 0) (hU : UJet U0 U1 U2 U3 U4 x) :
    HasDerivAt (fun y => kap (S.k y) (S.m y) (U0 y) (U1 y) (U2 y))
      (kap1 (S.k x) (S.m x) (S.p x) (U0 x) (U1 x) (U2 x) (U3 x)) x := by
  have hs := (sJ_pos (U1 := U1 x) hal).ne'
  have h := (d_kapN S hU).div ((d_sJ S hal hU.d0 hU.d1).pow 3) (pow_ne_zero 3 hs)
  have e : (fun y => kap (S.k y) (S.m y) (U0 y) (U1 y) (U2 y))
      = fun y => kapN (S.k y) (S.m y) (U0 y) (U1 y) (U2 y) / sJ (S.k y) (U0 y) (U1 y) ^ 3 := by
    funext y; exact kap_eq _ _ _ _ _
  rw [e]; unfold kap1
  refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem d_kap1 (hal : al (S.k x) (U0 x) ≠ 0) (hU : UJet U0 U1 U2 U3 U4 x) :
    HasDerivAt (fun y => kap1 (S.k y) (S.m y) (S.p y) (U0 y) (U1 y) (U2 y) (U3 y))
      (kap2 (S.k x) (S.m x) (S.p x) (S.q x) (U0 x) (U1 x) (U2 x) (U3 x) (U4 x)) x := by
  have hs := (sJ_pos (U1 := U1 x) hal).ne'
  have hsJ := d_sJ S hal hU.d0 hU.d1
  have h := ((d_kapN1 S hU).div (hsJ.pow 3) (pow_ne_zero 3 hs)).sub
    ((((d_kapN S hU).const_mul 3).mul (d_J1 S hal hU)).div (hsJ.pow 4) (pow_ne_zero 4 hs))
  unfold kap1 kap2
  refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem d_G (hal : al (S.k x) (U0 x) ≠ 0) (hU : UJet U0 U1 U2 U3 U4 x) :
    HasDerivAt (fun y => Gj (S.k y) (S.m y) (S.p y) (U0 y) (U1 y) (U2 y) (U3 y))
      (G1j (S.k x) (S.m x) (S.p x) (S.q x) (U0 x) (U1 x) (U2 x) (U3 x) (U4 x)) x := by
  have hs := (sJ_pos (U1 := U1 x) hal).ne'
  have h := (d_kap1 S hal hU).div (d_sJ S hal hU.d0 hU.d1) hs
  unfold Gj G1j
  refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

/-! ### The `Φ`-chain (weight `ρX₀/al`) -/

variable {X0 X1 X2 W0 W1 W2 : ℝ → ℝ}

theorem d_Phi (hal : al (S.k x) (U0 x) ≠ 0) (h0 : HasDerivAt U0 (U1 x) x) (hX0 : HasDerivAt X0 (X1 x) x) :
    HasDerivAt (fun y => Phi (S.k y) (X0 y) (U0 y))
      (Phi1 (dphi x) (S.k x) (S.m x) (X0 x) (X1 x) (U0 x) (U1 x) + dphi x * Phi (S.k x) (X0 x) (U0 x)) x := by
  have h := hX0.div (d_al S h0) hal
  unfold Phi Phi1
  refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

theorem d_Phi1 (hal : al (S.k x) (U0 x) ≠ 0) (h0 : HasDerivAt U0 (U1 x) x) (h1 : HasDerivAt U1 (U2 x) x)
    (hX0 : HasDerivAt X0 (X1 x) x) (hX1 : HasDerivAt X1 (X2 x) x) :
    HasDerivAt (fun y => Phi1 (dphi y) (S.k y) (S.m y) (X0 y) (X1 y) (U0 y) (U1 y))
      (Phi2 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (X0 x) (X1 x) (X2 x) (U0 x) (U1 x) (U2 x)
        + dphi x * Phi1 (dphi x) (S.k x) (S.m x) (X0 x) (X1 x) (U0 x) (U1 x)) x := by
  have hd : HasDerivAt dphi (dphi2 x) x := (EI.rho_wJet2 (x - 1) (x + 1)).p1.d x ⟨by linarith, by linarith⟩
  have hA := d_al S h0
  have h := (((hd.mul hX0).neg.add hX1).div hA hal).sub ((hX0.mul (d_al1 S h0 h1)).div (hA.pow 2) (pow_ne_zero 2 hal))
  unfold Phi1 Phi2 Phi1
  refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

/-- `F = ρX₀W₀/al`: `F′ = ρ(Phi1·W₀ + Phi·W₁)`. -/
theorem d_F (hal : al (S.k x) (U0 x) ≠ 0) (h0 : HasDerivAt U0 (U1 x) x) (hX0 : HasDerivAt X0 (X1 x) x)
    (hW : HasDerivAt W0 (W1 x) x) :
    HasDerivAt (fun y => rho y * X0 y * W0 y / al (S.k y) (U0 y))
      (rho x * (Phi1 (dphi x) (S.k x) (S.m x) (X0 x) (X1 x) (U0 x) (U1 x) * W0 x
        + Phi (S.k x) (X0 x) (U0 x) * W1 x)) x := by
  have h := (((EI.hasDerivAt_rho x).mul hX0).mul hW).div (d_al S h0) hal
  unfold Phi Phi1
  refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

/-- `F′/ρ` along `x`. -/
def F1n (k' m' X0' X1' f1 U0' U1' W0' W1' : ℝ) : ℝ := Phi1 f1 k' m' X0' X1' U0' U1' * W0' + Phi k' X0' U0' * W1'

/-- `H = F′/J = ρ F1n/J`: `H′ = ρ·Hd`. -/
theorem d_H (hal : al (S.k x) (U0 x) ≠ 0) (h0 : HasDerivAt U0 (U1 x) x) (h1 : HasDerivAt U1 (U2 x) x)
    (hX0 : HasDerivAt X0 (X1 x) x) (hX1 : HasDerivAt X1 (X2 x) x) (hW : WJ2 W0 W1 W2 x) :
    HasDerivAt (fun y => rho y * F1n (S.k y) (S.m y) (X0 y) (X1 y) (dphi y) (U0 y) (U1 y) (W0 y) (W1 y)
        / sJ (S.k y) (U0 y) (U1 y))
      (rho x * Hd (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) (X0 x) (X1 x) (X2 x) (U0 x) (U1 x) (U2 x)
        (W0 x) (W1 x) (W2 x)) x := by
  have hs := (sJ_pos (U1 := U1 x) hal).ne'
  have hF := ((d_Phi1 S hal h0 h1 hX0 hX1).mul hW.d0).add ((d_Phi S hal h0 hX0).mul hW.d1)
  have h := ((EI.hasDerivAt_rho x).mul hF).div (d_sJ S hal h0 h1) hs
  unfold F1n
  unfold Hd HdC0 HdC1 HdC2
  refine h.congr_deriv ?_; (try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, J1, aE,
    Nat.cast_ofNat]) <;> first | ring1 | (field_simp; ring1) | field_simp

end pt

/-- info: 'CWFlow.Hairclip.E02S.NlJ.d_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms d_H

/-- info: 'CWFlow.Hairclip.E02S.NlJ.d_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms d_G

end CWFlow.Hairclip.E02S.NlJ
