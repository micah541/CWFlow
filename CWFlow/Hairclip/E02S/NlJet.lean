import CWFlow.Hairclip.E02S.E0TDefs

/-!
# WP20R, E0_nl unit N4 (jet level): the pointwise identity `−H′κ = ρ T_c^X/ρ`

`step3nl_v4c/v4bcert/tc_weighted.py` (1): `T_c^X = −[Φ J⁻¹ w″ + B₁ w′ + B₀ w] κ` with `Φ = ρX/al`,
`B₁ = (ΦJ⁻¹)_x + Φ_x J⁻¹`, `B₀ = (Φ_x J⁻¹)_x`, i.e. `T_c^X = −H′κ` with `F = Φw`, `H = F′/J`.
Here all quantities are jets at one point, `ρ` factored out (`ρ′ = −φ′ρ`):

* `Phi = X/al`, `Phi1 = Φ′/ρ`, `Phi2 = Φ″/ρ` (with `al′ = −(mU₀ + kU₁)`, `al″ = −(pU₀/4 + 2mU₁ + kU₂)`),
* `F1 = F′/ρ`, `F2 = F″/ρ`, `J1 = J′ = (al al′ + U₁U₂)/J`, `Hd = H′/ρ = (F2 J − F1 J1)/J²`,
* `kap = (al U₂ + kJ² + U₁(mU₀ + kU₁))/J³`.

The generated coefficients `TcC0, TcC1` (`E0TDefs.lean`) equal `−HdCⱼ·kap` as rational functions of `J`
(`WP20R/tools/size_probe.py`: numerator 0); `TcC2` needs `J⁴ = (J²)²` once.
-/

noncomputable section

namespace CWFlow.Hairclip.E02S.NlJ

/-- `al = 1 − kU₀`. -/
def al (k U0 : ℝ) : ℝ := 1 - k * U0
/-- `al′`. -/
def al1 (k m U0 U1 : ℝ) : ℝ := -(m * U0 + k * U1)
/-- `al″`. -/
def al2 (k m p U0 U1 U2 : ℝ) : ℝ := -(p / 4 * U0 + 2 * m * U1 + k * U2)
/-- `J² = al² + U₁²`. -/
def EJ (k U0 U1 : ℝ) : ℝ := al k U0 ^ 2 + U1 ^ 2
/-- `J`. -/
def sJ (k U0 U1 : ℝ) : ℝ := Real.sqrt (EJ k U0 U1)
/-- `J′`. -/
def J1 (k m U0 U1 U2 : ℝ) : ℝ := (al k U0 * al1 k m U0 U1 + U1 * U2) / sJ k U0 U1
/-- `Φ/ρ`. -/
def Phi (k X U0 : ℝ) : ℝ := X / al k U0
/-- `Φ′/ρ`. -/
def Phi1 (f1 k m X X1 U0 U1 : ℝ) : ℝ :=
  (-(f1 * X) + X1) / al k U0 - X * al1 k m U0 U1 / al k U0 ^ 2
/-- `Φ″/ρ`. -/
def Phi2 (f1 f2 k m p X X1 X2 U0 U1 U2 : ℝ) : ℝ :=
  ((-(f2 * X) - f1 * X1 + X2) / al k U0 - (-(f1 * X) + X1) * al1 k m U0 U1 / al k U0 ^ 2
      - (X1 * al1 k m U0 U1 + X * al2 k m p U0 U1 U2) / al k U0 ^ 2
      + 2 * X * al1 k m U0 U1 ^ 2 / al k U0 ^ 3)
    - f1 * Phi1 f1 k m X X1 U0 U1
/-- `κ` at the jet. -/
def kap (k m U0 U1 U2 : ℝ) : ℝ :=
  (al k U0 * U2 + k * EJ k U0 U1 + U1 * (m * U0 + k * U1)) / sJ k U0 U1 ^ 3

/-- coefficient of `W₀` in `H′/ρ`. -/
def HdC0 (f1 f2 k m p X X1 X2 U0 U1 U2 : ℝ) : ℝ :=
  (Phi2 f1 f2 k m p X X1 X2 U0 U1 U2 * sJ k U0 U1 - Phi1 f1 k m X X1 U0 U1 * J1 k m U0 U1 U2) / sJ k U0 U1 ^ 2
/-- coefficient of `W₁` in `H′/ρ`. -/
def HdC1 (f1 k m X X1 U0 U1 U2 : ℝ) : ℝ :=
  (2 * Phi1 f1 k m X X1 U0 U1 * sJ k U0 U1 - Phi k X U0 * J1 k m U0 U1 U2) / sJ k U0 U1 ^ 2
/-- coefficient of `W₂` in `H′/ρ`. -/
def HdC2 (k X U0 U1 : ℝ) : ℝ := Phi k X U0 * sJ k U0 U1 / sJ k U0 U1 ^ 2

/-- `H′/ρ` at the jets. -/
def Hd (f1 f2 k m p X X1 X2 U0 U1 U2 W0 W1 W2 : ℝ) : ℝ :=
  HdC0 f1 f2 k m p X X1 X2 U0 U1 U2 * W0 + HdC1 f1 k m X X1 U0 U1 U2 * W1 + HdC2 k X U0 U1 * W2

theorem sJ_eq (k U0 U1 : ℝ) : sJ k U0 U1 = Real.sqrt (U1 ^ 2 + (1 + -1 * U0 * k) ^ 2) := by
  unfold sJ EJ al; congr 1; ring

theorem sJ_pos {k U0 U1 : ℝ} (hal : al k U0 ≠ 0) : 0 < sJ k U0 U1 := by
  unfold sJ EJ; apply Real.sqrt_pos.2; positivity

theorem sJ_sq (k U0 U1 : ℝ) : sJ k U0 U1 ^ 2 = EJ k U0 U1 := by
  unfold sJ EJ; rw [Real.sq_sqrt (by positivity)]

/-- The coefficient identities with `al = a`, `J = s` as free atoms (`a ≠ 0`, `s ≠ 0`); `TcC2` also uses `s⁴ = E²`. -/
theorem tc0_jet (f1 f2 k m p X X1 X2 U0 U1 U2 : ℝ) (hal : al k U0 ≠ 0) :
    -(HdC0 f1 f2 k m p X X1 X2 U0 U1 U2 * kap k m U0 U1 U2) = TcC0 f1 f2 k m p X X1 X2 U0 U1 U2 := by
  have hs := (sJ_pos (U1 := U1) hal).ne'
  unfold TcC0
  rw [← sJ_eq]
  unfold HdC0 kap Phi2 Phi1 J1 al1 al2 EJ
  have ha : (1 + -1 * U0 * k) = al k U0 := by unfold al; ring
  rw [ha]
  generalize al k U0 = a at hal ⊢
  generalize sJ k U0 U1 = s at hs ⊢
  field_simp
  ring

theorem tc1_jet (f1 k m p X X1 X2 U0 U1 U2 f2 : ℝ) (hal : al k U0 ≠ 0) :
    -(HdC1 f1 k m X X1 U0 U1 U2 * kap k m U0 U1 U2) = TcC1 f1 f2 k m p X X1 X2 U0 U1 U2 := by
  have hs := (sJ_pos (U1 := U1) hal).ne'
  unfold TcC1
  rw [← sJ_eq]
  unfold HdC1 kap Phi Phi1 J1 al1 EJ
  have ha : (1 + -1 * U0 * k) = al k U0 := by unfold al; ring
  rw [ha]
  generalize al k U0 = a at hal ⊢
  generalize sJ k U0 U1 = s at hs ⊢
  field_simp
  ring

theorem tc2_jet (f1 f2 k m p X X1 X2 U0 U1 U2 : ℝ) (hal : al k U0 ≠ 0) :
    -(HdC2 k X U0 U1 * kap k m U0 U1 U2) = TcC2 f1 f2 k m p X X1 X2 U0 U1 U2 := by
  have hs := (sJ_pos (U1 := U1) hal).ne'
  have h4 : sJ k U0 U1 ^ 4 = (U1 ^ 2 + al k U0 ^ 2) ^ 2 := by
    rw [show sJ k U0 U1 ^ 4 = (sJ k U0 U1 ^ 2) ^ 2 by ring, sJ_sq]; unfold EJ; ring
  have e : -(HdC2 k X U0 U1 * kap k m U0 U1 U2)
      = -(X * (al k U0 * U2 + k * EJ k U0 U1 + U1 * (m * U0 + k * U1))) / (al k U0 * sJ k U0 U1 ^ 4) := by
    unfold HdC2 kap Phi; field_simp
  rw [e, h4]
  unfold TcC2 EJ
  have ha : (1 + -1 * U0 * k) = al k U0 := by unfold al; ring
  rw [ha]
  have hE : (U1 ^ 2 + al k U0 ^ 2) ≠ 0 := by positivity
  generalize al k U0 = a at hal hE ⊢
  field_simp
  ring

/-- **N4 (jets).** `−(H′/ρ)·κ = T_c^X/ρ` (`tc_weighted.py` (1), `TcC0 W₀ + TcC1 W₁ + TcC2 W₂`). -/
theorem tc_jet (f1 f2 k m p X X1 X2 U0 U1 U2 W0 W1 W2 : ℝ) (hal : al k U0 ≠ 0) :
    -(Hd f1 f2 k m p X X1 X2 U0 U1 U2 W0 W1 W2 * kap k m U0 U1 U2)
      = TcC0 f1 f2 k m p X X1 X2 U0 U1 U2 * W0 + TcC1 f1 f2 k m p X X1 X2 U0 U1 U2 * W1
        + TcC2 f1 f2 k m p X X1 X2 U0 U1 U2 * W2 := by
  rw [← tc0_jet f1 f2 k m p X X1 X2 U0 U1 U2 hal, ← tc1_jet f1 k m p X X1 X2 U0 U1 U2 f2 hal,
    ← tc2_jet f1 f2 k m p X X1 X2 U0 U1 U2 hal]
  unfold Hd; ring

/-- info: 'CWFlow.Hairclip.E02S.NlJ.tc_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tc_jet

end CWFlow.Hairclip.E02S.NlJ
