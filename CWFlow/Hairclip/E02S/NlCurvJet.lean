import CWFlow.Hairclip.E02S.NlJet
import CWFlow.Hairclip.GraphOpDefs

/-!
# WP20R, E0_nl unit N2 (jet level): `F_curv = −al⁻¹ (κ′/J)′`

`step3nl_v4c/v4bcert/tc_weighted.py` (1), `WP20Q/tools/route_check.py` (1): the curvature part of the graph operator
(`GraphOp.Fcurv`, the polynomial of `graph_struct.pkl`) is `−al⁻¹ D(D(κ)/J)` with `D` the total derivative
(`k′ = m`, `m′ = p/4`, `p′ = −kq`, `U_j′ = U_{j+1}`). Here `D(κ) = kap1`, `D(kap1/J) = G1` are written as explicit
jet expressions (`kapN`, `kapN1`, `kapN2` the numerator of `κ` and its derivatives, `aE = al al′ + U₁U₂ = J J′`,
`aE1 = aE′`, `Jd2 = J″`), and `Fcurv = −G1/al` is a rational identity in the atoms `al`, `J`
(`WP20R/tools/size_probe2.py`: numerator 0).
-/

noncomputable section

namespace CWFlow.Hairclip.E02S.NlJ

/-- `Q = mU₀ + kU₁`. -/
def Qj (k m U0 U1 : ℝ) : ℝ := m * U0 + k * U1
/-- `Q′`. -/
def Qj1 (k m p U0 U1 U2 : ℝ) : ℝ := p / 4 * U0 + 2 * m * U1 + k * U2
/-- `Q″`. -/
def Qj2 (k m p q U0 U1 U2 U3 : ℝ) : ℝ := -(k * q) / 4 * U0 + 3 * p / 4 * U1 + 3 * m * U2 + k * U3
/-- `aE = al al′ + U₁U₂` (`= J J′`). -/
def aE (k m U0 U1 U2 : ℝ) : ℝ := al k U0 * al1 k m U0 U1 + U1 * U2
/-- `aE′`. -/
def aE1 (k m p U0 U1 U2 U3 : ℝ) : ℝ :=
  al1 k m U0 U1 ^ 2 + al k U0 * al2 k m p U0 U1 U2 + U2 ^ 2 + U1 * U3
/-- numerator of `κ`. -/
def kapN (k m U0 U1 U2 : ℝ) : ℝ := al k U0 * U2 + k * EJ k U0 U1 + U1 * Qj k m U0 U1
/-- `kapN′`. -/
def kapN1 (k m p U0 U1 U2 U3 : ℝ) : ℝ :=
  al1 k m U0 U1 * U2 + al k U0 * U3 + m * EJ k U0 U1 + 2 * k * aE k m U0 U1 U2 + U2 * Qj k m U0 U1
    + U1 * Qj1 k m p U0 U1 U2
/-- `kapN″`. -/
def kapN2 (k m p q U0 U1 U2 U3 U4 : ℝ) : ℝ :=
  al2 k m p U0 U1 U2 * U2 + 2 * al1 k m U0 U1 * U3 + al k U0 * U4 + p / 4 * EJ k U0 U1
    + 4 * m * aE k m U0 U1 U2 + 2 * k * aE1 k m p U0 U1 U2 U3 + U3 * Qj k m U0 U1
    + 2 * U2 * Qj1 k m p U0 U1 U2 + U1 * Qj2 k m p q U0 U1 U2 U3
/-- `J″ = aE′/J − aE J′/J²`. -/
def Jd2 (k m p U0 U1 U2 U3 : ℝ) : ℝ :=
  aE1 k m p U0 U1 U2 U3 / sJ k U0 U1 - aE k m U0 U1 U2 * J1 k m U0 U1 U2 / sJ k U0 U1 ^ 2
/-- `κ′`. -/
def kap1 (k m p U0 U1 U2 U3 : ℝ) : ℝ :=
  kapN1 k m p U0 U1 U2 U3 / sJ k U0 U1 ^ 3 - 3 * kapN k m U0 U1 U2 * J1 k m U0 U1 U2 / sJ k U0 U1 ^ 4
/-- `κ″`. -/
def kap2 (k m p q U0 U1 U2 U3 U4 : ℝ) : ℝ :=
  kapN2 k m p q U0 U1 U2 U3 U4 / sJ k U0 U1 ^ 3
    - 3 * kapN1 k m p U0 U1 U2 U3 * J1 k m U0 U1 U2 / sJ k U0 U1 ^ 4
    - 3 * (kapN1 k m p U0 U1 U2 U3 * J1 k m U0 U1 U2 + kapN k m U0 U1 U2 * Jd2 k m p U0 U1 U2 U3)
        / sJ k U0 U1 ^ 4
    + 12 * kapN k m U0 U1 U2 * J1 k m U0 U1 U2 ^ 2 / sJ k U0 U1 ^ 5
/-- `G = κ′/J`. -/
def Gj (k m p U0 U1 U2 U3 : ℝ) : ℝ := kap1 k m p U0 U1 U2 U3 / sJ k U0 U1
/-- `G′ = κ″/J − κ′J′/J²`. -/
def G1j (k m p q U0 U1 U2 U3 U4 : ℝ) : ℝ :=
  kap2 k m p q U0 U1 U2 U3 U4 / sJ k U0 U1 - kap1 k m p U0 U1 U2 U3 * J1 k m U0 U1 U2 / sJ k U0 U1 ^ 2

theorem kap_eq (k m U0 U1 U2 : ℝ) : kap k m U0 U1 U2 = kapN k m U0 U1 U2 / sJ k U0 U1 ^ 3 := by
  unfold kap kapN Qj; ring

theorem J1_eq (k m U0 U1 U2 : ℝ) : J1 k m U0 U1 U2 = aE k m U0 U1 U2 / sJ k U0 U1 := rfl

/-- **N2 (jets).** `F_curv = −G′/al` (`GraphOp.Fcurv`, `graph_struct.pkl`). -/
theorem fcurv_jet (k m p q U0 U1 U2 U3 U4 : ℝ) (hal : al k U0 ≠ 0) :
    GraphOp.Fcurv k m p q U0 U1 U2 U3 U4 = -(G1j k m p q U0 U1 U2 U3 U4 / al k U0) := by
  have hs := (sJ_pos (U1 := U1) hal).ne'
  have hJ : GraphOp.Jg k U0 U1 = sJ k U0 U1 := by unfold GraphOp.Jg sJ EJ GraphOp.alG al; rfl
  have hA : GraphOp.alG k U0 = al k U0 := rfl
  unfold GraphOp.Fcurv GraphOp.Fcore GraphOp.Jinv GraphOp.c000 GraphOp.c100 GraphOp.c010 GraphOp.c001
    GraphOp.c110 GraphOp.c200 GraphOp.c300
  rw [hJ, hA]
  unfold G1j kap2 kap1 Jd2 J1 kapN2 kapN1 kapN aE1 aE Qj Qj1 Qj2 al1 al2 EJ
  generalize al k U0 = a at hal ⊢
  generalize sJ k U0 U1 = s at hs ⊢
  field_simp
  ring

/-- info: 'CWFlow.Hairclip.E02S.NlJ.fcurv_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fcurv_jet

end CWFlow.Hairclip.E02S.NlJ
