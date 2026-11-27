import CWFlow.Hairclip.EIS.Const

/-!
# WP-21-S: the right sides `I₀, L₀, I₂, L₂` of the `E_I` lemma as real expressions

`ei_lemma_v4c_v44.tex:85–119` (`ei` below), transcribed term by term from the verifier function `_ei_v4` and the list
`L_list` of `s1spec/step3nl_v4c/verifier/rhs_iv.py` (sha256 `725faa16…`; lines `:118–232` and `:100–117`). Each
definition cites the code line it mirrors. Conventions:

* `al = |α|` (the verifier's `al ≥ 0`);
* `N : EINorms` are the state norms (`A, W₁, B, W₃, D₄, V₀ … V₄`), `P : EISup` the base sups (below);
* `F(X) = max(X^{ZA}, X^{ZB})` (`TF`, sup over `[16.25, 60]`), `G(X) = max(F(X), X^{IR})` (`TG`, over `[10.25, 60]`),
  `X^{IR}` (`Ti`) (`rhs_iv.py:122–125`);
* exact rationals where the code has exact constants (`two`, `three`, `z35_96 = 35/96`, `z35_48 = 35/48`,
  `s1v32 = S1V/32`, `s1v54 = S1V/54.75`); every other constant is a field of `EIC`.

The verifier uses `two_PSI1` (an outward value of `2·PSI1`) wherever the text has `2Ψ₁`; so does this file.
-/

noncomputable section

namespace CWFlow.Hairclip.EIS

/-- The base sups of the state (`ei:42`; tier 1, see `Hyp.lean` `SupHyp` for their meaning):
`S0r, S1r, S2r` (sups of `|w|, |w′|, |w″|` on IR), `sI1r, sI2r` (of `|v|, |v′|` on `[16.25, 34.25]`),
`sw16 ≥ |w(16.25)|`, `S0s` (of `|w|` on `[16.25, 34.25]`), `supv2` (of `|v″|` on `[16.25, 34.25]`),
`Sall34` (of `|w|` on `[0, 34.25]`). -/
structure EISup where
  S0r : ℝ
  S1r : ℝ
  S2r : ℝ
  sI1r : ℝ
  sI2r : ℝ
  sw16 : ℝ
  S0s : ℝ
  supv2 : ℝ
  Sall34 : ℝ

variable (C : EIC) (al : ℝ) (N : EINorms) (P : EISup)

/-! ### Derived sups from the base sups (`rhs_iv.py:130–139`) -/

/-- `s_Z = max(s_{I2}, S^V_1/32)` (`sup_{Z1}|g′|`). -/
def sZ : ℝ := max P.sI2r (C.S1V / 32)
/-- `s_OR = S^V_1/54.75 + (35/48)S^V_0` (`sup_OR |v′|`). -/
def sOR : ℝ := C.S1V / 54.75 + 35 / 48 * C.S0V
/-- `s_{g1} = max(s_Z, S_{2r})` (`sup_{[10.25,60]}|g′|`). -/
def sg1 : ℝ := max (sZ C P) P.S2r
/-- `s_G = max(s_Z, s_OR, S_{2r} + (35/96)S_{1r})` (`sup_{[10.25,60]}|v′|`). -/
def sG : ℝ := max (max (sZ C P) (sOR C)) (P.S2r + 35 / 96 * P.S1r)
/-- `S_{1z} = (2K_{W,IR}V₁V₂)^{1/2} + (35/96)S_{1r}` (`sup_IR|ζg′|`; code `gm(V1, twoKWIR·V2)`). -/
def S1z : ℝ := Real.sqrt (N.V1 * (2 * C.KWIR * N.V2)) + 35 / 96 * P.S1r
/-- `S_{2z} = (2K_{W,IR}V₂V₃)^{1/2} + 2(35/96)S_{2r} + Z_{2i}S_{1r}` (`sup_IR|ζg″|`). -/
def S2z : ℝ := Real.sqrt (N.V2 * (2 * C.KWIR * N.V3)) + 2 * (35 / 96) * P.S2r + C.Z2i * P.S1r
/-- `𝒟_V = V₄ + 2Ψ₁V₃ + Ψ₂V₂` (`rhs_iv.py:142`, with `two_PSI1`). -/
def DV : ℝ := N.V4 + C.two_PSI1 * N.V3 + C.PSI2 * N.V2

/-! ### Coefficient sups (`rhs_iv.py:144–146`) -/

/-- `c̄ = c^G`. -/
def cbar : ℝ := max (max C.ZA_c C.ZB_c) C.IR_c
/-- `C₁ = c_a^G + c_b^G s_{g1}`. -/
def C1 : ℝ := max (max C.ZA_c_a C.ZB_c_a) C.IR_c_a + max (max C.ZA_c_b C.ZB_c_b) C.IR_c_b * sg1 C P
/-- `R_Q` (`ei:110`; `rhs_iv.py:145`). -/
def RQ : ℝ :=
  C.IR_c * (C.k4_1 * N.D4 + C.k4_2 * N.W3 + C.k4_3 * N.B + C.k4_4 * N.W1)
    + (C.IR_c_a + C.IR_c_b * P.S2r) * (C.k3_1 * N.W3 + C.k3_2 * N.B + C.k3_3 * N.W1)
/-- `C_{0W} = C_{0P}S_{all34} + C_{0Hb}V₀` (`rhs_iv.py:146`). -/
def C0W : ℝ := C.C0P * P.Sall34 + C.C0Hb * N.V0

/-! ### Modulation bounds (`ei:85–90`; `rhs_iv.py:147–157`) -/

/-- `F_n(α) = F_{N0}|α| + F_{N1}α² + C₃|α|³` (`rhs_iv.py:98`, `Fn_gen`). -/
def Fn : ℝ := C.FN0 * al + C.FN1 * al ^ 2 + C.C3 * al ^ 3
/-- `F_{nW}(α)` (level 0). -/
def FnW : ℝ := C.FNW0 * al + C.FNW1 * al ^ 2 + C.FNW2 * al ^ 3
/-- `F^{(2)}_{nW}(α)` (level 2). -/
def FnWd : ℝ := C.FNWd0 * al + C.FNWd1 * al ^ 2 + C.FNWd2 * al ^ 3
/-- `Q = (A + W₁ + B)²`. -/
def Qs : ℝ := (N.A + N.W1 + N.B) ^ 2
/-- `AB_s` (U-3 strip state form). -/
def ABs : ℝ := (C.SF_ab_0 + C.SF_ab_al * al) * P.S0s + C.SF_ab_1 * P.sI1r + C.SF_ab_2 * P.sI2r + C.SF_ab_3 * P.supv2
/-- `BT_s`. -/
def BTs : ℝ :=
  (C.SF_beta_0 + C.SF_beta_al * al) * P.S0s + C.SF_beta_1 * P.sI1r + C.SF_beta_2 * P.sI2r + C.SF_beta_3 * P.supv2
/-- `AB_x = (C_{AB0} + C_{AB0}^{dlead} + M_{AB}|α|)A + Q_{AB}Q + AB_s`. -/
def ABx : ℝ := (C.CAB0 + C.CAB0_dlead + C.MAB * al) * N.A + C.QAB * Qs N + ABs C al P
/-- `BT_x = (β₀ + β₀^{dlead} + β₁|α|)A + Q_BQ + BT_s`. -/
def BTx : ℝ := (C.BETA0 + C.BETA0_dlead + C.BETA1 * al) * N.A + C.QB * Qs N + BTs C al P
/-- `AB_c = Φ_{AB}F_n(α)`. -/
def ABc : ℝ := C.PHIAB * Fn C al
/-- `BT_c = β_F F_n(α)`. -/
def BTc : ℝ := C.BETAF * Fn C al
/-- `AB = AB_x + AB_c` (`≥ |(a, b)|`). -/
def AB : ℝ := ABx C al N P + ABc C al
/-- `np₃ = N_{P3} + 2|α|N_{H2}`. -/
def np3 : ℝ := C.NP3 + 2 * al * C.NH2
/-- `E_{At} = E_{A0}^G V₀ + r_{Wρ}E_{A1}^{IR}A + h_{EA1}s_{w16} + H_{EA1}V₀`. -/
def EAt : ℝ := max (max C.ZA_EA0 C.ZB_EA0) C.IR_EA0 * N.V0 + C.RWR * C.IR_EA1 * N.A + C.hEA1 * P.sw16 + C.HEA1 * N.V0

/-! ### Level 0 (`ei:100–104`; `rhs_iv.py:158–168`) -/

/-- **`I₀`** (`rhs_iv.py:158–168`). -/
def I0 : ℝ :=
  C.AF * N.W1 ^ 2 + C.BF * N.B ^ 2
  + cbar C * N.V2 ^ 2 + (C1 C P + C.two_PSI1 * cbar C) * (N.V1 * N.V2)
  + (C.PSI1 * C1 C P + C.PSI2 * cbar C) * (N.V0 * N.V2)
  + N.V0 * RQ C N P
  + (N.V1 + C.KAP_Z1 * N.V0) * (max C.ZA_d010 C.ZB_d010 * N.V2 + max C.ZA_d100 C.ZB_d100 * N.V1
      + max C.ZA_A1 C.ZB_A1 * N.V0 + max C.ZA_d200 C.ZB_d200 * sZ C P * N.V1
      + max C.ZA_d110 C.ZB_d110 * sZ C P * N.V2 + max C.ZA_d300 C.ZB_d300 * sZ C P ^ 2 * N.V1
      + C.hA0 * P.sw16 + C.HA0 * N.V0)
  + (N.V1 + C.KAP_IR * N.V0) * C.RWR * (C.IR_d010 * N.W3 + C.IR_d100 * N.B + C.IR_A1 * N.W1 + C.IR_A0 * N.A
      + C.IR_d200 * P.S2r * N.B + C.IR_d110 * P.S2r * N.W3 + C.IR_d300 * P.S2r ^ 2 * N.B)
  + N.V0 * C0W C N P
  + AB C al N P * C.T0 * N.V0 ^ 2 + AB C al N P * C.TC0 * C.QUF * N.W1 ^ 2 + ABx C al N P * al * C.NAB * N.V0
  + BTx C al N P * np3 C al * N.V0 + ABx C al N P * C.NP12 * N.V0
  + AB C al N P * (max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 * (N.V0 * N.V1)
      + max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 * N.V0 ^ 2)
  + AB C al N P * N.V0 * EAt C N P

/-- **`L₀`** (`ei:104`; `L_list`, `rhs_iv.py:104–117`, the `V1`, `V0` entries divided by `μ`). -/
def L0 : ℝ :=
  FnW C al * (N.V1 + C.KAP * N.V0) + ABc C al * al * C.NAB * N.V0 + BTc C al * np3 C al * N.V0
    + ABc C al * C.NP12 * N.V0

/-! ### Level 2 (`ei:105–118`; `rhs_iv.py:170–192`) -/

/-- **`Σ_Z`** (`ei:112–114`; code `NZ`, `rhs_iv.py:170–174`). -/
def SigmaZ : ℝ :=
  max C.ZA_d010 C.ZB_d010 * N.V3 + (max C.ZA_d010_a C.ZB_d010_a + max C.ZA_d100 C.ZB_d100) * N.V2
  + max C.ZA_d010_b C.ZB_d010_b * sZ C P * N.V2 + max C.ZA_d100_a C.ZB_d100_a * N.V1
  + max C.ZA_d100_b C.ZB_d100_b * sZ C P * N.V1
  + 2 * max C.ZA_d200 C.ZB_d200 * sZ C P * N.V2 + max C.ZA_d200_a C.ZB_d200_a * sZ C P * N.V1
  + max C.ZA_d200_b C.ZB_d200_b * sZ C P ^ 2 * N.V1
  + max C.ZA_d110 C.ZB_d110 * sG C P * (3 * N.V3 + C.PSI1 * N.V2) + max C.ZA_d110 C.ZB_d110 * sZ C P * N.V3
  + max C.ZA_d110_a C.ZB_d110_a * sZ C P * N.V2 + max C.ZA_d110_b C.ZB_d110_b * sZ C P ^ 2 * N.V2
  + 3 * max C.ZA_d300 C.ZB_d300 * sZ C P ^ 2 * N.V2 + max C.ZA_d300_a C.ZB_d300_a * sZ C P ^ 2 * N.V1
  + max C.ZA_d300_b C.ZB_d300_b * sZ C P ^ 3 * N.V1
  + max C.ZA_A1 C.ZB_A1 * N.V1 + max C.ZA_B1 C.ZB_B1 * N.V0 + C.hB0 * P.sw16 + C.HB0 * N.V0

/-- **`R₅`** (`ei:115–117`; `rhs_iv.py:175–179`). -/
def R5 : ℝ :=
  C.IR_d010 * N.D4 + (C.IR_d010_a + C.IR_d100) * N.W3 + C.IR_d010_b * P.S2r * N.W3 + C.IR_d100_a * N.B
  + C.IR_d100_b * P.S2r * N.B
  + 2 * C.IR_d200 * P.S2r * N.W3 + C.IR_d200_a * P.S2r * N.B + C.IR_d200_b * P.S2r ^ 2 * N.B
  + C.IR_d110 * (S1z C N P * N.D4 + S2z C N P * N.W3) + C.IR_d110_a * P.S2r * N.W3
  + C.IR_d110_b * P.S2r ^ 2 * N.W3
  + 3 * C.IR_d300 * P.S2r ^ 2 * N.W3 + C.IR_d300_a * P.S2r ^ 2 * N.B + C.IR_d300_b * P.S2r ^ 3 * N.B
  + C.IR_A1 * N.B + C.IR_B1 * N.W1 + C.IR_B0 * N.A

/-- **`I₂`** (`ei:105–107`; `rhs_iv.py:180–192`). -/
def I2 : ℝ :=
  C.E1 * (N.V1 * N.V2) + C.E0 * (N.V0 * N.V2)
  + (C.CF0 * N.D4 + C.CF1 * N.W3 + C.CF2 * N.B + C.CF3 * N.W1) * DV C N
  + cbar C * N.V4 * DV C N + C1 C P * N.V3 * DV C N
  + RQ C N P * DV C N
  + SigmaZ C N P * DV C N
  + C.RWR * R5 C N P * DV C N
  + C0W C N P * DV C N
  + AB C al N P * (C.T2 * N.V2 ^ 2 + 2 * C.Q2B * (N.V1 * N.V2) + C.Q2B * N.V0 * (N.V3 + C.PSI1 * N.V2))
  + AB C al N P * C.TC2 * C.QUF * N.W1 * DV C N + ABx C al N P * al * C.NAB * DV C N
  + BTx C al N P * np3 C al * DV C N + ABx C al N P * C.NP12 * DV C N
  + AB C al N P * (max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 * N.V1 + max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 * N.V0)
      * DV C N
  + AB C al N P * EAt C N P * DV C N

/-- **`L₂`** (`ei:108`; `L_list`, `rhs_iv.py:104–117`, the `V4, V3, V2` entries divided by `μ ε_I`: coefficient
`c2·(V₄ + two_PSI1·V₃ + PSI2·V₂) = c2·𝒟_V`). -/
def L2 : ℝ :=
  (FnWd C al + ABc C al * al * C.NAB + BTc C al * np3 C al + ABc C al * C.NP12) * DV C N

end CWFlow.Hairclip.EIS
