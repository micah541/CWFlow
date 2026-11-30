import CWFlow.Hairclip.ModM.E0Aux

/-!
# Unit M (M3b): the closed numeric facts of the E0 route (gate 2, `lean_wp/UNITM_M3b/tools/gate2.py`)

Each is a `norm_num` theorem on the Lean literals of `modC`, `e02C`, `eiC` (no new literal; the composites below are
definitions from existing literals). Names = gate nodes.
-/

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

/-- `κ^A = C_{A0}(|H₂₀|‖f₁‖ + |H₂₁|‖f₂‖ + |H₂₂|‖f₃‖)` (cross term of the `a`-row `w`-part). -/
def KvA0 : ℝ := e02C.CA0 * (modC.Hm20 * modC.nfc0 + modC.Hm21 * modC.nfc1 + modC.Hm22 * modC.nf3)
/-- `κ^B` (`b`-row, `C_{B0}`). -/
def KvB0 : ℝ := e02C.CB0 * (modC.Hm20 * modC.nfc0 + modC.Hm21 * modC.nfc1 + modC.Hm22 * modC.nf3)
/-- `r′ = ‖f₃‖(R_{A2} + R_{B2})` (Cauchy–Schwarz α² remainders, RM5 F-2). -/
def rnP : ℝ := modC.nf3 * (e02C.RA2 + e02C.RB2)
/-- `c₀` of `N_route` (with the `Q_full` box excess as a constant, RM5 F-3). -/
def c0R : ℝ := modC.Qfull + e02C.N3P * modC.mI2 + e02C.HOB * (eiC.BETA0 + eiC.BETA0_dlead)
  + (e02C.DAB + eiC.CAB0_dlead) * (e02C.GABN + e02C.LOOPC) + modC.exn * modC.Ylead * e02C.N3P
/-- `c₁` of `N_route`. -/
def c1R : ℝ := eiC.MAB * (e02C.GABN + e02C.LOOPC) + modC.kIshi * modC.Ylead * rnP * e02C.N3P
/-- `Π₃′ = n₁₂₃(OFFD + β₀^d) + ½H₃₃(ε₁n₃ + X)`. -/
def Pi3TR : ℝ := e02C.N3P * (e02C.OFFD + eiC.BETA0_dlead) + modC.kIshi * (e02C.EPS1 * e02C.N3E2 + e02C.XU3) / 2

theorem g_R1 : (modC.n1_2 * 0.001 + modC.n3_2 * 0.02 + (KvA0 * modC.d0 + KvB0 * modC.d1) * 0.001) * modC.fac
    ≤ modC.gam2 := by norm_num [KvA0, KvB0, modC, e02C]
theorem g_R2 : (KvA0 * modC.d0 + KvB0 * modC.d1) * (modC.tauA0 + modC.tauA1 * 0.0005) * modC.fac
    ≤ modC.n2_2 * 0.0005 * (modC.tauA0 + modC.tauA1 * 0.0005) * modC.fac
      + (modC.gam2 - (modC.n1_2 * 0.001 + modC.n3_2 * 0.02 + (KvA0 * modC.d0 + KvB0 * modC.d1) * 0.001) * modC.fac)
        * modC.tauQ := by norm_num [KvA0, KvB0, modC, e02C]
theorem g_KvA : 0 ≤ KvA0 := by norm_num [KvA0, modC, e02C]
theorem g_KvB : 0 ≤ KvB0 := by norm_num [KvB0, modC, e02C]
theorem g_LOOPC : e02C.N3P * modC.kIshi * (modC.en + 0.00025 * rnP) ≤ e02C.LOOPC := by
  norm_num [rnP, modC, e02C]
theorem g_HOB : 2 * e02C.NH2R + e02C.N3P * modC.kIshi * (2 * modC.h2chi) ≤ e02C.HOB := by norm_num [modC, e02C]
theorem g_H12AB : e02C.N3P * (modC.Hm20 * modC.sAB0 + modC.Hm21 * modC.sAB1) ≤ e02C.H12AB := by
  norm_num [modC, e02C]
theorem g_H12B : e02C.N3P * (modC.Hm20 * modC.e3_0 + modC.Hm21 * modC.e3_1) ≤ e02C.H12B := by
  norm_num [modC, e02C]
theorem g_FNEED : 1 + e02C.N3P * eiC.BETAF + 0.00025 * (e02C.GABN + e02C.LOOPC) * eiC.PHIAB
    + 0.00025 * e02C.HOB * eiC.BETAF + 0.00025 * (e02C.H12AB * eiC.PHIAB + e02C.H12B * eiC.BETAF)
    + 0.00025 ^ 2 * (e02C.RA2 + e02C.RB2) * eiC.PHIAB ≤ e02C.f572 := by norm_num [e02C, eiC]
theorem g_c0 : 0 ≤ c0R + e02C.C_DR_CORE - e02C.MODA := by norm_num [c0R, modC, e02C, eiC]
theorem g_c1 : 0 ≤ c1R := by norm_num [c1R, rnP, modC, e02C, eiC]
theorem g_PI3 : Pi3TR + (c0R + e02C.C_DR_CORE - e02C.MODA + c1R * 0.00025) * 0.00025 ≤ e02C.PI3 := by
  norm_num [Pi3TR, c0R, c1R, rnP, modC, e02C, eiC]
theorem g_b752 : e02C.N3P ≤ e02C.b752 := by norm_num [e02C]

/-- info: 'CWFlow.Hairclip.ModM.g_PI3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms g_PI3

end CWFlow.Hairclip.ModM
