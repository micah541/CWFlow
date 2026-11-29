import CWFlow.Hairclip.U1P.U1Main
import CWFlow.Hairclip.U1P.Misc

/-!
# WP-19: aggregator of `CWFlow/Hairclip/U1P/` and the axiom guards of its headline theorems

Records `writeup/lean_wp/WP19/` (`WP19_REPORT.md`). Statements proved (WP-19-S statement files unchanged):
`U1_statement` (Theorem U-1 (a), (b)), `modulation_a/b/c_statement` ((P2′)), `gsGap_open_statement`; the first
conjunct of `graphLemma_statement` (`OGS_open`); new stronger form `U1X_statement`; bridges `eiReg_of_U1ConclX`,
`sa_u_smooth_of_U1Concl`, `sa_alpha_smooth_of_U1Concl`.
-/

namespace CWFlow.Hairclip.U1P

/-- info: 'CWFlow.Hairclip.U1P.U1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms U1_holds

/-- info: 'CWFlow.Hairclip.U1P.U1X_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms U1X_holds

/-- info: 'CWFlow.Hairclip.U1P.modulation_a_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modulation_a_holds

/-- info: 'CWFlow.Hairclip.U1P.modulation_b_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modulation_b_holds

/-- info: 'CWFlow.Hairclip.U1P.modulation_c_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modulation_c_holds

/-- info: 'CWFlow.Hairclip.U1P.gsGap_open_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gsGap_open_holds

/-- info: 'CWFlow.Hairclip.U1P.OGS_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OGS_open

/-- info: 'CWFlow.Hairclip.U1P.local_GSo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms local_GSo

/-- info: 'CWFlow.Hairclip.U1P.gsU_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gsU_even

/-- info: 'CWFlow.Hairclip.U1P.eiReg_of_U1ConclX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eiReg_of_U1ConclX

/-- info: 'CWFlow.Hairclip.U1P.sa_u_smooth_of_U1Concl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sa_u_smooth_of_U1Concl

/-- info: 'CWFlow.Hairclip.U1P.sa_alpha_smooth_of_U1Concl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sa_alpha_smooth_of_U1Concl

/-- info: 'CWFlow.Hairclip.U1P.mem_BmodSet_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_BmodSet_of

/-- info: 'CWFlow.Hairclip.U1P.ode_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ode_maximal

/-- info: 'CWFlow.Hairclip.U1P.contDiffOn_param_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffOn_param_integral

end CWFlow.Hairclip.U1P
