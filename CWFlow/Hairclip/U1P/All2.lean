import CWFlow.Hairclip.U1P.All
import CWFlow.Hairclip.U1P.BmodC
import CWFlow.Hairclip.U1P.Glue

/-!
# WP-19 (continuation): aggregator 2 — GS-4, `Bmod_closed_statement`, (P2′) → U-1 glue

Records `writeup/lean_wp/WP19/` (`WP19_REPORT.md`, section "Continuation").
-/

namespace CWFlow.Hairclip.U1P

/-- info: 'CWFlow.Hairclip.U1P.Bmod_closed_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Bmod_closed_holds

/-- info: 'CWFlow.Hairclip.U1P.Bmod_closed_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Bmod_closed_zero

/-- info: 'CWFlow.Hairclip.U1P.gs_limit_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gs_limit_frame

/-- info: 'CWFlow.Hairclip.U1P.gs_limit_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gs_limit_curve

/-- info: 'CWFlow.Hairclip.U1P.U1_along_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms U1_along_maximal

/-- info: 'CWFlow.Hairclip.U1P.maximal_noExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms maximal_noExt

end CWFlow.Hairclip.U1P
