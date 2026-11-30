import CWFlow.Hairclip.ModM.All
import CWFlow.Hairclip.ModM.Arith
import CWFlow.Hairclip.ModM.Assemble
import CWFlow.Hairclip.ModM.Bridges
import CWFlow.Hairclip.ModM.Chain
import CWFlow.Hairclip.ModM.Const
import CWFlow.Hairclip.ModM.ContSetM
import CWFlow.Hairclip.ModM.Core
import CWFlow.Hairclip.ModM.E02Block
import CWFlow.Hairclip.ModM.E02Block2
import CWFlow.Hairclip.ModM.E02Hair
import CWFlow.Hairclip.ModM.E0Alg
import CWFlow.Hairclip.ModM.E0Aux
import CWFlow.Hairclip.ModM.E0Facts
import CWFlow.Hairclip.ModM.E0LeadFF
import CWFlow.Hairclip.ModM.E0Mod2
import CWFlow.Hairclip.ModM.E0Num
import CWFlow.Hairclip.ModM.E0Row
import CWFlow.Hairclip.ModM.E0State
import CWFlow.Hairclip.ModM.E2Mod
import CWFlow.Hairclip.ModM.Exports
import CWFlow.Hairclip.ModM.Exports2
import CWFlow.Hairclip.ModM.FFDerive
import CWFlow.Hairclip.ModM.FFields
import CWFlow.Hairclip.ModM.Final
import CWFlow.Hairclip.ModM.FromHyp
import CWFlow.Hairclip.ModM.HDefs
import CWFlow.Hairclip.ModM.Iv
import CWFlow.Hairclip.ModM.M3Lemmas
import CWFlow.Hairclip.ModM.NlPairAll
import CWFlow.Hairclip.ModM.NlPairBD
import CWFlow.Hairclip.ModM.NlPairBdry
import CWFlow.Hairclip.ModM.NlPairChain
import CWFlow.Hairclip.ModM.NlPairCont
import CWFlow.Hairclip.ModM.NlPairDefs
import CWFlow.Hairclip.ModM.NlPairF3
import CWFlow.Hairclip.ModM.NlPairFinal
import CWFlow.Hairclip.ModM.NlPairFinal2
import CWFlow.Hairclip.ModM.NlPairGReg
import CWFlow.Hairclip.ModM.NlPairGam
import CWFlow.Hairclip.ModM.NlPairIBP1
import CWFlow.Hairclip.ModM.NlPairIBP2
import CWFlow.Hairclip.ModM.NlPairJet
import CWFlow.Hairclip.ModM.NlPairLin
import CWFlow.Hairclip.ModM.NlPairLin2
import CWFlow.Hairclip.ModM.NlPairM6All
import CWFlow.Hairclip.ModM.NlPairM6bAll
import CWFlow.Hairclip.ModM.NlPairNum0
import CWFlow.Hairclip.ModM.NlPairParam
import CWFlow.Hairclip.ModM.NlPairPhi
import CWFlow.Hairclip.ModM.NlPairPsiReg
import CWFlow.Hairclip.ModM.NlPairPt
import CWFlow.Hairclip.ModM.NlPairQRA
import CWFlow.Hairclip.ModM.NlPairQRB
import CWFlow.Hairclip.ModM.NlPairQRC
import CWFlow.Hairclip.ModM.NlPairRed
import CWFlow.Hairclip.ModM.NlPairRed2
import CWFlow.Hairclip.ModM.NlPairSmooth
import CWFlow.Hairclip.ModM.NlPairStmt
import CWFlow.Hairclip.ModM.NlPairTaylor
import CWFlow.Hairclip.ModM.Pieces
import CWFlow.Hairclip.ModM.Solve
import CWFlow.Hairclip.ModM.Statement

/-!
# Unit M (`ModM/`): aggregator of every module (UNITM_CLEAN)

Imports all `ModM` modules: the older aggregators `ModM.All` (M1/M2), `NlPairM6All`, `NlPairM6bAll`, `NlPairAll`;
the M3 files (`Exports2`, `E02Block`, `M3Lemmas`, `E2Mod`), M3b (`E0LeadFF`, `E0Row`, `E0Aux`, `E0Num`, `E0State`,
`E0Alg`, `E0Mod2`, `E02Block2`), M6/M6b (`NlPair*`) and `NlPairRed2`. Since UNITM_CLEAN (review RM6 F-1) `FFDerive`
and the M3/M3b files can be imported together.

Superseded but compiling (kept; no guard is added for them here):
* `E02Block.lean`: `E02_hair_block_statement` and `E02_hair_block_of_mod` (from `E0_mod_hair_statement`,
  `E02Hair.lean`) are **not proved**; the proved form is `E02_hair_block2` (`E02Block2.lean`), from `E0_mod_hair2`
  (`E0Mod2.lean`) = the original E0 statement plus `NumModFF` (review RM6 F-2). `E02Block` also holds the F-1(b)
  bridge `modHyp_of_E02` and the `E02S` aliases, which are in use.
* `NlPairFinal.lean`: `nlPair_of_modC` is **conditional** on `NumNlInt` and `NlIBP`; the unconditional form is
  `nlPair_of_modC3` (`NlPairGam.lean`).
* `NlPairRed.lean`: `nlPair_reduction` (via `lam_gram`); same statement as `nlPair_reduction2` (`NlPairRed2.lean`,
  via `lam_gram2`).

Records: `writeup/lean_wp/UNITM_CLEAN/`.
-/

namespace CWFlow.Hairclip.ModM

/-- info: 'CWFlow.Hairclip.ModM.E02_hair_block2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E02_hair_block2

/-- info: 'CWFlow.Hairclip.ModM.E0_mod_hair2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E0_mod_hair2

/-- info: 'CWFlow.Hairclip.ModM.nlPair_of_modC3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nlPair_of_modC3

/-- info: 'CWFlow.Hairclip.ModM.nlPair_reduction2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nlPair_reduction2

/-- info: 'CWFlow.Hairclip.ModM.Ge_fields_of_FF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ge_fields_of_FF

end CWFlow.Hairclip.ModM
