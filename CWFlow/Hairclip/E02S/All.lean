import CWFlow.Hairclip.E02S.LopDeriv
import CWFlow.Hairclip.E02S.Statement
import CWFlow.Hairclip.E02S.B1c16
import CWFlow.Hairclip.E02S.ProofsA
import CWFlow.Hairclip.E02S.ProofsSpec
import CWFlow.Hairclip.E02S.Drho
import CWFlow.Hairclip.E02S.ProofsSups
import CWFlow.Hairclip.E02S.Sanity
import CWFlow.Hairclip.E02S.LamtLink
import CWFlow.Hairclip.E02S.Split
import CWFlow.Hairclip.E02S.E2Comm
import CWFlow.Hairclip.E02S.E0CommDefs
import CWFlow.Hairclip.E02S.E0Comm
import CWFlow.Hairclip.E02S.Gard2
import CWFlow.Hairclip.E02S.NlIBP
import CWFlow.Hairclip.E02S.NlAsm3
import CWFlow.Hairclip.E02S.E2Nl3

/-! # WP-20-S / S2: all files (`Lop = dF(0)`; E0/E2 statements, `Num.Spectral`, `Num.E0T`, `Num.Gard`; proofs).
WP20P: `LamtLink` (λ̃ exact double), `Split` (`E0_split`, `E2_split`), `E2Comm` (`E2_comm`), `E0CommDefs` + `E0Comm` (`E0_comm`).
WP20Q: `Gard2` (`garding2`, `E2_lin`), `NlIBP` (E0_nl unit N1, generic two-IBP lemma).
WP20R: `NlJet` … `NlAsm3` (E0_nl units N2–N9: `nl_identity`, `E0_nl_of_IRW`, `E0_nl_hair`, `E0_nl`);
`E2D000`, `E2Nl1` … `E2Nl3` (E2_nl units E3, E4: `d000_bound`, `nl_pt`, `zone_le`, `E2_nl`). -/
