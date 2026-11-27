import CWFlow.Hairclip.SAD1.All
import CWFlow.Hairclip.SAD1.Xi3
import CWFlow.Hairclip.SAD1.DivCut
import CWFlow.Hairclip.SAD1.EnergyId
import CWFlow.Hairclip.SAD1.LevelBound
import CWFlow.Hairclip.SAD1.ConvStatement
import CWFlow.Hairclip.SAD1.TimeInt

/-!
# WP-23a, second session (levels 0, 1): index

Records `writeup/lean_wp/WP23a_L2/` (`L2_LOG.md`, `L2_REPORT.md`). Everything of `SAD1/All.lean`, plus:

* `Xi3`: `Ξ₃` off the break set `{ln 14, ln 28, ln 350, ln 700}`, `D Ξ₂ = Ξ₃` there, `Ξ₃` integrable.
* `DivCut` (generated): `divForm_j_i` with the real cutoff jets (`divCut_j_i`, six cases), `T_j_i` integrability.
* `EnergyId`: `energy_id_0`, `energy_id_1`: `d/dτ E^A_j = transport + Σ_i ∫ CZ_{j,i} + forcing` at interior times.
* `LevelBound`: `forcing_le` (Step 6, `F2` field-parametric), `level_bound_0/1` (Steps 1 and 6 applied).
* `ConvStatement`: **statement only** of the conversion lemma (`ConvRampStatement`), for review gate G1.
* `TimeInt`: the chain's `Tr` algebra (`tr_quad`, `tr_prod`, `tr_add`), generic.

Not here: `(D1)` itself (`SA_level_at SAlit 0/1` are **not** proved): the bounds of the divergence-form sums
(base, ramp, outer classes; units U6, U8, U9), the `F2_j` bound, the conversion proof, and the assembly U11/U13 all
need the 77 certified `Num` fields (stage `d1_export`, not approved) or follow G1.
-/
