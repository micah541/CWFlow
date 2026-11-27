import CWFlow.Hairclip.SAD1.Jets
import CWFlow.Hairclip.SAD1.LevelAt
import CWFlow.Hairclip.SAD1.Coef
import CWFlow.Hairclip.SAD1.DivAlg
import CWFlow.Hairclip.SAD1.UEq
import CWFlow.Hairclip.SAD1.Cutoff
import CWFlow.Hairclip.SAD1.Transport

/-!
# WP-23a, units U1–U5 (levels 0, 1): index

Design `writeup/lean_wp/WP23a_DESIGN/DESIGN_D1.md`; records `writeup/lean_wp/WP23a_L/` (`L_LOG.md`, `L_REPORT.md`).

* `Jets` (U1): jets of `v_A` on the closed rectangle; F-1 (continuity of `E^A_j` on `[τ₁, τ′]`, datum split) and
  F-2 (core regularity) from (P1); `d/dτ E^A_j`.
* `LevelAt` (U1): the per-level target `SA_level_at K j` (**new statement, review owed**), `SA_level_statement_iff`,
  `SA_level_at_of_D1`, `SA_theorem_ab_upto` (Theorem (a), (b) for levels `≤ k`), `SA_theorem_core` ((c) core part).
* `Coef` (U3): `𝔞‴, 𝔟‴`, explicit difference quotients, Faà di Bruno to order 2 for `A₂, A₁`.
* `DivAlg` (U4, generated): the six `divAlg_j_i` (U0), flux derivatives, integrated divergence forms.
* `UEq` (U2): (A:eq:u) at interior points, `G(V) − G(U) = A₂u_ss + A₁u_s + A₀u`, the non-`ε` forcing identity.
* `Cutoff`, `Transport` (U5): jets of `Ξ = ωη_A²` (`m ≤ 2`), end values, Step 1 (transport, damping, inflow).

Not here: `(D1)` itself (`SA_level_at SAlit 0/1` are not proved), the `Num` field families (they need the `d1_export`
stage, not approved), `Ξ₃`, the conversion lemma, base/ramp/outer classes, time integration.
-/
