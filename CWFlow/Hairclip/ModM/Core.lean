import CWFlow.Hairclip.ModM.Chain
import CWFlow.Hairclip.ModM.Solve

/-!
# Unit M (M1a, M1b, M2 algebra): the assembly of the modulation bounds from the pieces

Everything here is real algebra at one time, on an abstract record `MS` of real numbers (the unknowns `a, b, β`,
the four pieces of `R_j`, the `E` matrix, the state norms), with the piece bounds as hypotheses (`MPieces`) and the
non-linear pairing as the stage-2 interface (`NlPairV`). `Pieces.lean` / `Exports.lean` instantiate `MS` with the
true objects of the state. The constants are `ModC` (`C`), `EIS.EIC` (`CE`), `E02S.E02C` (`C2`); every closed fact
used is a field of `ModArith C CE C2`.

* `MPieces.sys`: the modulation system `Σ_k x_k(G_kj + E_kj) = R^lin_j + R^S_j + R^F_j + R^N_j`;
* `lin`: the G-b form on `(R^lin_1, R^lin_2)` with the box witness `G′`, and `|R^lin_3| ≤ ε₁A`;
* `forc`: `|Σ_j h_j R^F_j| ≤ F_n (hᵀ Gram(f) h)^{1/2}`;
* `stripU` / `stripR`: the strip commutator, U-3 form (`κ_{j,0..3}`) or R-2 form (`κ_{j,0}, κ_{j,1}, κ′_{j,2}`);
* `E`: `|E_kj| ≤ e_kj|α| + Pw_kj W₁ + Pv_kj|α|A + IS_kj S₁ + ISk_kj|α|S₀` (`k = a, b`), `|E_βj| ≤ e3_j|α|`.

Route (`UNITM_S1_REPORT.md` DESIGN): the Neumann step with Lean's weight `d` (`ν < 1`), `|x_k| ≤ fac·τ·d_k`, then the
grouping of the feedback `n_i·fac·τ` into the `EIC` constants. Two deviations from the chain's bookkeeping (both
in the safe direction, rooms re-proved in `ModArith`): the strip × `A` feedback uses `τ_A0 + τ_A1 α_max` (the chain
used `τ_A0` only), and the feedback on `Q` uses the full `γ_i` (the chain's `sQ` omitted the strip parts `n3, n4`).
-/

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

/-- The real data of the modulation system at one time. `e k j` is `E_kj` (`k` = unknown `a, b, β`; `j` = test
function `f₁, f₂, f₃`). `S0 … S3` are bounds of `sup_strip |w^{(r)}|`. -/
structure MS where
  a : ℝ
  b : ℝ
  β : ℝ
  l0 : ℝ
  l1 : ℝ
  l2 : ℝ
  s0 : ℝ
  s1 : ℝ
  s2 : ℝ
  f0 : ℝ
  f1 : ℝ
  f2 : ℝ
  n0 : ℝ
  n1 : ℝ
  n2 : ℝ
  e00 : ℝ
  e01 : ℝ
  e02 : ℝ
  e10 : ℝ
  e11 : ℝ
  e12 : ℝ
  e20 : ℝ
  e21 : ℝ
  e22 : ℝ
  al : ℝ
  A : ℝ
  W1 : ℝ
  B : ℝ
  Fn : ℝ
  S0 : ℝ
  S1 : ℝ
  S2 : ℝ
  S3 : ℝ

/-- `Q = (A + W₁ + B)²`. -/
def MS.Q (m : MS) : ℝ := (m.A + m.W1 + m.B) ^ 2

/-- The `NlPair` quadratic form `J_i(N) = Σ_{k≤l} (γ^i_{kl} + η C_{kl}(M^i)) N_k N_l` (`run_0.0005_0.02_n8.json`
`core`; `η = 0.02`, `C = (M3/3, 2M3/3, M3/3, M2, M2, 2M1)`), `N = (A, W₁, B)`. -/
def Jq0 (C : ModC) (A W B : ℝ) : ℝ :=
  (C.gq0_00 + 0.02 * (C.Mc0_3 / 3)) * A ^ 2 + (C.gq0_01 + 0.02 * (2 * C.Mc0_3 / 3)) * (A * W)
      + (C.gq0_11 + 0.02 * (C.Mc0_3 / 3)) * W ^ 2 + (C.gq0_02 + 0.02 * C.Mc0_2) * (A * B)
      + (C.gq0_12 + 0.02 * C.Mc0_2) * (W * B) + (C.gq0_22 + 0.02 * (2 * C.Mc0_1)) * B ^ 2

/-- `J_1`. -/
def Jq1 (C : ModC) (A W B : ℝ) : ℝ :=
  (C.gq1_00 + 0.02 * (C.Mc1_3 / 3)) * A ^ 2 + (C.gq1_01 + 0.02 * (2 * C.Mc1_3 / 3)) * (A * W)
      + (C.gq1_11 + 0.02 * (C.Mc1_3 / 3)) * W ^ 2 + (C.gq1_02 + 0.02 * C.Mc1_2) * (A * B)
      + (C.gq1_12 + 0.02 * C.Mc1_2) * (W * B) + (C.gq1_22 + 0.02 * (2 * C.Mc1_1)) * B ^ 2

/-- `J_2`. -/
def Jq2 (C : ModC) (A W B : ℝ) : ℝ :=
  (C.gq2_00 + 0.02 * (C.Mc2_3 / 3)) * A ^ 2 + (C.gq2_01 + 0.02 * (2 * C.Mc2_3 / 3)) * (A * W)
      + (C.gq2_11 + 0.02 * (C.Mc2_3 / 3)) * W ^ 2 + (C.gq2_02 + 0.02 * C.Mc2_2) * (A * B)
      + (C.gq2_12 + 0.02 * C.Mc2_2) * (W * B) + (C.gq2_22 + 0.02 * (2 * C.Mc2_1)) * B ^ 2

/-- The linearised `NlPair` strip coefficients of `S₀, S₁, S₂` (`S_r ≤ 0.02`; `u3_strip_form.py`): component `i`. -/
def nlS00 (C : ModC) : ℝ := 0.02 * (C.sg0_00 + C.sg0_01 + C.sg0_02) + 0.02 * (0.04 * C.sM0_3 / 3 + 0.02 * C.sM0_2)
/-- `nlS_01`. -/
def nlS01 (C : ModC) : ℝ := 0.02 * (C.sg0_11 + C.sg0_12) + 0.02 * (0.04 * C.sM0_3 / 3 + 0.02 * C.sM0_2)
/-- `nlS_02`. -/
def nlS02 (C : ModC) : ℝ := 0.02 * C.sg0_22 + 2 * 0.02 * 0.02 * C.sM0_1
/-- `nlS_10`. -/
def nlS10 (C : ModC) : ℝ := 0.02 * (C.sg1_00 + C.sg1_01 + C.sg1_02) + 0.02 * (0.04 * C.sM1_3 / 3 + 0.02 * C.sM1_2)
/-- `nlS_11`. -/
def nlS11 (C : ModC) : ℝ := 0.02 * (C.sg1_11 + C.sg1_12) + 0.02 * (0.04 * C.sM1_3 / 3 + 0.02 * C.sM1_2)
/-- `nlS_12`. -/
def nlS12 (C : ModC) : ℝ := 0.02 * C.sg1_22 + 2 * 0.02 * 0.02 * C.sM1_1
/-- `nlS_20`. -/
def nlS20 (C : ModC) : ℝ := 0.02 * (C.sg2_00 + C.sg2_01 + C.sg2_02) + 0.02 * (0.04 * C.sM2_3 / 3 + 0.02 * C.sM2_2)
/-- `nlS_21`. -/
def nlS21 (C : ModC) : ℝ := 0.02 * (C.sg2_11 + C.sg2_12) + 0.02 * (0.04 * C.sM2_3 / 3 + 0.02 * C.sM2_2)
/-- `nlS_22`. -/
def nlS22 (C : ModC) : ℝ := 0.02 * C.sg2_22 + 2 * 0.02 * 0.02 * C.sM2_1

/-- `Ψ_i = Σ_j H_ij R^N_j`: the non-linear pairing against the dual test function `Σ_j H_ij χf_j`. -/
def Psi0 (v : GV) (m : MS) : ℝ := H00 v * m.n0 + H01 v * m.n1 + H02 v * m.n2
/-- `Ψ_1`. -/
def Psi1 (v : GV) (m : MS) : ℝ := H10 v * m.n0 + H11 v * m.n1 + H12 v * m.n2
/-- `Ψ_2`. -/
def Psi2 (v : GV) (m : MS) : ℝ := H20 v * m.n0 + H21 v * m.n1 + ischur v * m.n2

/-- **The stage-1 interface of the non-linear pairing** (abstract form; `Statement.lean` `NlPair` is the state
form): an `α`-linear part `λ` with the (a, b) Gram form `[[m_a², t], [t, m_b²]]` for **some** `t` with
`|t| ≤ off` (`run_n8.json m_i, offdiag_ab`; the certificate bounds only the magnitude of the true cross term,
`ibp_run.py:46`, review REVIEW_UNITM_S1 B-1: the earlier form with `t = off` claimed more than certified) and
`|λ_β| ≤ m_β|α|A`, and the remainder `|Ψ_i − λ_i| ≤ J_i(A, W₁, B) + Σ_r nlS_ir S_r + sl_i|α|S₀`. -/
def NlPairV (C : ModC) (v : GV) (m : MS) : Prop :=
  ∃ la0 la1 la2 : ℝ,
    (∃ t : ℝ, |t| ≤ C.offab ∧ ∀ y1 y2 : ℝ, (y1 * la0 + y2 * la1) ^ 2
      ≤ (C.mI0 ^ 2 * y1 ^ 2 + 2 * t * (y1 * y2) + C.mI1 ^ 2 * y2 ^ 2) * (m.al * m.A) ^ 2) ∧
    |la2| ≤ C.mI2 * (m.al * m.A) ∧
    |Psi0 v m - la0| ≤ Jq0 C m.A m.W1 m.B + nlS00 C * m.S0 + nlS01 C * m.S1 + nlS02 C * m.S2 + C.sl0 * (m.al * m.S0) ∧
    |Psi1 v m - la1| ≤ Jq1 C m.A m.W1 m.B + nlS10 C * m.S0 + nlS11 C * m.S1 + nlS12 C * m.S2 + C.sl1 * (m.al * m.S0) ∧
    |Psi2 v m - la2| ≤ Jq2 C m.A m.W1 m.B + nlS20 C * m.S0 + nlS21 C * m.S1 + nlS22 C * m.S2 + C.sl2 * (m.al * m.S0)

/-- The fourteen input boxes of the interval chain (from `NumMod` G-a, G-b, G-d). -/
structure GramMem (C : ModC) (v : GV) : Prop where
  m00 : Mem v.m00 C.m00lo C.m00hi
  m01 : Mem v.m01 C.m01lo C.m01hi
  m11 : Mem v.m11 C.m11lo C.m11hi
  c0 : Mem v.c0 C.c0lo C.g13
  c1 : Mem v.c1 C.c1lo C.g23
  r0 : Mem v.r0 C.r0lo C.r0hi
  r1 : Mem v.r1 C.r1lo C.r1hi
  g33 : Mem v.g33 C.g33Plo C.g33Phi
  gp00 : Mem v.gp00 C.gp00lo C.gp00hi
  gp01 : Mem v.gp01 C.gp01lo C.gp01hi
  gp11 : Mem v.gp11 C.gp11lo C.gp11hi
  f33 : Mem v.f33 C.zero C.nf3sq
  gA : Mem v.gA C.gAlo C.gAhi
  gB : Mem v.gB C.gBlo C.gBhi

theorem GramMem.out {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) {v : GV} (g : GramMem C v) :
    ChainOut C v :=
  chain h v g.m00 g.m01 g.m11 g.c0 g.c1 g.r0 g.r1 g.g33 g.gp00 g.gp01 g.gp11 g.f33 g.gA g.gB

/-- The validity box and signs of the state scalars (`ValidityBox`: `|α| ≤ 5·10⁻⁴`, `A, W₁ ≤ 10⁻³`, strip sups of
`|w|, |w′|, |w″|` `≤ 0.02`). -/
structure MBox (m : MS) : Prop where
  al0 : 0 ≤ m.al
  alM : m.al ≤ 0.0005
  A0 : 0 ≤ m.A
  AM : m.A ≤ 0.001
  W0 : 0 ≤ m.W1
  WM : m.W1 ≤ 0.001
  B0 : 0 ≤ m.B
  F0 : 0 ≤ m.Fn
  S00 : 0 ≤ m.S0
  S0M : m.S0 ≤ 0.02
  S10 : 0 ≤ m.S1
  S1M : m.S1 ≤ 0.02
  S20 : 0 ≤ m.S2
  S2M : m.S2 ≤ 0.02
  S30 : 0 ≤ m.S3

/-- The pieces common to both strip forms. -/
structure MPieces (C : ModC) (C2 : E02C) (v : GV) (m : MS) : Prop where
  sys0 : m.a * (v.m00 + m.e00) + m.b * (v.m01 + m.e10) + m.β * (v.r0 + m.e20) = m.l0 + m.s0 + m.f0 + m.n0
  sys1 : m.a * (v.m01 + m.e01) + m.b * (v.m11 + m.e11) + m.β * (v.r1 + m.e21) = m.l1 + m.s1 + m.f1 + m.n1
  sys2 : m.a * (v.c0 + m.e02) + m.b * (v.c1 + m.e12) + m.β * (v.g33 + m.e22) = m.l2 + m.s2 + m.f2 + m.n2
  lin : ∀ h1 h2 : ℝ, (h1 * m.l0 + h2 * m.l1) ^ 2
    ≤ (v.gp00 * h1 ^ 2 + 2 * v.gp01 * (h1 * h2) + v.gp11 * h2 ^ 2) * m.A ^ 2
  lin3 : |m.l2| ≤ C2.EPS1 * m.A
  forc : ∀ h0 h1 h2 : ℝ, |h0 * m.f0 + h1 * m.f1 + h2 * m.f2|
    ≤ m.Fn * Real.sqrt (v.m00 * h0 ^ 2 + 2 * v.m01 * (h0 * h1) + 2 * v.c0 * (h0 * h2) + v.m11 * h1 ^ 2
      + 2 * v.c1 * (h1 * h2) + v.f33 * h2 ^ 2)
  E00 : |m.e00| ≤ C.e1_0 * m.al + C.Pq1_0 * m.W1 + C.Pq0_0 * (m.al * m.A) + C.ISq_0 * m.S1 + C.ISqk_0 * (m.al * m.S0)
  E01 : |m.e01| ≤ C.e1_1 * m.al + C.Pq1_1 * m.W1 + C.Pq0_1 * (m.al * m.A) + C.ISq_1 * m.S1 + C.ISqk_1 * (m.al * m.S0)
  E02 : |m.e02| ≤ C.e1_2 * m.al + C.Pq1_2 * m.W1 + C.Pq0_2 * (m.al * m.A) + C.ISq_2 * m.S1 + C.ISqk_2 * (m.al * m.S0)
  E10 : |m.e10| ≤ C.e2_0 * m.al + C.Pc1_0 * m.W1 + C.Pc0_0 * (m.al * m.A) + C.ISc_0 * m.S1 + C.ISck_0 * (m.al * m.S0)
  E11 : |m.e11| ≤ C.e2_1 * m.al + C.Pc1_1 * m.W1 + C.Pc0_1 * (m.al * m.A) + C.ISc_1 * m.S1 + C.ISck_1 * (m.al * m.S0)
  E12 : |m.e12| ≤ C.e2_2 * m.al + C.Pc1_2 * m.W1 + C.Pc0_2 * (m.al * m.A) + C.ISc_2 * m.S1 + C.ISck_2 * (m.al * m.S0)
  E20 : |m.e20| ≤ C.e3_0 * m.al
  E21 : |m.e21| ≤ C.e3_1 * m.al
  E22 : |m.e22| ≤ C.e3_2 * m.al

/-- U-3 strip form of the commutator pieces (`lem_integrals.json kappa_j`). -/
structure MStripU (C : ModC) (m : MS) : Prop where
  s0 : |m.s0| ≤ C.kap0_0 * m.S0 + C.kap0_1 * m.S1 + C.kap0_2 * m.S2 + C.kap0_3 * m.S3
  s1 : |m.s1| ≤ C.kap1_0 * m.S0 + C.kap1_1 * m.S1 + C.kap1_2 * m.S2 + C.kap1_3 * m.S3
  s2 : |m.s2| ≤ C.kap2_0 * m.S0 + C.kap2_1 * m.S1 + C.kap2_2 * m.S2 + C.kap2_3 * m.S3

/-- R-2 strip form (`r2_strip_ibp.json kappa_new`: `κ′_{j,3} = 0`). -/
structure MStripR (C : ModC) (m : MS) : Prop where
  s0 : |m.s0| ≤ C.kap0_0 * m.S0 + C.kap0_1 * m.S1 + C.kapR0_2 * m.S2
  s1 : |m.s1| ≤ C.kap1_0 * m.S0 + C.kap1_1 * m.S1 + C.kapR1_2 * m.S2
  s2 : |m.s2| ≤ C.kap2_0 * m.S0 + C.kap2_1 * m.S1 + C.kapR2_2 * m.S2

/-! ### Generic lemmas -/

/-- Three-term triangle inequality with coefficient magnitudes. -/
theorem abs_dot3_le {h0 h1 h2 x0 x1 x2 H0 H1 H2 X0 X1 X2 : ℝ} (g0 : |h0| ≤ H0) (g1 : |h1| ≤ H1) (g2 : |h2| ≤ H2)
    (k0 : |x0| ≤ X0) (k1 : |x1| ≤ X1) (k2 : |x2| ≤ X2) :
    |h0 * x0 + h1 * x1 + h2 * x2| ≤ H0 * X0 + H1 * X1 + H2 * X2 := by
  have p0 : |h0 * x0| ≤ H0 * X0 := by
    rw [abs_mul]; exact mul_le_mul g0 k0 (abs_nonneg _) ((abs_nonneg _).trans g0)
  have p1 : |h1 * x1| ≤ H1 * X1 := by
    rw [abs_mul]; exact mul_le_mul g1 k1 (abs_nonneg _) ((abs_nonneg _).trans g1)
  have p2 : |h2 * x2| ≤ H2 * X2 := by
    rw [abs_mul]; exact mul_le_mul g2 k2 (abs_nonneg _) ((abs_nonneg _).trans g2)
  calc |h0 * x0 + h1 * x1 + h2 * x2| ≤ |h0 * x0| + |h1 * x1| + |h2 * x2| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _) |>.trans_eq (by ring)
    _ ≤ _ := by linarith

/-- **The Neumann step** with a weight `d > 0`: if `x_i = t_i − Σ_k e_ik x_k`, `|t_i| ≤ τ d_i`, `|e_ik| ≤ N_ik`,
`Σ_k N_ik d_k ≤ ν d_i`, `ν < 1`, `fac(1 − ν) ≥ 1`, then `|x_k| ≤ fac·τ·d_k`. -/
theorem neumann3 {x0 x1 x2 t0 t1 t2 e00 e01 e02 e10 e11 e12 e20 e21 e22 N00 N01 N02 N10 N11 N12 N20 N21 N22
      d0 d1 d2 τ ν fac : ℝ}
    (hx0 : x0 = t0 - (e00 * x0 + e01 * x1 + e02 * x2)) (hx1 : x1 = t1 - (e10 * x0 + e11 * x1 + e12 * x2))
    (hx2 : x2 = t2 - (e20 * x0 + e21 * x1 + e22 * x2))
    (ht0 : |t0| ≤ τ * d0) (ht1 : |t1| ≤ τ * d1) (ht2 : |t2| ≤ τ * d2)
    (a00 : |e00| ≤ N00) (a01 : |e01| ≤ N01) (a02 : |e02| ≤ N02) (a10 : |e10| ≤ N10) (a11 : |e11| ≤ N11)
    (a12 : |e12| ≤ N12) (a20 : |e20| ≤ N20) (a21 : |e21| ≤ N21) (a22 : |e22| ≤ N22)
    (n0 : N00 * d0 + N01 * d1 + N02 * d2 ≤ ν * d0) (n1 : N10 * d0 + N11 * d1 + N12 * d2 ≤ ν * d1)
    (n2 : N20 * d0 + N21 * d1 + N22 * d2 ≤ ν * d2)
    (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hfac : 1 ≤ fac * (1 - ν)) (hν : ν < 1) :
    |x0| ≤ fac * τ * d0 ∧ |x1| ≤ fac * τ * d1 ∧ |x2| ≤ fac * τ * d2 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (|x0| / d0) (max (|x1| / d1) (|x2| / d2)) := ⟨_, rfl⟩
  have q0 : |x0| ≤ M * d0 := by
    have : |x0| / d0 ≤ M := hM ▸ le_max_left _ _
    rwa [div_le_iff₀ hd0] at this
  have q1 : |x1| ≤ M * d1 := by
    have : |x1| / d1 ≤ M := hM ▸ (le_max_left _ _).trans (le_max_right _ _)
    rwa [div_le_iff₀ hd1] at this
  have q2 : |x2| ≤ M * d2 := by
    have : |x2| / d2 ≤ M := hM ▸ (le_max_right _ _).trans (le_max_right _ _)
    rwa [div_le_iff₀ hd2] at this
  have M0 : 0 ≤ M := (div_nonneg (abs_nonneg x0) hd0.le).trans (hM ▸ le_max_left _ _)
  have row : ∀ {x t e0 e1 e2 N0 N1 N2 d : ℝ}, x = t - (e0 * x0 + e1 * x1 + e2 * x2) → |t| ≤ τ * d →
      |e0| ≤ N0 → |e1| ≤ N1 → |e2| ≤ N2 → N0 * d0 + N1 * d1 + N2 * d2 ≤ ν * d → 0 < d → |x| / d ≤ τ + ν * M := by
    intro x t e0 e1 e2 N0 N1 N2 d hx ht a0 a1 a2 hn hd
    have hs := abs_dot3_le a0 a1 a2 (le_refl |x0|) (le_refl |x1|) (le_refl |x2|)
    have hN0 : 0 ≤ N0 := (abs_nonneg _).trans a0
    have hN1 : 0 ≤ N1 := (abs_nonneg _).trans a1
    have hN2 : 0 ≤ N2 := (abs_nonneg _).trans a2
    have hb : |x| ≤ τ * d + M * (ν * d) := by
      rw [hx]
      calc |t - (e0 * x0 + e1 * x1 + e2 * x2)| ≤ |t| + |e0 * x0 + e1 * x1 + e2 * x2| := abs_sub _ _
        _ ≤ τ * d + (N0 * |x0| + N1 * |x1| + N2 * |x2|) := add_le_add ht hs
        _ ≤ τ * d + (N0 * (M * d0) + N1 * (M * d1) + N2 * (M * d2)) := by
            gcongr
        _ = τ * d + M * (N0 * d0 + N1 * d1 + N2 * d2) := by ring
        _ ≤ τ * d + M * (ν * d) := by gcongr
    rw [div_le_iff₀ hd]; linarith
  have r0 := row hx0 ht0 a00 a01 a02 n0 hd0
  have r1 := row hx1 ht1 a10 a11 a12 n1 hd1
  have r2 := row hx2 ht2 a20 a21 a22 n2 hd2
  have hMb : M ≤ τ + ν * M := by rw [hM] at r0 r1 r2 ⊢; exact max_le r0 (max_le r1 r2)
  have hMf : M ≤ fac * τ := by
    have h1 : M * (1 - ν) ≤ τ := by linarith
    have hfac0 : 0 ≤ fac := by
      by_contra hc
      have : fac * (1 - ν) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hc) (by linarith)
      linarith
    calc M ≤ M * (fac * (1 - ν)) := le_mul_of_one_le_right M0 hfac
      _ = fac * (M * (1 - ν)) := by ring
      _ ≤ fac * τ := mul_le_mul_of_nonneg_left h1 hfac0
  refine ⟨q0.trans ?_, q1.trans ?_, q2.trans ?_⟩ <;>
    exact mul_le_mul_of_nonneg_right hMf (by positivity)

end CWFlow.Hairclip.ModM
