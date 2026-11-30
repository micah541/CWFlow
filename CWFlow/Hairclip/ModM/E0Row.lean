import CWFlow.Hairclip.ModM.Final

/-!
# Unit M (M3b, task 1): the lead-exact `β` row (variant of `Assemble.rest_U_2`)

`rest_U_2` bounds `β − Lin_β − λ_β` with the whole `E`-loop fed through the Neumann step, so the `α`-lead of the
loop ends up in `dm₂|α|A ⊂ BETA1|α|A` (RM1b F-1/M-5). Here the `u₀`-parts `u_kj` of `E_kj` (`k = a, b`) and the
whole `E_βj = 2α⟨χĥ₂, f_j⟩` are kept exact:

`EL = H₂₀(a u₀₀ + b u₁₀ + β E₂₀) + H₂₁(a u₀₁ + b u₁₁ + β E₂₁) + H₂₂(a u₀₂ + b u₁₂ + β E₂₂)`,

and only the `w`-parts `E_kj − u_kj` (bounded by `Pq1_j W₁ + ISq_j S₁ + κ^A_j A`, resp. `Pc1_j, ISc_j, κ^B_j`) go
through `|a|, |b| ≤ fac·τ·d` (`neumann_U`). Result (`rest_lead_U`):

`|β − Lin_β − λ_β + EL| ≤ β₀^d A + q_B Q + BT_s(S) + β_F F_n`,

i.e. the `ModFine` β bound without `BETA1|α|A`. The two new closed facts are hypotheses `hG1`, `hG2` (gate 2,
`writeup/lean_wp/UNITM_M3b/tools/gate2.py`, nodes `R:*`); all other facts are fields of `ModArith`.
-/

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

variable {C : ModC} {CE : EIC} {C2 : E02C} {v : GV} {m : MS}

/-- The feedback product, split (`W, A ≤ 10⁻³`, `S₁ ≤ 0.02`, `α ≤ 5·10⁻⁴`). -/
theorem fb_lead {n1 n3 nv al W A S1 fac tA0 tA1 R : ℝ}
    (n1p : 0 ≤ n1) (n3p : 0 ≤ n3) (nvp : 0 ≤ nv) (alp : 0 ≤ al) (Wp : 0 ≤ W) (Ap : 0 ≤ A) (S1p : 0 ≤ S1)
    (facp : 0 ≤ fac) (t1p : 0 ≤ tA1) (Rp : 0 ≤ R) (t0p : 0 ≤ tA0)
    (hal : al ≤ 0.0005) (hW : W ≤ 0.001) (hA : A ≤ 0.001) (hS1 : S1 ≤ 0.02) :
    fac * (tA0 * A + tA1 * (al * A) + R) * (n1 * W + n3 * S1 + nv * A)
      ≤ n1 * (tA0 + tA1 * 0.0005) * fac * (A * W) + nv * (tA0 + tA1 * 0.0005) * fac * A ^ 2
        + n3 * 0.02 * (tA0 + tA1 * 0.0005) * fac * A + (n1 * 0.001 + n3 * 0.02 + nv * 0.001) * fac * R := by
  have hu : tA0 + tA1 * al ≤ tA0 + tA1 * 0.0005 := by
    have := mul_le_mul_of_nonneg_left hal t1p; linarith
  set T := tA0 + tA1 * 0.0005
  have KK : fac * (tA0 + tA1 * al) * A ≤ fac * T * A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu facp) Ap
  have P1 : 0 ≤ n1 * W + n3 * S1 + nv * A := by positivity
  have s1 := mul_le_mul_of_nonneg_right KK P1
  have b : n1 * W + n3 * S1 + nv * A ≤ n1 * 0.001 + n3 * 0.02 + nv * 0.001 := by
    have := mul_le_mul_of_nonneg_left hW n1p
    have := mul_le_mul_of_nonneg_left hS1 n3p
    have := mul_le_mul_of_nonneg_left hA nvp
    linarith
  have s2 := mul_le_mul_of_nonneg_left b (mul_nonneg facp Rp)
  have T0 : 0 ≤ T := by positivity
  have s3 : fac * T * A * (n3 * S1) ≤ n3 * 0.02 * T * fac * A := by
    have := mul_le_mul_of_nonneg_left hS1 (mul_nonneg (mul_nonneg (mul_nonneg facp T0) Ap) n3p)
    nlinarith
  have e : fac * (tA0 * A + tA1 * (al * A) + R) * (n1 * W + n3 * S1 + nv * A)
      = fac * (tA0 + tA1 * al) * A * (n1 * W + n3 * S1 + nv * A) + fac * R * (n1 * W + n3 * S1 + nv * A) := by ring
  have e2 : fac * T * A * (n1 * W + n3 * S1 + nv * A)
      = n1 * T * fac * (A * W) + nv * T * fac * A ^ 2 + fac * T * A * (n3 * S1) := by ring
  have e3 : fac * R * (n1 * 0.001 + n3 * 0.02 + nv * 0.001) = (n1 * 0.001 + n3 * 0.02 + nv * 0.001) * fac * R := by ring
  linarith

/-- `dlead` without the `n₄` part. -/
theorem dl_le (h : ModArith C CE C2) : C.n3_2 * 0.02 * (C.tauA0 + C.tauA1 * 0.0005) * C.fac ≤ CE.BETA0_dlead := by
  have h1 := h.dlead2_ub; have h2 := h.BETA0d_ub
  have : 0 ≤ C.n4_2 * 0.0005 * 0.02 * (C.tauA0 + C.tauA1 * 0.0005) * C.fac := by
    have := h.n4_2_nn; have := h.tauA0_nn; have := h.tauA1_nn; have := h.fac_nn; positivity
  have e : (C.n3_2 + C.n4_2 * 0.0005) * 0.02 * (C.tauA0 + C.tauA1 * 0.0005) * C.fac
      = C.n3_2 * 0.02 * (C.tauA0 + C.tauA1 * 0.0005) * C.fac
        + C.n4_2 * 0.0005 * 0.02 * (C.tauA0 + C.tauA1 * 0.0005) * C.fac := by ring
  linarith

/-- The `q_B` group with the lead-exact feedback (gate node `R:A2_cross_into_QB`). -/
theorem qb_le (h : ModArith C CE C2) (bx : MBox m) {KvA KvB : ℝ} (hKA : 0 ≤ KvA) (hKB : 0 ≤ KvB)
    (hG1 : (C.n1_2 * 0.001 + C.n3_2 * 0.02 + (KvA * C.d0 + KvB * C.d1) * 0.001) * C.fac ≤ C.gam2)
    (hG2 : (KvA * C.d0 + KvB * C.d1) * (C.tauA0 + C.tauA1 * 0.0005) * C.fac
      ≤ C.n2_2 * 0.0005 * (C.tauA0 + C.tauA1 * 0.0005) * C.fac
        + (C.gam2 - (C.n1_2 * 0.001 + C.n3_2 * 0.02 + (KvA * C.d0 + KvB * C.d1) * 0.001) * C.fac) * C.tauQ) :
    Jq2 C m.A m.W1 m.B + C.n1_2 * (C.tauA0 + C.tauA1 * 0.0005) * C.fac * (m.A * m.W1)
      + (KvA * C.d0 + KvB * C.d1) * (C.tauA0 + C.tauA1 * 0.0005) * C.fac * m.A ^ 2
      + (C.n1_2 * 0.001 + C.n3_2 * 0.02 + (KvA * C.d0 + KvB * C.d1) * 0.001) * C.fac * (C.tauQ * m.Q)
      ≤ CE.QB * m.Q := by
  have jt := JT2_le h bx
  have hAQ : m.A ^ 2 ≤ m.Q := by unfold MS.Q; nlinarith [bx.A0, bx.W0, bx.B0]
  have k1 := mul_le_mul_of_nonneg_right hG2 (sq_nonneg m.A)
  have k2 : (C.gam2 - (C.n1_2 * 0.001 + C.n3_2 * 0.02 + (KvA * C.d0 + KvB * C.d1) * 0.001) * C.fac) * C.tauQ * m.A ^ 2 ≤ (C.gam2 - (C.n1_2 * 0.001 + C.n3_2 * 0.02 + (KvA * C.d0 + KvB * C.d1) * 0.001) * C.fac) * C.tauQ * m.Q :=
    mul_le_mul_of_nonneg_left hAQ (mul_nonneg (by linarith) h.tauQ_nn)
  linarith

theorem cP_le (h : ModArith C CE C2) (bx : MBox m) {gp : ℝ} (gle : gp ≤ C.gam2) :
    C.cF2 * m.Fn + gp * (C.tauP * m.Fn) ≤ CE.BETAF * m.Fn := by
  have h1 := h.cPhi2_ub; have h2 := h.BETAF_ub
  have : gp * C.tauP ≤ C.gam2 * C.tauP := mul_le_mul_of_nonneg_right gle h.tauP_nn
  have k : (C.cF2 + gp * C.tauP) * m.Fn ≤ CE.BETAF * m.Fn := mul_le_mul_of_nonneg_right (by linarith) bx.F0
  linarith [show C.cF2 * m.Fn + gp * (C.tauP * m.Fn) = (C.cF2 + gp * C.tauP) * m.Fn by ring]

theorem sf_le {g2 gp c t s S : ℝ} (gle : gp ≤ g2) (hs : c + g2 * t ≤ s) (ht : 0 ≤ t) (hS : 0 ≤ S) :
    c * S + gp * (t * S) ≤ s * S := by
  have : gp * t ≤ g2 * t := mul_le_mul_of_nonneg_right gle ht
  have k : (c + gp * t) * S ≤ s * S := mul_le_mul_of_nonneg_right (by linarith) hS
  linarith [show c * S + gp * (t * S) = (c + gp * t) * S by ring]

/-- The lead-exact `E`-loop of the `β` row. -/
def ELoop (v : GV) (m : MS) (u00 u01 u02 u10 u11 u12 : ℝ) : ℝ :=
  H20 v * (m.a * u00 + m.b * u10 + m.β * m.e20) + H21 v * (m.a * u01 + m.b * u11 + m.β * m.e21)
    + ischur v * (m.a * u02 + m.b * u12 + m.β * m.e22)

/-- **The lead-exact `β` row** (U-3 strip form). -/
theorem rest_lead_U (h : ModArith C CE C2) (g : GramMem C v) (bx : MBox m) (P : MPieces C C2 v m)
    (Sp : MStripU C m) (NL : NlPairV C v m) {u00 u01 u02 u10 u11 u12 kA0 kA1 kA2 kB0 kB1 kB2 KvA KvB : ℝ}
    (wA0 : |m.e00 - u00| ≤ C.Pq1_0 * m.W1 + C.ISq_0 * m.S1 + kA0 * m.A)
    (wA1 : |m.e01 - u01| ≤ C.Pq1_1 * m.W1 + C.ISq_1 * m.S1 + kA1 * m.A)
    (wA2 : |m.e02 - u02| ≤ C.Pq1_2 * m.W1 + C.ISq_2 * m.S1 + kA2 * m.A)
    (wB0 : |m.e10 - u10| ≤ C.Pc1_0 * m.W1 + C.ISc_0 * m.S1 + kB0 * m.A)
    (wB1 : |m.e11 - u11| ≤ C.Pc1_1 * m.W1 + C.ISc_1 * m.S1 + kB1 * m.A)
    (wB2 : |m.e12 - u12| ≤ C.Pc1_2 * m.W1 + C.ISc_2 * m.S1 + kB2 * m.A)
    (hkA : C.Hm20 * kA0 + C.Hm21 * kA1 + C.Hm22 * kA2 ≤ KvA)
    (hkB : C.Hm20 * kB0 + C.Hm21 * kB1 + C.Hm22 * kB2 ≤ KvB) (hKA : 0 ≤ KvA) (hKB : 0 ≤ KvB)
    (hG1 : (C.n1_2 * 0.001 + C.n3_2 * 0.02 + (KvA * C.d0 + KvB * C.d1) * 0.001) * C.fac ≤ C.gam2)
    (hG2 : (KvA * C.d0 + KvB * C.d1) * (C.tauA0 + C.tauA1 * 0.0005) * C.fac
      ≤ C.n2_2 * 0.0005 * (C.tauA0 + C.tauA1 * 0.0005) * C.fac
        + (C.gam2 - (C.n1_2 * 0.001 + C.n3_2 * 0.02 + (KvA * C.d0 + KvB * C.d1) * 0.001) * C.fac) * C.tauQ) :
    ∃ la : ℝ, |la| ≤ C.mI2 * (m.al * m.A) ∧
      |m.β - Lin2 v m - la + ELoop v m u00 u01 u02 u10 u11 u12|
        ≤ CE.BETA0_dlead * m.A + CE.QB * m.Q + ((CE.SF_beta_0 + CE.SF_beta_al * m.al) * m.S0 + CE.SF_beta_1 * m.S1
          + CE.SF_beta_2 * m.S2 + CE.SF_beta_3 * m.S3) + CE.BETAF * m.Fn := by
  have o := g.out h
  have NL' := NL
  obtain ⟨la0, la1, la2, ⟨t, -, hl⟩, hl2, hn0, hn1, hn2⟩ := NL'
  refine ⟨la2, hl2, ?_⟩
  obtain ⟨n0, n1, -⟩ := neumann_U h g bx P Sp NL
  obtain ⟨-, -, hx2⟩ := xsys h g P
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = C.tauA0 * m.A + C.tauA1 * (m.al * m.A) + C.tauQ * m.Q + C.tauP * m.Fn
      + (C.tauSU0 * m.S0 + C.tauSU1 * m.S1 + C.tauSU2 * m.S2 + C.tauSU3 * m.S3) + C.tauLU * (m.al * m.S0) := ⟨_, rfl⟩
  rw [← hτ] at n0 n1
  set nv := KvA * C.d0 + KvB * C.d1 with hnv
  -- the w-part of the loop
  have rA : |H20 v * (m.e00 - u00) + H21 v * (m.e01 - u01) + ischur v * (m.e02 - u02)|
      ≤ C.Nw_20 * m.W1 + C.Ns_20 * m.S1 + KvA * m.A := by
    have t := abs_dot3_le o.o_Hm20 o.o_Hm21 o.o_Hm22 wA0 wA1 wA2
    have k1 := mul_le_mul_of_nonneg_right h.Nw_20_ub bx.W0
    have k2 := mul_le_mul_of_nonneg_right h.Ns_20_ub bx.S10
    have k3 := mul_le_mul_of_nonneg_right hkA bx.A0
    have e : C.Hm20 * (C.Pq1_0 * m.W1 + C.ISq_0 * m.S1 + kA0 * m.A) + C.Hm21 * (C.Pq1_1 * m.W1 + C.ISq_1 * m.S1 + kA1 * m.A)
        + C.Hm22 * (C.Pq1_2 * m.W1 + C.ISq_2 * m.S1 + kA2 * m.A)
        = (C.Hm20 * C.Pq1_0 + C.Hm21 * C.Pq1_1 + C.Hm22 * C.Pq1_2) * m.W1
          + (C.Hm20 * C.ISq_0 + C.Hm21 * C.ISq_1 + C.Hm22 * C.ISq_2) * m.S1
          + (C.Hm20 * kA0 + C.Hm21 * kA1 + C.Hm22 * kA2) * m.A := by ring
    linarith
  have rB : |H20 v * (m.e10 - u10) + H21 v * (m.e11 - u11) + ischur v * (m.e12 - u12)|
      ≤ C.Nw_21 * m.W1 + C.Ns_21 * m.S1 + KvB * m.A := by
    have t := abs_dot3_le o.o_Hm20 o.o_Hm21 o.o_Hm22 wB0 wB1 wB2
    have k1 := mul_le_mul_of_nonneg_right h.Nw_21_ub bx.W0
    have k2 := mul_le_mul_of_nonneg_right h.Ns_21_ub bx.S10
    have k3 := mul_le_mul_of_nonneg_right hkB bx.A0
    have e : C.Hm20 * (C.Pc1_0 * m.W1 + C.ISc_0 * m.S1 + kB0 * m.A) + C.Hm21 * (C.Pc1_1 * m.W1 + C.ISc_1 * m.S1 + kB1 * m.A)
        + C.Hm22 * (C.Pc1_2 * m.W1 + C.ISc_2 * m.S1 + kB2 * m.A)
        = (C.Hm20 * C.Pc1_0 + C.Hm21 * C.Pc1_1 + C.Hm22 * C.Pc1_2) * m.W1
          + (C.Hm20 * C.ISc_0 + C.Hm21 * C.ISc_1 + C.Hm22 * C.ISc_2) * m.S1
          + (C.Hm20 * kB0 + C.Hm21 * kB1 + C.Hm22 * kB2) * m.A := by ring
    linarith
  have hs0 : 0 ≤ C.fac * τ := by
    have := (abs_nonneg m.a).trans n0
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact this) h.d_pos0
  have fbk : |m.a * (H20 v * (m.e00 - u00) + H21 v * (m.e01 - u01) + ischur v * (m.e02 - u02))
      + m.b * (H20 v * (m.e10 - u10) + H21 v * (m.e11 - u11) + ischur v * (m.e12 - u12))|
      ≤ C.fac * τ * (C.n1_2 * m.W1 + C.n3_2 * m.S1 + nv * m.A) := by
    have e1 := abs_add_le (m.a * (H20 v * (m.e00 - u00) + H21 v * (m.e01 - u01) + ischur v * (m.e02 - u02)))
      (m.b * (H20 v * (m.e10 - u10) + H21 v * (m.e11 - u11) + ischur v * (m.e12 - u12)))
    rw [abs_mul, abs_mul] at e1
    have d0p := h.d_pos0.le
    have d1p := h.d_pos1.le
    have p0 := mul_le_mul n0 rA (abs_nonneg _) (mul_nonneg hs0 d0p)
    have p1 := mul_le_mul n1 rB (abs_nonneg _) (mul_nonneg hs0 d1p)
    have q1 := mul_le_mul_of_nonneg_right h.n1_2_ub bx.W0
    have q3 := mul_le_mul_of_nonneg_right h.n3_2_ub bx.S10
    have e : C.fac * τ * C.d0 * (C.Nw_20 * m.W1 + C.Ns_20 * m.S1 + KvA * m.A)
        + C.fac * τ * C.d1 * (C.Nw_21 * m.W1 + C.Ns_21 * m.S1 + KvB * m.A)
        = C.fac * τ * ((C.Nw_20 * C.d0 + C.Nw_21 * C.d1 + 0 * C.d2) * m.W1
          + (C.Ns_20 * C.d0 + C.Ns_21 * C.d1 + 0 * C.d2) * m.S1 + nv * m.A) := by rw [hnv]; ring
    have q : (C.Nw_20 * C.d0 + C.Nw_21 * C.d1 + 0 * C.d2) * m.W1
          + (C.Ns_20 * C.d0 + C.Ns_21 * C.d1 + 0 * C.d2) * m.S1 + nv * m.A
        ≤ C.n1_2 * m.W1 + C.n3_2 * m.S1 + nv * m.A := by linarith
    have := mul_le_mul_of_nonneg_left q hs0
    linarith
  -- the other pieces of t_2
  have ts : |H20 v * m.s0 + H21 v * m.s1 + ischur v * m.s2| ≤ (C.Hm20 * C.kap0_0 + C.Hm21 * C.kap1_0 + C.Hm22 * C.kap2_0) * m.S0 + (C.Hm20 * C.kap0_1 + C.Hm21 * C.kap1_1 + C.Hm22 * C.kap2_1) * m.S1 + (C.Hm20 * C.kap0_2 + C.Hm21 * C.kap1_2 + C.Hm22 * C.kap2_2) * m.S2 + (C.Hm20 * C.kap0_3 + C.Hm21 * C.kap1_3 + C.Hm22 * C.kap2_3) * m.S3 := by
    have t := abs_dot3_le o.o_Hm20 o.o_Hm21 o.o_Hm22 Sp.s0 Sp.s1 Sp.s2
    exact t.trans (le_of_eq (by ring))
  have tf : |H20 v * m.f0 + H21 v * m.f1 + ischur v * m.f2| ≤ C.cF2 * m.Fn :=
    forc_comp (P.forc _ _ _) o.o_fv2.2 h.cF2_n h.cF2_sq bx.F0
  -- the identity
  have hx : m.β - Lin2 v m - la2 + ELoop v m u00 u01 u02 u10 u11 u12
      = (H20 v * m.s0 + H21 v * m.s1 + ischur v * m.s2) + (H20 v * m.f0 + H21 v * m.f1 + ischur v * m.f2)
        + (Psi2 v m - la2)
        - (m.a * (H20 v * (m.e00 - u00) + H21 v * (m.e01 - u01) + ischur v * (m.e02 - u02))
          + m.b * (H20 v * (m.e10 - u10) + H21 v * (m.e11 - u11) + ischur v * (m.e12 - u12))) := by
    unfold ELoop; unfold EH20 EH21 EH22 at hx2; linear_combination hx2
  rw [hx]
  -- the feedback expanded
  have Q0 : 0 ≤ m.Q := sq_nonneg _
  set gp := (C.n1_2 * 0.001 + C.n3_2 * 0.02 + nv * 0.001) * C.fac with hgp
  have nvp : 0 ≤ nv := by rw [hnv]; exact add_nonneg (mul_nonneg hKA h.d_pos0.le) (mul_nonneg hKB h.d_pos1.le)
  have Rp : 0 ≤ C.tauQ * m.Q + C.tauP * m.Fn + (C.tauSU0 * m.S0 + C.tauSU1 * m.S1 + C.tauSU2 * m.S2 + C.tauSU3 * m.S3)
      + C.tauLU * (m.al * m.S0) := by
    have := mul_nonneg h.tauQ_nn Q0
    have := mul_nonneg h.tauP_nn bx.F0
    have := mul_nonneg h.tauLU_nn (mul_nonneg bx.al0 bx.S00)
    have := mul_nonneg h.tauSU0_nn bx.S00
    have := mul_nonneg h.tauSU1_nn bx.S10
    have := mul_nonneg h.tauSU2_nn bx.S20
    have := mul_nonneg h.tauSU3_nn bx.S30
    linarith
  have fe := fb_lead (n1 := C.n1_2) (n3 := C.n3_2) (nv := nv) (al := m.al) (W := m.W1) (A := m.A) (S1 := m.S1)
    (fac := C.fac) (tA0 := C.tauA0) (tA1 := C.tauA1)
    (R := C.tauQ * m.Q + C.tauP * m.Fn + (C.tauSU0 * m.S0 + C.tauSU1 * m.S1 + C.tauSU2 * m.S2 + C.tauSU3 * m.S3)
      + C.tauLU * (m.al * m.S0))
    h.n1_2_nn h.n3_2_nn nvp bx.al0 bx.W0 bx.A0 bx.S10 h.fac_nn h.tauA1_nn Rp h.tauA0_nn bx.alM bx.WM bx.AM bx.S1M
  have eτ : C.fac * τ * (C.n1_2 * m.W1 + C.n3_2 * m.S1 + nv * m.A)
      = C.fac * (C.tauA0 * m.A + C.tauA1 * (m.al * m.A) + (C.tauQ * m.Q + C.tauP * m.Fn
        + (C.tauSU0 * m.S0 + C.tauSU1 * m.S1 + C.tauSU2 * m.S2 + C.tauSU3 * m.S3) + C.tauLU * (m.al * m.S0)))
        * (C.n1_2 * m.W1 + C.n3_2 * m.S1 + nv * m.A) := by rw [hτ]; ring
  rw [eτ] at fbk
  -- group comparisons
  have gle : gp ≤ C.gam2 := hG1
  have gpn : 0 ≤ gp := by rw [hgp]; have := h.n1_2_nn; have := h.n3_2_nn; have := h.fac_nn; positivity
  have dl := dl_le h
  have qb := qb_le h bx hKA hKB hG1 hG2
  rw [← hnv] at qb; rw [← hgp] at qb
  have aA := mul_nonneg bx.al0 bx.A0
  have aS := mul_nonneg bx.al0 bx.S00
  have cP := cP_le h bx gle
  have sf : ∀ {c t s : ℝ}, c + C.gam2 * t ≤ s → 0 ≤ t → ∀ {S : ℝ}, 0 ≤ S → c * S + gp * (t * S) ≤ s * S :=
    fun hs ht _ hS => sf_le gle hs ht hS
  have k0 := sf h.SFb0_ub h.tauSU0_nn bx.S00
  have k1 := sf h.SFb1_ub h.tauSU1_nn bx.S10
  have k2 := sf h.SFb2_ub h.tauSU2_nn bx.S20
  have k3 := sf h.SFb3_ub h.tauSU3_nn bx.S30
  have kl := sf h.SFbal_ub h.tauLU_nn aS
  have c0 := mul_le_mul_of_nonneg_right h.cstU2_0_ub bx.S00
  have c1 := mul_le_mul_of_nonneg_right h.cstU2_1_ub bx.S10
  have c2 := mul_le_mul_of_nonneg_right h.cstU2_2_ub bx.S20
  have c3 := mul_le_mul_of_nonneg_right h.cstU2_3_ub bx.S30
  have dlA := mul_le_mul_of_nonneg_right dl bx.A0
  unfold nlS20 nlS21 nlS22 at hn2
  have a1 := abs_sub (((H20 v * m.s0 + H21 v * m.s1 + ischur v * m.s2) + (H20 v * m.f0 + H21 v * m.f1 + ischur v * m.f2))
    + (Psi2 v m - la2)) (m.a * (H20 v * (m.e00 - u00) + H21 v * (m.e01 - u01) + ischur v * (m.e02 - u02))
          + m.b * (H20 v * (m.e10 - u10) + H21 v * (m.e11 - u11) + ischur v * (m.e12 - u12)))
  have a2 := abs_add_le ((H20 v * m.s0 + H21 v * m.s1 + ischur v * m.s2) + (H20 v * m.f0 + H21 v * m.f1 + ischur v * m.f2))
    (Psi2 v m - la2)
  have a3 := abs_add_le (H20 v * m.s0 + H21 v * m.s1 + ischur v * m.s2) (H20 v * m.f0 + H21 v * m.f1 + ischur v * m.f2)
  have eR : gp * (C.tauQ * m.Q + C.tauP * m.Fn + (C.tauSU0 * m.S0 + C.tauSU1 * m.S1 + C.tauSU2 * m.S2 + C.tauSU3 * m.S3)
      + C.tauLU * (m.al * m.S0)) = gp * (C.tauQ * m.Q) + gp * (C.tauP * m.Fn) + gp * (C.tauSU0 * m.S0)
        + gp * (C.tauSU1 * m.S1) + gp * (C.tauSU2 * m.S2) + gp * (C.tauSU3 * m.S3) + gp * (C.tauLU * (m.al * m.S0)) := by
    ring
  rw [← hgp] at fe
  linarith

/-- info: 'CWFlow.Hairclip.ModM.rest_lead_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rest_lead_U

end CWFlow.Hairclip.ModM
