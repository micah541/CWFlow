import CWFlow.Hairclip.ModM.E0State
import CWFlow.Hairclip.ModM.E0Alg

/-!
# Unit M (M3b): **`E0_mod` in hair form, proved** — `E0_mod_hair2_statement` (with `NumModFF`, RM5 F-1)

`E0_mod_hair_statement` (`E02Hair.lean`) has no hypothesis that splits the `E`-loop into its `α`-lead and its
`w`-part at certificate size (RM5 F-1); `E0_mod_hair2_statement` is that statement with `NumModFF S D modC` added
(nothing else changed). Route (`E0_LEMMA_v4c_v44.tex` (i)–(v), gate 2 `lean_wp/UNITM_M3b/tools/gate2.py`):

* `β = Lin_β + λ_β − EL + R′`, `|R′| ≤ β₀^d A + q_B Q + BT_s + β_F F_n` (`beta_state`, lead-exact row);
* `⟨χM, w̃⟩ = −β⟨g₀, w̃⟩ − 2αβ⟨χĥ₂, w̃⟩ + a⟨χA₁(u), w̃⟩ + b⟨χB₁(u), w̃⟩` (constraints kill `f₁, f₂`);
* `χA₁(u) = −αg_A + r_A + d_A`, `χB₁(u) = αg_B + r_B + d_B`; `(a, b) = y + d` (`y` the 2×2 lead, `d` by `ModFine`);
* the lead `α[−y₁⟨g_A,w̃⟩ + y₂⟨g_B,w̃⟩ + c₁₃y₁⟨g₀,w̃⟩ + c₂₃y₂⟨g₀,w̃⟩]` by `NumModE0.qfull` at the clipped `(c₁₃, c₂₃)`,
  the excess by `exn·Y_lead`; `⟨g₀, w̃⟩` by `proj123` (`N3P`); `−H₃₃⟨w̃,u₃⟩⟨g₀,w̃⟩` by `rank1`;
* the closed facts `E0Num.g_*`; the last step to `PI3` directly by `step_E0` (no `NEEDE`, RM5 F-2, F-3).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S
open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- **`E0_mod`, hair form with `NumModFF`** (`E0_mod_hair_statement` + `NumModFF S D modC`). -/
def E0_mod_hair2_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup),
    ModHyp S D modC eiC e02C B α a b β w → NumModE0 S D modC → NumModFF S D modC → SupHyp w P → EIBox S α w →
      ipRho S (pMod S D α a b β w) (wTilde S w) + ipRho S (pForc S D α) (wTilde S w)
        ≤ rhsE0mod e02C eiC |α| (normsOf S w) P

variable {S : Shrinker} {D : SlowData}

/-- Clipping into a box. -/
theorem clip_mem {x lo hi e : ℝ} (he : 0 ≤ e) (hlh : lo ≤ hi) (hl : lo - e ≤ x) (hu : x ≤ hi + e) :
    Mem (max lo (min x hi)) lo hi ∧ |x - max lo (min x hi)| ≤ e := by
  refine ⟨⟨le_max_left _ _, max_le hlh (min_le_right _ _)⟩, ?_⟩
  rcases le_total x lo with h1 | h1
  · rw [min_eq_left (h1.trans hlh), max_eq_left h1]; rw [abs_le]; constructor <;> linarith
  · rw [max_eq_right (le_min h1 hlh)]
    rcases le_total x hi with h2 | h2
    · rw [min_eq_left h2]; simp; linarith
    · rw [min_eq_right h2, abs_le]; constructor <;> linarith

/-- The `u₀`-parts at `w = 0` (`NumMod.EA*`, `EB*` at the zero state). -/
theorem u0parts {B : Finset ℝ} {α a b β : ℝ} {w : ℝ → ℝ} (H : ModHyp S D modC eiC e02C B α a b β w)
    (hα : |α| ≤ 2.5e-4) :
    |ipRho S (chiA0 S D α) (f1 S)| ≤ modC.e1_0 * |α| ∧ |ipRho S (chiA0 S D α) (f2 S)| ≤ modC.e1_1 * |α| ∧
    |ipRho S (chiB0 S D α) (f1 S)| ≤ modC.e2_0 * |α| ∧ |ipRho S (chiB0 S D α) (f2 S)| ≤ modC.e2_1 * |α| := by
  have hu : uOf D α (fun _ => (0 : ℝ)) = u0 D α := by funext y; simp [uOf]
  have eA : chiA1 S D α (fun _ => (0 : ℝ)) = chiA0 S D α := by funext x; simp only [chiA1, chiA0, hu]
  have eB : chiB1 S D α (fun _ => (0 : ℝ)) = chiB0 S D α := by funext x; simp only [chiB1, chiB0, hu]
  have hz : wTilde S (fun _ => (0 : ℝ)) = fun _ => 0 := by funext x; simp [wTilde]
  have hEB : EBox S α (fun _ => (0 : ℝ)) :=
    ⟨hα.trans (by norm_num), fun x _ => by norm_num, fun x _ => by norm_num⟩
  have hcd : ContDiffOn ℝ 1 (fun _ : ℝ => (0 : ℝ)) (Ioo (-1) 61) := contDiffOn_const
  have hst : ∀ x ∈ Icc S.xChi0 S.xChi1, |(fun _ : ℝ => (0 : ℝ)) x| ≤ 0 ∧ |deriv (fun _ : ℝ => (0 : ℝ)) x| ≤ 0 :=
    fun x _ => by simp
  have hn : (normsOf S (fun _ => (0 : ℝ))).W1 = 0 ∧ (normsOf S (fun _ => (0 : ℝ))).A = 0 := by
    simp [normsOf, shapeRhoSq, normRhoSq, hz]
  have hip : ∀ f : ℝ → ℝ, ipRho S (wTilde S (fun _ => (0 : ℝ))) f = 0 := fun f => by simp [ipRho, hz]
  have a0 := H.num.EA0 α _ 0 0 hEB hcd hst
  have a1 := H.num.EA1 α _ 0 0 hEB hcd hst
  have b0 := H.num.EB0 α _ 0 0 hEB hcd hst
  have b1 := H.num.EB1 α _ 0 0 hEB hcd hst
  rw [eA, hip, add_zero] at a0 a1
  rw [eB] at b0 b1
  simp only [eRow, hn.1, hn.2, mul_zero, zero_mul, add_zero] at a0 a1 b0 b1
  exact ⟨a0, a1, b0, b1⟩

/-- `‖a d_A + b d_B‖ ≤ |(a, b)|((1 + C_{A0} + C_{B0})A + (C_{A1} + C_{B1})W₁ₓ)` (the `w`-parts of `χA₁, χB₁`). -/
theorem dAB_norm {B : Finset ℝ} {α a b β : ℝ} {w : ℝ → ℝ} {P : EISup} (H : ModHyp S D modC eiC e02C B α a b β w)
    (hP : SupHyp w P) :
    nrm S (fun x => a * (chiA1 S D α w x - chiA0 S D α x) + b * (chiB1 S D α w x - chiB0 S D α x))
      ≤ Real.sqrt (a ^ 2 + b ^ 2) * ((1 + e02C.CA0 + e02C.CB0) * (normsOf S w).A
        + (e02C.CA1 + e02C.CB1) * W1X e02C (normsOf S w) P) := by
  have hlo := H.tipLo; have hhi := H.tipHi; have hr := H.reg; have hT := H.e0t
  have hag := H.agmin; have h0 := H.e0box; have hα : |α| ≤ 2.5e-4 := h0.1
  have gA1 := ga_chiA1 hlo hr hT hag h0 (S := S) (D := D)
  have gB1 := ga_chiB1 hlo hr hT hag h0 (S := S) (D := D)
  have gA0 := ga_chiA0 hlo hT hag hα (S := S) (D := D)
  have gB0 := ga_chiB0 hlo hT hag hα (S := S) (D := D)
  have gc : ∀ c : ℝ, GA S.xChi1 fun _ => c := fun c => ga_cont_global continuous_const
  set dA : ℝ → ℝ := fun x => chiA1 S D α w x - chiA0 S D α x
  set dB : ℝ → ℝ := fun x => chiB1 S D α w x - chiB0 S D α x
  have gg3 : GA S.xChi1 fun x => a * dA x + b * dB x := ((gc a).mul (gA1.sub gA0)).add ((gc b).mul (gB1.sub gB0))
  set s := Real.sqrt (a ^ 2 + b ^ 2)
  have ha : |a| ≤ s := Real.abs_le_sqrt (by nlinarith [sq_nonneg b])
  have hb : |b| ≤ s := Real.abs_le_sqrt (by nlinarith [sq_nonneg a])
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hW1 : nrm S (fun x => S.chi x * deriv w x) ≤ W1X e02C (normsOf S w) P := by
    have hN : NlJ.NlHyp S D (B := B) e02C α (w := w) := ⟨hlo, hhi, hr, hT, hag, h0⟩
    exact hN.chiw1_le hP hT e02Arith_hair
  have gw1 : GA S.xChi1 fun x => S.chi x * deriv w x := by
    have := ga_wj hlo hr 1 (by norm_num) (S := S)
    rw [iteratedDeriv_one] at this
    exact (ga_cont_global cont_chi).mul this
  have gwt : GA S.xChi1 (wTilde S w) := GA.of_cont (cont_wTilde hlo hr)
  have cA0 : 0 ≤ e02C.CA0 := by norm_num [e02C]
  have cA1 : 0 ≤ e02C.CA1 := by norm_num [e02C]
  have cB0 : 0 ≤ e02C.CB0 := by norm_num [e02C]
  have cB1 : 0 ≤ e02C.CB1 := by norm_num [e02C]
  set c := |a| * (1 + e02C.CA0) + |b| * e02C.CB0
  set d := |a| * e02C.CA1 + |b| * e02C.CB1
  have hc0 : 0 ≤ c := by positivity
  have hd0 : 0 ≤ d := by positivity
  have hpt : ∀ x ∈ Icc (0 : ℝ) S.xChi1, |a * dA x + b * dB x| ≤ c * |wTilde S w x| + d * |S.chi x * deriv w x| := by
    intro x hx
    obtain ⟨pA, pB⟩ := dAB_pt hlo hr hT h0 hx
    have t : |a * dA x + b * dB x| ≤ |a| * |dA x| + |b| * |dB x| := by
      calc |a * dA x + b * dB x| ≤ |a * dA x| + |b * dB x| := abs_add_le _ _
        _ = |a| * |dA x| + |b| * |dB x| := by rw [abs_mul, abs_mul]
    have t1 := mul_le_mul_of_nonneg_left pA (abs_nonneg a)
    have t2 := mul_le_mul_of_nonneg_left pB (abs_nonneg b)
    simp only [dA, dB] at t
    simp only [c, d]
    nlinarith
  have b3 := nrm_comb hhi hc0 hd0 gg3 gwt gw1 hpt
  rw [← normsA_eq] at b3
  have hA0 : 0 ≤ (normsOf S w).A := by rw [normsA_eq]; exact nrm_nonneg' _
  have hc1 : c ≤ s * (1 + e02C.CA0 + e02C.CB0) := by
    simp only [c]; nlinarith [mul_le_mul_of_nonneg_right ha (by linarith : (0 : ℝ) ≤ 1 + e02C.CA0),
      mul_le_mul_of_nonneg_right hb cB0]
  have hd1 : d ≤ s * (e02C.CA1 + e02C.CB1) := by
    simp only [d]; nlinarith [mul_le_mul_of_nonneg_right ha cA1, mul_le_mul_of_nonneg_right hb cB1]
  have hW0 : 0 ≤ nrm S (fun x => S.chi x * deriv w x) := nrm_nonneg' _
  have i1 := mul_le_mul_of_nonneg_right hc1 hA0
  have i2 := mul_le_mul hd1 hW1 hW0 (by positivity)
  nlinarith

/-- **The `β` part at the state** (`alg_beta` with the state facts). -/
theorem e0_beta_part {B : Finset ℝ} {α a b β : ℝ} {w : ℝ → ℝ} {P : EISup}
    (H : ModHyp S D modC eiC e02C B α a b β w) (E : NumModE0 S D modC) (F : NumModFF S D modC) (hP : SupHyp w P) :
    -β * ipRho S (g0 S D) (wTilde S w) - 2 * α * β * ipRho S (chiH2 S D) (wTilde S w)
      - ischur (gvOf S D (0, 0, 0)) * (a * -ipRho S (chiA0 S D α) D.f3 + b * -ipRho S (chiB0 S D α) D.f3)
        * ipRho S (g0 S D) (wTilde S w)
      ≤ (e02C.N3P * e02C.OFFD + modC.kIshi * (1 / 2 * (e02C.EPS1 * e02C.N3E2 + e02C.XU3))) * (normsOf S w).A ^ 2
        + modC.mI2 * e02C.N3P * (|α| * (normsOf S w).A ^ 2)
        + (eiC.BETA0_dlead * (normsOf S w).A + eiC.QB * Qs (normsOf S w) + BTs eiC |α| P + eiC.BETAF * Fn eiC |α|)
          * (e02C.N3P * (normsOf S w).A)
        + |α| * (e02C.H12AB * Real.sqrt (a ^ 2 + b ^ 2)
          + e02C.H12B * (BTx eiC |α| (normsOf S w) P + eiC.BETAF * Fn eiC |α|)) * (normsOf S w).A
        + |α| * (BTx eiC |α| (normsOf S w) P + eiC.BETAF * Fn eiC |α|) * e02C.HOB * (normsOf S w).A := by
  have hlo := H.tipLo; have hhi := H.tipHi; have hr := H.reg; have ht := H.tip
  have h0 := H.e0box; have hα : |α| ≤ 2.5e-4 := h0.1
  have h := modArith_hair
  obtain ⟨G', sp, la, hla, hR⟩ := beta_state H F hP hα
  have o := sp.gram.out h
  have sc : SpecClass S (wTilde S w) := specClass_wTilde hlo hhi hr ht
  have hc := H.cons
  have nG : nrm S (wTilde S w) = (normsOf S w).A := (normsA_eq w).symm
  have gG : GA S.xChi1 (wTilde S w) := GA.of_cont (cont_wTilde hlo hr)
  have hq0 : |ipRho S (g0 S D) (wTilde S w)| ≤ e02C.N3P * (normsOf S w).A := by
    have := H.spec.proj123 _ sc hc; rwa [nG] at this
  have hA0 : 0 ≤ (normsOf S w).A := by rw [← nG]; exact nrm_nonneg' _
  -- rank one
  obtain ⟨u3', hu3', hn', hii', hm'⟩ := H.num.u3
  obtain ⟨u3, hu3, hn, hX⟩ := H.spec.u3res
  have sg := specClass_g0 (D := D) hlo hhi
  have hX' : |ipRho S u3' (g0 S D)| ≤ e02C.XU3 := by
    have e1 := hu3 _ sg; have e2 := hu3' _ sg
    have : ipRho S (g0 S D) u3' = ipRho S (g0 S D) u3 := by linarith
    rw [ipRho_comm, this, ipRho_comm]; exact hX
  have hl2 : (mOf S D α a b β w P).l2 = ipRho S (wTilde S w) u3' := by
    show ipRho S (LAt S (wTilde S w)) D.f3 = _
    rw [hu3' _ sc, hc.2.2, mul_zero, add_zero]
  have hEPS : (0 : ℝ) < e02C.EPS1 := by norm_num [e02C]
  have hN3 : (0 : ℝ) < e02C.N3E2 := by norm_num [e02C]
  have rk := rank1 hhi gG ga_g0 hii' hm' hEPS hN3 hn' H.spec.g0norm hX'
  rw [nG] at rk
  -- the other facts
  obtain ⟨p0, p1, p2, p3⟩ := u0parts H hα
  have hm := sp.pcs
  have hMB := modBounds_holds S D B α a b β w P H hP hα
  have hh0w : |ipRho S (chiH2 S D) (wTilde S w)| ≤ e02C.NH2R * (normsOf S w).A := by
    have := ipRho_cs hhi (ga_chiH2 (S := S) (D := D)) gG
    rw [nG] at this; exact this.trans (mul_le_mul_of_nonneg_right H.e0n.nh2r hA0)
  have he22 : |2 * α * ipRho S (chiH2 S D) D.f3| ≤ 2 * |α| * modC.h2chi := by
    rw [abs_mul, abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left E.h2c (by positivity)
  have hbt : |β| ≤ BTx eiC |α| (normsOf S w) P + eiC.BETAF * Fn eiC |α| := hMB.2
  set m := mOf S D α a b β w P with hmd
  set v := gvOf S D G' with hvd
  have hrk : -(m.l2 * ipRho S (g0 S D) (wTilde S w))
      ≤ 1 / 2 * (e02C.EPS1 * e02C.N3E2 + e02C.XU3) * (normsOf S w).A ^ 2 := by rw [hl2]; exact rk
  have r := alg_beta (α := α) (a := a) (b := b) (β := β) (al := |α|) (A := (normsOf S w).A)
    (q0 := ipRho S (g0 S D) (wTilde S w)) (h0w := ipRho S (chiH2 S D) (wTilde S w))
    (l0 := m.l0) (l1 := m.l1) (l2 := m.l2) (la := la) (H20 := H20 v) (H21 := H21 v) (isc := ischur v)
    (u00 := -ipRho S (chiA0 S D α) (f1 S)) (u01 := -ipRho S (chiA0 S D α) (f2 S))
    (u10 := -ipRho S (chiB0 S D α) (f1 S)) (u11 := -ipRho S (chiB0 S D α) (f2 S))
    (u02 := -ipRho S (chiA0 S D α) D.f3) (u12 := -ipRho S (chiB0 S D α) D.f3)
    (e20 := m.e20) (e21 := m.e21) (e22 := m.e22)
    (RB := eiC.BETA0_dlead * (normsOf S w).A + eiC.QB * Qs (normsOf S w) + BTs eiC |α| P + eiC.BETAF * Fn eiC |α|)
    (bt := BTx eiC |α| (normsOf S w) P + eiC.BETAF * Fn eiC |α|)
    rfl hA0 hq0 (OFFD_thm h sp.gram sp.box sp.pcs) hrk (le_trans (by norm_num [modC]) o.o_H22.1) o.o_H22.2 hla
    hR o.o_Hm20 o.o_Hm21
    (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg]) hm.E20 hm.E21 he22 hh0w hbt
  exact r


/-- **The `(a, b)` part at the state** (`alg_lead` with the state facts; `d = (a, b) − y` exported). -/
theorem e0_lead_part {B : Finset ℝ} {α a b β : ℝ} {w : ℝ → ℝ} {P : EISup}
    (H : ModHyp S D modC eiC e02C B α a b β w) (E : NumModE0 S D modC) (hP : SupHyp w P) :
    ∃ dn : ℝ, 0 ≤ dn ∧
      dn ≤ (e02C.DAB + eiC.CAB0_dlead + eiC.MAB * |α|) * (normsOf S w).A + eiC.QAB * Qs (normsOf S w)
        + ABs eiC |α| P + eiC.PHIAB * Fn eiC |α| ∧
      ischur (gvOf S D (0, 0, 0)) * (a * -ipRho S (chiA0 S D α) D.f3 + b * -ipRho S (chiB0 S D α) D.f3)
          * ipRho S (g0 S D) (wTilde S w)
        + a * (-α * ipRho S (gA S D) (wTilde S w) + 1 * ipRho S (fun x => chiA0 S D α x + α * gA S D x) (wTilde S w)
          + 1 * ipRho S (fun x => chiA1 S D α w x - chiA0 S D α x) (wTilde S w))
        + b * (α * ipRho S (gB S D) (wTilde S w) + 1 * ipRho S (fun x => chiB0 S D α x - α * gB S D x) (wTilde S w)
          + 1 * ipRho S (fun x => chiB1 S D α w x - chiB0 S D α x) (wTilde S w))
      ≤ |α| * (modC.Qfull * (normsOf S w).A ^ 2)
        + |α| * (modC.exn * (modC.Ylead * (normsOf S w).A)) * (e02C.N3P * (normsOf S w).A)
        + |α| * dn * (e02C.GABN + e02C.LOOPC) * (normsOf S w).A
        + modC.kIshi * rnP * e02C.N3P * modC.Ylead * (|α| ^ 2 * (normsOf S w).A ^ 2)
        + Real.sqrt (a ^ 2 + b ^ 2) * (|α| ^ 2 * (e02C.RA2 + e02C.RB2)) * (normsOf S w).A
        + Real.sqrt (a ^ 2 + b ^ 2) * ((1 + e02C.CA0 + e02C.CB0) * (normsOf S w).A
          + (e02C.CA1 + e02C.CB1) * W1X e02C (normsOf S w) P) * (normsOf S w).A := by
  have hlo := H.tipLo; have hhi := H.tipHi; have hr := H.reg; have ht := H.tip; have hT := H.e0t
  have hag := H.agmin; have h0 := H.e0box; have hα : |α| ≤ 2.5e-4 := h0.1
  have h := modArith_hair
  obtain ⟨n0, n1, n2, n3⟩ := supHyp_nonneg hP
  obtain ⟨G', sp, -⟩ := pieces_of_hyp H (stripSup_of hlo hhi H.valid hP) (le_min n0 (by norm_num))
    (min_le_right _ _) (le_min n1 (by norm_num)) (min_le_right _ _) (le_min n2 (by norm_num)) (min_le_right _ _) n3
  have o := sp.gram.out h
  set v := gvOf S D G' with hvd
  set m := msOf S D α a b β w (min P.S0s 0.02) (min P.sI1r 0.02) (min P.sI2r 0.02) P.supv2 with hmd
  have sc : SpecClass S (wTilde S w) := specClass_wTilde hlo hhi hr ht
  have hc := H.cons
  have nG : nrm S (wTilde S w) = (normsOf S w).A := (normsA_eq w).symm
  have sqG : normRhoSq S (wTilde S w) = (normsOf S w).A ^ 2 := normRhoSq_eq_A S w hhi
  have gG : GA S.xChi1 (wTilde S w) := GA.of_cont (cont_wTilde hlo hr)
  have hq0 : |ipRho S (g0 S D) (wTilde S w)| ≤ e02C.N3P * (normsOf S w).A := by
    have := H.spec.proj123 _ sc hc; rwa [nG] at this
  have hA0 : 0 ≤ (normsOf S w).A := by rw [← nG]; exact nrm_nonneg' _
  have gc : ∀ c : ℝ, GA S.xChi1 fun _ => c := fun c => ga_cont_global continuous_const
  have gf3 : GA S.xChi1 D.f3 := ga_cont_global H.f3c
  have gA0 := ga_chiA0 hlo hT hag hα (S := S) (D := D)
  have gB0 := ga_chiB0 hlo hT hag hα (S := S) (D := D)
  have gA1 := ga_chiA1 hlo hr hT hag h0 (S := S) (D := D)
  have gB1 := ga_chiB1 hlo hr hT hag h0 (S := S) (D := D)
  have ggA : GA S.xChi1 (gA S D) := ga_gA
  have ggB : GA S.xChi1 (gB S D) := ga_gB
  set rAf : ℝ → ℝ := fun x => chiA0 S D α x + α * gA S D x with hrAf
  set rBf : ℝ → ℝ := fun x => chiB0 S D α x - α * gB S D x with hrBf
  set dAf : ℝ → ℝ := fun x => chiA1 S D α w x - chiA0 S D α x with hdAf
  set dBf : ℝ → ℝ := fun x => chiB1 S D α w x - chiB0 S D α x with hdBf
  have grA : GA S.xChi1 rAf := gA0.add ((gc α).mul ggA)
  have grB : GA S.xChi1 rBf := gB0.sub ((gc α).mul ggB)
  have gdA : GA S.xChi1 dAf := gA1.sub gA0
  have gdB : GA S.xChi1 dBf := gB1.sub gB0
  have eA3 : ipRho S (chiA0 S D α) D.f3 = -α * ipRho S (gA S D) D.f3 + 1 * ipRho S rAf D.f3 + 0 * ipRho S dAf D.f3 := by
    rw [← ipRho_lin3 hhi ggA grA gdA gf3]; congr 1; funext x; simp only [hrAf]; ring
  have eB3 : ipRho S (chiB0 S D α) D.f3 = α * ipRho S (gB S D) D.f3 + 1 * ipRho S rBf D.f3 + 0 * ipRho S dBf D.f3 := by
    rw [← ipRho_lin3 hhi ggB grB gdB gf3]; congr 1; funext x; simp only [hrBf]; ring
  -- y and d
  have hdet : detM v ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num [modC]) o.o_det.1)
  set y1 := Mi00 v * m.l0 + Mi01 v * m.l1 with hy1d
  set y2 := Mi01 v * m.l0 + Mi11 v * m.l1 with hy2d
  have k00 := MMi00 hdet; have k01 := MMi01 hdet; have k10 := MMi10 hdet; have k11 := MMi11 hdet
  have e00 : v.m00 = ipRho S (f1 S) (f1 S) := rfl
  have e01 : v.m01 = ipRho S (f1 S) (f2 S) := rfl
  have e11 : v.m11 = ipRho S (f2 S) (f2 S) := rfl
  have el0 : m.l0 = ipRho S (LAt S (wTilde S w)) (f1 S) := rfl
  have el1 : m.l1 = ipRho S (LAt S (wTilde S w)) (f2 S) := rfl
  rw [e00, e01] at k00 k01; rw [e01, e11] at k10 k11
  have hy1 : y1 * ipRho S (f1 S) (f1 S) + y2 * ipRho S (f2 S) (f1 S) = ipRho S (LAt S (wTilde S w)) (f1 S) := by
    rw [ipRho_comm S (f2 S) (f1 S), ← el0]; linear_combination m.l0 * k00 + m.l1 * k01
  have hy2 : y1 * ipRho S (f1 S) (f2 S) + y2 * ipRho S (f2 S) (f2 S) = ipRho S (LAt S (wTilde S w)) (f2 S) := by
    rw [← el1]; linear_combination m.l0 * k10 + m.l1 * k11
  have hYn : Real.sqrt (y1 ^ 2 + y2 ^ 2) ≤ modC.Ylead * (normsOf S w).A := y_norm_le h sp.gram sp.pcs hA0
  have hFine := (modFine_holds S D B α a b β w P y1 y2 H hP hα hy1 hy2).2
  refine ⟨Real.sqrt ((a - y1) ^ 2 + (b - y2) ^ 2), Real.sqrt_nonneg _, hFine, ?_⟩
  -- the clipped coefficients
  have egA : v.gA = ipRho S (gA S D) D.f3 := rfl
  have egB : v.gB = ipRho S (gB S D) D.f3 := rfl
  have m13 := clip_mem h.ex13_n (by norm_num [modC]) (h.ex13_l.trans o.o_c13t.1) (o.o_c13t.2.trans h.ex13_u)
  have m23 := clip_mem h.ex23_n (by norm_num [modC]) (h.ex23_l.trans o.o_c23t.1) (o.o_c23t.2.trans h.ex23_u)
  have Q8 := E.qfull _ sc hc y1 y2 hy1 hy2 _ _ m13.1 m23.1
  rw [sqG] at Q8
  -- gabn
  set d1 := a - y1
  set d2 := b - y2
  have hgabn : |-d1 * ipRho S (gA S D) (wTilde S w) + d2 * ipRho S (gB S D) (wTilde S w)|
      ≤ e02C.GABN * Real.sqrt (d1 ^ 2 + d2 ^ 2) * (normsOf S w).A := by
    have e : -d1 * ipRho S (gA S D) (wTilde S w) + d2 * ipRho S (gB S D) (wTilde S w)
        = ipRho S (fun x => -d1 * gA S D x + d2 * gB S D x) (wTilde S w) := by
      rw [ipRho_add hhi ((gc _).mul ggA) ((gc _).mul ggB) gG, ipRho_cmul, ipRho_cmul]
    rw [e]
    refine (ipRho_cs hhi (((gc _).mul ggA).add ((gc _).mul ggB)) gG).trans ?_
    rw [nG]
    have := H.e0n.gabn (-d1) d2
    rw [neg_sq] at this
    exact mul_le_mul_of_nonneg_right this hA0
  -- remainders
  have nf3 : nrm S D.f3 ≤ modC.nf3 := H.num.nf3
  have hrA : nrm S rAf ≤ e02C.RA2 * |α| ^ 2 := by rw [sq_abs]; exact H.e0n.ra2 α hα
  have hrB : nrm S rBf ≤ e02C.RB2 * |α| ^ 2 := by rw [sq_abs]; exact H.e0n.rb2 α hα
  have nn := nrm_nonneg' (S := S)
  have hrA3 : |ipRho S rAf D.f3| ≤ e02C.RA2 * |α| ^ 2 * modC.nf3 :=
    (ipRho_cs hhi grA gf3).trans (mul_le_mul hrA nf3 (nn _) ((nn _).trans hrA))
  have hrB3 : |ipRho S rBf D.f3| ≤ e02C.RB2 * |α| ^ 2 * modC.nf3 :=
    (ipRho_cs hhi grB gf3).trans (mul_le_mul hrB nf3 (nn _) ((nn _).trans hrB))
  have hrAG : |ipRho S rAf (wTilde S w)| ≤ e02C.RA2 * |α| ^ 2 * (normsOf S w).A := by
    have := ipRho_cs hhi grA gG; rw [nG] at this; exact this.trans (mul_le_mul_of_nonneg_right hrA hA0)
  have hrBG : |ipRho S rBf (wTilde S w)| ≤ e02C.RB2 * |α| ^ 2 * (normsOf S w).A := by
    have := ipRho_cs hhi grB gG; rw [nG] at this; exact this.trans (mul_le_mul_of_nonneg_right hrB hA0)
  have hdAB : |a * ipRho S dAf (wTilde S w) + b * ipRho S dBf (wTilde S w)|
      ≤ Real.sqrt (a ^ 2 + b ^ 2) * ((1 + e02C.CA0 + e02C.CB0) * (normsOf S w).A
        + (e02C.CA1 + e02C.CB1) * W1X e02C (normsOf S w) P) * (normsOf S w).A := by
    have e : a * ipRho S dAf (wTilde S w) + b * ipRho S dBf (wTilde S w)
        = ipRho S (fun x => a * dAf x + b * dBf x) (wTilde S w) := by
      rw [ipRho_add hhi ((gc _).mul gdA) ((gc _).mul gdB) gG, ipRho_cmul, ipRho_cmul]
    rw [e]
    refine (ipRho_cs hhi (((gc _).mul gdA).add ((gc _).mul gdB)) gG).trans ?_
    rw [nG]
    exact mul_le_mul_of_nonneg_right (dAB_norm H hP) hA0
  have r := alg_lead (α := α) (a := a) (b := b) (al := |α|) (A := (normsOf S w).A)
    (q0 := ipRho S (g0 S D) (wTilde S w)) (gAG := ipRho S (gA S D) (wTilde S w))
    (gBG := ipRho S (gB S D) (wTilde S w)) (rAG := ipRho S rAf (wTilde S w)) (rBG := ipRho S rBf (wTilde S w))
    (dAG := ipRho S dAf (wTilde S w)) (dBG := ipRho S dBf (wTilde S w)) (isc := ischur v)
    (gA3 := ipRho S (gA S D) D.f3) (gB3 := ipRho S (gB S D) D.f3) (rA3 := ipRho S rAf D.f3)
    (rB3 := ipRho S rBf D.f3) (u02 := -ipRho S (chiA0 S D α) D.f3) (u12 := -ipRho S (chiB0 S D α) D.f3)
    (y1 := y1) (y2 := y2) (W1X := W1X e02C (normsOf S w) P)
    rfl hA0 hα hq0 (le_trans (by norm_num [modC]) o.o_H22.1) o.o_H22.2
    (by rw [eA3]; ring) (by rw [eB3]; ring) Q8 m13.2 m23.2 hYn hgabn o.o_e13m o.o_e23m hrA3 hrB3 hrAG hrBG hdAB
  exact r

/-- **`E0_mod`, hair form with `NumModFF`, proved.** -/
theorem E0_mod_hair2 : E0_mod_hair2_statement := by
  intro S D B α a b β w P H E F hP _
  have hlo := H.tipLo; have hhi := H.tipHi; have hr := H.reg; have hT := H.e0t
  have hag := H.agmin; have h0 := H.e0box; have hα : |α| ≤ 2.5e-4 := h0.1
  have bP := e0_beta_part H E F hP
  obtain ⟨dn, dn0, hdn, lP⟩ := e0_lead_part H E hP
  have gG : GA S.xChi1 (wTilde S w) := GA.of_cont (cont_wTilde hlo hr)
  have hc := H.cons
  have nG : nrm S (wTilde S w) = (normsOf S w).A := (normsA_eq w).symm
  have hA0 : 0 ≤ (normsOf S w).A := by rw [← nG]; exact nrm_nonneg' _
  have gc : ∀ c : ℝ, GA S.xChi1 fun _ => c := fun c => ga_cont_global continuous_const
  have gA0 := ga_chiA0 hlo hT hag hα (S := S) (D := D)
  have gB0 := ga_chiB0 hlo hT hag hα (S := S) (D := D)
  have gA1 := ga_chiA1 hlo hr hT hag h0 (S := S) (D := D)
  have gB1 := ga_chiB1 hlo hr hT hag h0 (S := S) (D := D)
  have ggA : GA S.xChi1 (gA S D) := ga_gA
  have ggB : GA S.xChi1 (gB S D) := ga_gB
  have grA : GA S.xChi1 (fun x => chiA0 S D α x + α * gA S D x) := gA0.add ((gc α).mul ggA)
  have grB : GA S.xChi1 (fun x => chiB0 S D α x - α * gB S D x) := gB0.sub ((gc α).mul ggB)
  have gdA : GA S.xChi1 (fun x => chiA1 S D α w x - chiA0 S D α x) := gA1.sub gA0
  have gdB : GA S.xChi1 (fun x => chiB1 S D α w x - chiB0 S D α x) := gB1.sub gB0
  have eQA : ipRho S (chiA1 S D α w) (wTilde S w)
      = -α * ipRho S (gA S D) (wTilde S w) + 1 * ipRho S (fun x => chiA0 S D α x + α * gA S D x) (wTilde S w)
        + 1 * ipRho S (fun x => chiA1 S D α w x - chiA0 S D α x) (wTilde S w) := by
    rw [← ipRho_lin3 hhi ggA grA gdA gG]; congr 1; funext x; ring
  have eQB : ipRho S (chiB1 S D α w) (wTilde S w)
      = α * ipRho S (gB S D) (wTilde S w) + 1 * ipRho S (fun x => chiB0 S D α x - α * gB S D x) (wTilde S w)
        + 1 * ipRho S (fun x => chiB1 S D α w x - chiB0 S D α x) (wTilde S w) := by
    rw [← ipRho_lin3 hhi ggB grB gdB gG]; congr 1; funext x; ring
  have e1G : ipRho S (f1 S) (wTilde S w) = 0 := by rw [ipRho_comm]; exact hc.1
  have e2G : ipRho S (f2 S) (wTilde S w) = 0 := by rw [ipRho_comm]; exact hc.2.1
  rw [ipRho_pMod hlo hhi hr hT hag h0 a b β gG, e1G, e2G, eQA, eQB]
  -- forcing
  have gF : GA S.xChi1 (pForc S D α) := (ga_cont_global cont_chi).mul (GA.of_cont (cont_PhiF hlo hT hag h0))
  have hFn := hFn_of H hα
  have hFn0 : 0 ≤ Fn eiC |α| := (nrm_nonneg' _).trans hFn
  have F0 : ipRho S (pForc S D α) (wTilde S w) ≤ Fn eiC |α| * (normsOf S w).A := by
    have := ipRho_cs hhi gF gG; rw [nG] at this
    exact (le_abs_self _).trans (this.trans (mul_le_mul_of_nonneg_right hFn hA0))
  -- substitution
  have hMB := modBounds_holds S D B α a b β w P H hP hα
  obtain ⟨p0, -, -, -⟩ := supHyp_nonneg hP
  have hW1X : 0 ≤ W1X e02C (normsOf S w) P := by
    unfold W1X; have : (0 : ℝ) ≤ e02C.XW_COEF := by norm_num [e02C]
    have : 0 ≤ (normsOf S w).W1 := Real.sqrt_nonneg _
    positivity
  have fin := alg_final (al := |α|) (A := (normsOf S w).A) (Fn := Fn eiC |α|) (sn := Real.sqrt (a ^ 2 + b ^ 2))
    (dn := dn) (ABx := ABx eiC |α| (normsOf S w) P) (BTx := BTx eiC |α| (normsOf S w) P) (BTs := BTs eiC |α| P)
    (Qs := Qs (normsOf S w)) (ABs := ABs eiC |α| P) (W1X := W1X e02C (normsOf S w) P)
    (abs_nonneg α) hα hA0 hFn0 (sq_nonneg _) hW1X (Real.sqrt_nonneg _) dn0
    (by have := hMB.1; unfold AB ABc at this; exact this) hdn rfl
  have key : rhsE0mod e02C eiC |α| (normsOf S w) P
      = (e02C.PI3 + (e02C.MODA - e02C.C_DR_CORE) * |α|) * (normsOf S w).A ^ 2 + e02C.f572 * Fn eiC |α| * (normsOf S w).A
        + e02C.b752 * eiC.QB * Qs (normsOf S w) * (normsOf S w).A
        + (e02C.N3P * BTs eiC |α| P * (normsOf S w).A
          + (ABx eiC |α| (normsOf S w) P + eiC.PHIAB * Fn eiC |α|) * ((1 + e02C.CA0 + e02C.CB0) * (normsOf S w).A ^ 2
            + (e02C.CA1 + e02C.CB1) * (normsOf S w).A * W1X e02C (normsOf S w) P)
          + |α| * (e02C.GABN + e02C.LOOPC) * (eiC.QAB * Qs (normsOf S w) + ABs eiC |α| P) * (normsOf S w).A
          + ABx eiC |α| (normsOf S w) P * |α| ^ 2 * (e02C.RA2 + e02C.RB2) * (normsOf S w).A
          + |α| * e02C.HOB * (eiC.BETA1 * |α| * (normsOf S w).A + eiC.QB * Qs (normsOf S w) + BTs eiC |α| P)
            * (normsOf S w).A
          + |α| * (e02C.H12AB * ABx eiC |α| (normsOf S w) P + e02C.H12B * BTx eiC |α| (normsOf S w) P)
            * (normsOf S w).A) := by
    unfold rhsE0mod forcE0 qbE0 R0modAdd AB ABc; ring
  rw [key]
  linarith only [bP, lP, fin, F0]

/-- info: 'CWFlow.Hairclip.ModM.E0_mod_hair2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E0_mod_hair2

/-- info: 'CWFlow.Hairclip.ModM.u0parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms u0parts

/-- info: 'CWFlow.Hairclip.ModM.dAB_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dAB_norm

/-- info: 'CWFlow.Hairclip.ModM.e0_beta_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e0_beta_part

/-- info: 'CWFlow.Hairclip.ModM.e0_lead_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e0_lead_part

end CWFlow.Hairclip.ModM
