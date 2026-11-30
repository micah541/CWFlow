import CWFlow.Hairclip.ModM.M3Lemmas

/-!
# Unit M (M3): **`E2_mod` in hair form, proved** (`E2_mod_hair_statement`, `E02Hair.lean`)

Route (`E0_LEMMA_v4c_v44.tex`, "E2 couplings"; every term is a term of `rhsE2mod e02C eiC`, `G = D_ρw̃`):
`⟨χM, G⟩ = −β⟨g₀, G⟩ − 2αβ⟨χĥ₂, G⟩ − a⟨f₁, G⟩ − b⟨f₂, G⟩ + ⟨aχA₁(u) + bχB₁(u), G⟩` (`FromHyp.ipRho_pMod`), and

1. the lead `−y₁⟨f₁, G⟩ − y₂⟨f₂, G⟩ ≤ MODE2·A²` (`NumSpectral.q2lead`; `y = M⁻¹(⟨Lw̃, f₁⟩, ⟨Lw̃, f₂⟩)`,
   `det M ≠ 0` from the Gram box);
2. `(a, b) − y`: `N_{F12}|(a, b) − y|‖G‖` (`NumSpectral.nf12`, `ModFine` (a, b) part);
3. `β`: `|β|(n₃ + 2|α|‖χĥ₂‖)‖G‖` (`ModBounds`);
4. `‖aχA₁(u) + bχB₁(u)‖ ≤ |(a, b)|(u₀′ + w′)` (`chiAB_norm`; `|(a, b)| ≤ AB`, `ModBounds`);
5. forcing `‖χΦ_F‖‖G‖ ≤ F_n‖G‖`; and `‖G‖ ≤ D_q` (`E02S.drho`).

Records: `writeup/lean_wp/UNITM_M3/`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S
open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- `χA₁(u₀)`. -/
def chiA0 (S : Shrinker) (D : SlowData) (α : ℝ) (x : ℝ) : ℝ :=
  S.chi x * A1 (S.k x) (S.q x) (u0 D α x) (deriv (u0 D α) x)
/-- `χB₁(u₀)`. -/
def chiB0 (S : Shrinker) (D : SlowData) (α : ℝ) (x : ℝ) : ℝ :=
  S.chi x * B1 (S.k x) (cosTh S x) (u0 D α x) (deriv (u0 D α) x)

section state

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {α a b β : ℝ} {w : ℝ → ℝ}

theorem ga_gA : GA S.xChi1 (gA S D) :=
  ga_cont_global (cont_chi.mul (D.psi3_contDiff.continuous.sub
    ((EIMod.continuous_q S).mul (D.psi3_contDiff.continuous_deriv (by norm_num)))))

theorem ga_gB : GA S.xChi1 (gB S D) :=
  ga_cont_global ((cont_chi.mul (D.psi3_contDiff.continuous_deriv (by norm_num))).mul (EIMod.continuous_cosTh S))

theorem ga_chiA0 {C : E02C} (hlo : -2.25 ≤ S.sigmaTip) (hT : NumE0T S D C) (hag : 0 < C.AG_MIN)
    (hα : |α| ≤ 2.5e-4) : GA S.xChi1 (chiA0 S D α) := by
  have h0 : E0Box α (fun _ => (0 : ℝ)) := ⟨hα, fun x _ => by norm_num⟩
  have hden : ∀ x ∈ Icc (0 : ℝ) S.xChi1, alG (S.k x) (u0 D α x) ≠ 0 := fun x hx =>
    (denoms hlo hT hag h0 hx).2.ne'
  have cu := (u0_contDiff D α).continuous.continuousOn (s := Icc 0 S.xChi1)
  have cu1 := (cont_du0 (D := D) α).continuousOn (s := Icc 0 S.xChi1)
  have ck := (EIMod.continuous_k S).continuousOn (s := Icc 0 S.xChi1)
  have cq := (EIMod.continuous_q S).continuousOn (s := Icc 0 S.xChi1)
  have cal : ContinuousOn (fun x => alG (S.k x) (u0 D α x)) (Icc 0 S.xChi1) := by
    unfold alG; exact continuousOn_const.sub (ck.mul cu)
  refine (ga_cont_global cont_chi).mul (GA.of_cont ?_)
  unfold A1; exact cu.neg.add ((cu1.mul cq).div cal hden)

theorem ga_chiB0 {C : E02C} (hlo : -2.25 ≤ S.sigmaTip) (hT : NumE0T S D C) (hag : 0 < C.AG_MIN)
    (hα : |α| ≤ 2.5e-4) : GA S.xChi1 (chiB0 S D α) := by
  have h0 : E0Box α (fun _ => (0 : ℝ)) := ⟨hα, fun x _ => by norm_num⟩
  have hden : ∀ x ∈ Icc (0 : ℝ) S.xChi1, alG (S.k x) (u0 D α x) ≠ 0 := fun x hx =>
    (denoms hlo hT hag h0 hx).2.ne'
  have cu := (u0_contDiff D α).continuous.continuousOn (s := Icc 0 S.xChi1)
  have cu1 := (cont_du0 (D := D) α).continuousOn (s := Icc 0 S.xChi1)
  have ck := (EIMod.continuous_k S).continuousOn (s := Icc 0 S.xChi1)
  have cc := (EIMod.continuous_cosTh S).continuousOn (s := Icc 0 S.xChi1)
  have cal : ContinuousOn (fun x => alG (S.k x) (u0 D α x)) (Icc 0 S.xChi1) := by
    unfold alG; exact continuousOn_const.sub (ck.mul cu)
  refine (ga_cont_global cont_chi).mul (GA.of_cont ?_)
  unfold B1; exact (cu1.mul cc).div cal hden

/-- The pointwise `w`-parts (`E0_LEMMA_v4c_v44.tex` (v), [sym I4]): on `[0, x_χ₁]`,
`|χ(A₁(u) − A₁(u₀))| ≤ (1 + C_{A0})|w̃| + C_{A1}|χw′|`, `|χ(B₁(u) − B₁(u₀))| ≤ C_{B0}|w̃| + C_{B1}|χw′|`. -/
theorem dAB_pt (hlo : -2.25 ≤ S.sigmaTip) (hr : EIReg D B w) (hT : NumE0T S D e02C) (h0 : E0Box α w)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) S.xChi1) :
    |chiA1 S D α w x - chiA0 S D α x| ≤ (1 + e02C.CA0) * |wTilde S w x| + e02C.CA1 * |S.chi x * deriv w x| ∧
      |chiB1 S D α w x - chiB0 S D α x| ≤ e02C.CB0 * |wTilde S w x| + e02C.CB1 * |S.chi x * deriv w x| := by
  have hα := h0.1
  obtain ⟨hd, -, -, hCA1, hCA0, hCB0⟩ := hT.drift x hx α hα
  have e0 : u0d D α x 0 = u0 D α x := by simp [u0d]
  have e1 : u0d D α x 1 = deriv (u0 D α) x := by simp [u0d]
  rw [e0] at hd hCA1 hCA0 hCB0; rw [e1] at hCA0 hCB0
  set ag := 1 - |S.k x| * (|u0 D α x| + 0.02) with hagd
  have hagm : (0 : ℝ) < e02C.AG_MIN := by norm_num [e02C]
  have hag : 0 < ag := hagm.trans_le hd
  have hw : |w x| ≤ 0.02 := h0.2 x ⟨hx.1, hx.2.trans (E02S.xChi1_le hlo)⟩
  have hk := abs_nonneg (S.k x)
  have g1 : ag ≤ alG (S.k x) (u0 D α x + w x) := by
    have : S.k x * (u0 D α x + w x) ≤ |S.k x| * (|u0 D α x| + 0.02) :=
      calc S.k x * (u0 D α x + w x) ≤ |S.k x * (u0 D α x + w x)| := le_abs_self _
        _ = |S.k x| * |u0 D α x + w x| := abs_mul _ _
        _ ≤ |S.k x| * (|u0 D α x| + 0.02) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) hk
    unfold alG; linarith
  have g0 : ag ≤ alG (S.k x) (u0 D α x) := by
    have : S.k x * u0 D α x ≤ |S.k x| * (|u0 D α x| + 0.02) :=
      calc S.k x * u0 D α x ≤ |S.k x * u0 D α x| := le_abs_self _
        _ = |S.k x| * |u0 D α x| := abs_mul _ _
        _ ≤ |S.k x| * (|u0 D α x| + 0.02) := mul_le_mul_of_nonneg_left (by linarith) hk
    unfold alG; linarith
  have hxO : x ∈ EI.O61 := Icc_sub61 hlo hx
  have hdu : deriv (uOf D α w) x = deriv (u0 D α) x + deriv w x := by
    have e : uOf D α w = fun y => u0 D α y + w y := rfl
    rw [e]
    exact deriv_add ((u0_contDiff D α).differentiable (by norm_num) x)
      (EI.hasDerivAt_w hr hxO).differentiableAt
  have eA : chiA1 S D α w x - chiA0 S D α x = S.chi x * (A1 (S.k x) (S.q x) (u0 D α x + w x)
      (deriv (u0 D α) x + deriv w x) - A1 (S.k x) (S.q x) (u0 D α x) (deriv (u0 D α) x)) := by
    simp only [chiA1, chiA0, hdu]; rw [show uOf D α w x = u0 D α x + w x from rfl]; ring
  have eB : chiB1 S D α w x - chiB0 S D α x = S.chi x * (B1 (S.k x) (cosTh S x) (u0 D α x + w x)
      (deriv (u0 D α) x + deriv w x) - B1 (S.k x) (cosTh S x) (u0 D α x) (deriv (u0 D α) x)) := by
    simp only [chiB1, chiB0, hdu]; rw [show uOf D α w x = u0 D α x + w x from rfl]; ring
  have ewt : |wTilde S w x| = |S.chi x| * |w x| := abs_mul _ _
  have ew1 : |S.chi x * deriv w x| = |S.chi x| * |deriv w x| := abs_mul _ _
  have hc := abs_nonneg (S.chi x)
  have hcb1 : 1 / ag ≤ e02C.CB1 :=
    (one_div_le_one_div_of_le hagm hd).trans (by norm_num [e02C])
  constructor
  · rw [eA, abs_mul, ewt, ew1]
    have hA := a1_diff (q := S.q x) (U1 := deriv (u0 D α) x) (V := deriv w x) hag g1 g0
    have i1 : |S.q x| / ag * |deriv w x| ≤ e02C.CA1 * |deriv w x| :=
      mul_le_mul_of_nonneg_right hCA1 (abs_nonneg _)
    have i2 : |S.q x| * |deriv (u0 D α) x| * |S.k x| / ag ^ 2 * |w x| ≤ e02C.CA0 * |w x| :=
      mul_le_mul_of_nonneg_right hCA0 (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left (hA.trans (by linarith : _ ≤ (1 + e02C.CA0) * |w x| + e02C.CA1 * |deriv w x|)) hc
    linarith
  · rw [eB, abs_mul, ewt, ew1]
    have hB := b1_diff (cs := cosTh S x) (U1 := deriv (u0 D α) x) (V := deriv w x) hag g1 g0
      (EIMod.abs_cosTh_le S x)
    have i1 : 1 / ag * |deriv w x| ≤ e02C.CB1 * |deriv w x| := mul_le_mul_of_nonneg_right hcb1 (abs_nonneg _)
    have i2 : |deriv (u0 D α) x| * |S.k x| / ag ^ 2 * |w x| ≤ e02C.CB0 * |w x| :=
      mul_le_mul_of_nonneg_right hCB0 (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left (hB.trans (by linarith : _ ≤ e02C.CB0 * |w x| + e02C.CB1 * |deriv w x|)) hc
    linarith

/-- **`‖aχA₁(u) + bχB₁(u)‖_ρ ≤ |(a, b)|(u₀′ + w′)`** (`rhs_iv.py:215–216`). -/
theorem chiAB_norm {P : EISup} (H : ModHyp S D modC eiC e02C B α a b β w) (hP : SupHyp w P) :
    nrm S (fun x => a * chiA1 S D α w x + b * chiB1 S D α w x)
      ≤ Real.sqrt (a ^ 2 + b ^ 2) * (u0pr e02C |α| + wprt e02C (normsOf S w) P) := by
  have hlo := H.tipLo; have hhi := H.tipHi; have hr := H.reg; have hT := H.e0t
  have hag := H.agmin; have h0 := H.e0box; have hα : |α| ≤ 2.5e-4 := h0.1
  have gA1 := ga_chiA1 hlo hr hT hag h0 (S := S) (D := D)
  have gB1 := ga_chiB1 hlo hr hT hag h0 (S := S) (D := D)
  have gA0 := ga_chiA0 hlo hT hag hα (S := S) (D := D)
  have gB0 := ga_chiB0 hlo hT hag hα (S := S) (D := D)
  have gc : ∀ c : ℝ, GA S.xChi1 fun _ => c := fun c => ga_cont_global continuous_const
  set rA : ℝ → ℝ := fun x => chiA0 S D α x + α * gA S D x
  set rB : ℝ → ℝ := fun x => chiB0 S D α x - α * gB S D x
  set dA : ℝ → ℝ := fun x => chiA1 S D α w x - chiA0 S D α x
  set dB : ℝ → ℝ := fun x => chiB1 S D α w x - chiB0 S D α x
  have grA : GA S.xChi1 rA := gA0.add ((gc α).mul ga_gA)
  have grB : GA S.xChi1 rB := gB0.sub ((gc α).mul ga_gB)
  have gdA : GA S.xChi1 dA := gA1.sub gA0
  have gdB : GA S.xChi1 dB := gB1.sub gB0
  set g1 : ℝ → ℝ := fun x => α * (-a * gA S D x + b * gB S D x)
  set g2 : ℝ → ℝ := fun x => a * rA x + b * rB x
  set g3 : ℝ → ℝ := fun x => a * dA x + b * dB x
  have gg1 : GA S.xChi1 g1 := (gc α).mul (((gc (-a)).mul ga_gA).add ((gc b).mul ga_gB))
  have gg2 : GA S.xChi1 g2 := ((gc a).mul grA).add ((gc b).mul grB)
  have gg3 : GA S.xChi1 g3 := ((gc a).mul gdA).add ((gc b).mul gdB)
  have esum : (fun x => a * chiA1 S D α w x + b * chiB1 S D α w x) = fun x => (g1 x + g2 x) + g3 x := by
    funext x; simp only [g1, g2, g3, rA, rB, dA, dB]; ring
  rw [esum]
  have n12 := nrm_add_le hhi (gg1.add gg2) gg3
  have n1 := nrm_add_le hhi gg1 gg2
  set s := Real.sqrt (a ^ 2 + b ^ 2)
  have ha : |a| ≤ s := Real.abs_le_sqrt (by nlinarith [sq_nonneg b])
  have hb : |b| ≤ s := Real.abs_le_sqrt (by nlinarith [sq_nonneg a])
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  -- g1
  have b1 : nrm S g1 ≤ |α| * (e02C.GABN * s) := by
    have e : nrm S g1 = |α| * nrm S (fun x => -a * gA S D x + b * gB S D x) := nrm_cmul α _
    rw [e]
    have := H.e0n.gabn (-a) b
    rw [neg_sq] at this
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  -- g2
  have b2 : nrm S g2 ≤ s * (|α| ^ 2 * (e02C.RA2 + e02C.RB2)) := by
    have e := nrm_add_le hhi ((gc a).mul grA) ((gc b).mul grB)
    rw [nrm_cmul, nrm_cmul] at e
    have hA2 : nrm S rA ≤ e02C.RA2 * α ^ 2 := H.e0n.ra2 α hα
    have hB2 : nrm S rB ≤ e02C.RB2 * α ^ 2 := H.e0n.rb2 α hα
    have e2 : α ^ 2 = |α| ^ 2 := (sq_abs α).symm
    rw [e2] at hA2 hB2
    have r0 : 0 ≤ e02C.RA2 := by norm_num [e02C]
    have r1 : 0 ≤ e02C.RB2 := by norm_num [e02C]
    have q0 : 0 ≤ |α| ^ 2 := sq_nonneg _
    have t1 : |a| * nrm S rA ≤ s * (e02C.RA2 * |α| ^ 2) :=
      mul_le_mul ha hA2 (nrm_nonneg' _) hs0
    have t2 : |b| * nrm S rB ≤ s * (e02C.RB2 * |α| ^ 2) :=
      mul_le_mul hb hB2 (nrm_nonneg' _) hs0
    calc nrm S g2 ≤ |a| * nrm S rA + |b| * nrm S rB := e
      _ ≤ s * (e02C.RA2 * |α| ^ 2) + s * (e02C.RB2 * |α| ^ 2) := add_le_add t1 t2
      _ = s * (|α| ^ 2 * (e02C.RA2 + e02C.RB2)) := by ring
  -- g3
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
  have hpt : ∀ x ∈ Icc (0 : ℝ) S.xChi1, |g3 x| ≤ c * |wTilde S w x| + d * |S.chi x * deriv w x| := by
    intro x hx
    obtain ⟨pA, pB⟩ := dAB_pt hlo hr hT h0 hx
    have t : |g3 x| ≤ |a| * |dA x| + |b| * |dB x| := by
      simp only [g3]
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
  have b3' : nrm S g3 ≤ s * ((1 + e02C.CA0 + e02C.CB0) * (normsOf S w).A
      + (e02C.CA1 + e02C.CB1) * W1X e02C (normsOf S w) P) := by
    have i1 := mul_le_mul_of_nonneg_right hc1 hA0
    have i2 := mul_le_mul hd1 hW1 hW0 (by positivity)
    nlinarith
  have hfin : nrm S (fun x => g1 x + g2 x + g3 x)
      ≤ |α| * (e02C.GABN * s) + s * (|α| ^ 2 * (e02C.RA2 + e02C.RB2))
        + s * ((1 + e02C.CA0 + e02C.CB0) * (normsOf S w).A
          + (e02C.CA1 + e02C.CB1) * W1X e02C (normsOf S w) P) := by linarith
  refine hfin.trans (le_of_eq ?_)
  unfold u0pr wprt W1X; ring

end state

/-! ### The theorem -/

theorem normRhoSq_eq_A (S : Shrinker) (w : ℝ → ℝ) (hhi : S.sigmaTip ≤ -2.249) :
    normRhoSq S (wTilde S w) = (normsOf S w).A ^ 2 := by
  rw [normsA_eq]
  unfold nrm
  rw [Real.sq_sqrt]
  exact intervalIntegral.integral_nonneg (xChi1_nonneg' hhi) fun x _ =>
    mul_nonneg (rho_pos' x).le (sq_nonneg _)

/-- **`E2_mod`, hair form, proved.** -/
theorem E2_mod_hair : E2_mod_hair_statement := by
  intro S D B α a b β w P H _ hP _
  have hlo := H.tipLo; have hhi := H.tipHi; have hr := H.reg; have ht := H.tip; have hT := H.e0t
  have hag := H.agmin; have h0 := H.e0box; have hα : |α| ≤ 2.5e-4 := h0.1
  set N := normsOf S w
  set G := Drho (wTilde S w) with hGd
  have gG : GA S.xChi1 G := ga_Drho hlo hhi hr ht
  set nG := nrm S G
  have hnG0 : 0 ≤ nG := nrm_nonneg' _
  have hDq : nG ≤ Dq e02C N := by
    have h := drho S e02C.t22 e02C.t12 e02Arith_hair.t22 e02Arith_hair.t12 hlo hhi (wTilde S w)
      (specClass_wTilde hlo hhi hr ht)
    simpa [Dq, N, normsOf, shapeRhoSq, nrm, nG, G] using h
  rw [ipRho_pMod hlo hhi hr hT hag h0 a b β gG]
  -- the lead `y`
  obtain ⟨G', q1, q2, q3, -⟩ := H.num.gb
  have gm := gramMem_of modArith_hair H.num hhi q1 q2 q3
  set v := gvOf S D G'
  have hdet : detM v ≠ 0 := by
    have := (gm.out modArith_hair).o_det
    exact ne_of_gt (lt_of_lt_of_le (by norm_num [modC]) this.1)
  set l0 := ipRho S (LAt S (wTilde S w)) (f1 S)
  set l1 := ipRho S (LAt S (wTilde S w)) (f2 S)
  set y1 := Mi00 v * l0 + Mi01 v * l1
  set y2 := Mi01 v * l0 + Mi11 v * l1
  have e00 : v.m00 = ipRho S (f1 S) (f1 S) := rfl
  have e01 : v.m01 = ipRho S (f1 S) (f2 S) := rfl
  have e11 : v.m11 = ipRho S (f2 S) (f2 S) := rfl
  have k00 := MMi00 hdet; have k01 := MMi01 hdet; have k10 := MMi10 hdet; have k11 := MMi11 hdet
  rw [e00, e01] at k00 k01; rw [e01, e11] at k10 k11
  have hy1 : y1 * ipRho S (f1 S) (f1 S) + y2 * ipRho S (f2 S) (f1 S) = l0 := by
    rw [ipRho_comm S (f2 S) (f1 S)]
    linear_combination l0 * k00 + l1 * k01
  have hy2 : y1 * ipRho S (f1 S) (f2 S) + y2 * ipRho S (f2 S) (f2 S) = l1 := by
    linear_combination l0 * k10 + l1 * k11
  -- 1. lead
  have hc := H.cons
  have X1 := H.spec.q2lead (wTilde S w) (specClass_wTilde hlo hhi hr ht) hc.1 hc.2.1 y1 y2 hy1 hy2
  rw [normRhoSq_eq_A S w hhi] at X1
  -- 2. (a, b) − y
  have hF := (modFine_holds S D B α a b β w P y1 y2 H hP hα hy1 hy2).2
  have hMB := modBounds_holds S D B α a b β w P H hP hα
  have gc : ∀ c : ℝ, GA S.xChi1 fun _ => c := fun c => ga_cont_global continuous_const
  have gf1 : GA S.xChi1 (f1 S) := ga_f1
  have gf2 : GA S.xChi1 (f2 S) := ga_f2
  set dab := Real.sqrt ((a - y1) ^ 2 + (b - y2) ^ 2)
  have X2 : |(a - y1) * ipRho S (f1 S) G + (b - y2) * ipRho S (f2 S) G| ≤ e02C.NF12 * dab * nG := by
    have e : (a - y1) * ipRho S (f1 S) G + (b - y2) * ipRho S (f2 S) G
        = ipRho S (fun x => (a - y1) * f1 S x + (b - y2) * f2 S x) G := by
      rw [ipRho_add hhi ((gc _).mul gf1) ((gc _).mul gf2) gG, ipRho_cmul, ipRho_cmul]
    rw [e]
    refine (ipRho_cs hhi (((gc _).mul gf1).add ((gc _).mul gf2)) gG).trans ?_
    exact mul_le_mul_of_nonneg_right (H.spec.nf12 _ _) hnG0
  -- 3. β
  have gh : GA S.xChi1 (chiH2 S D) := ga_chiH2
  set K3 := e02C.N3E2 + 2 * |α| * e02C.NH2R
  have X3 : |-β * ipRho S (g0 S D) G - 2 * α * β * ipRho S (chiH2 S D) G| ≤ |β| * K3 * nG := by
    have c1 := ipRho_cs hhi (ga_g0 (S := S) (D := D)) gG
    have c2 := ipRho_cs hhi gh gG
    have n1 : nrm S (g0 S D) ≤ e02C.N3E2 := H.spec.g0norm
    have n2 : nrm S (chiH2 S D) ≤ e02C.NH2R := H.e0n.nh2r
    have i1 : |ipRho S (g0 S D) G| ≤ e02C.N3E2 * nG := c1.trans (mul_le_mul_of_nonneg_right n1 hnG0)
    have i2 : |ipRho S (chiH2 S D) G| ≤ e02C.NH2R * nG := c2.trans (mul_le_mul_of_nonneg_right n2 hnG0)
    calc |-β * ipRho S (g0 S D) G - 2 * α * β * ipRho S (chiH2 S D) G|
        ≤ |-β * ipRho S (g0 S D) G| + |2 * α * β * ipRho S (chiH2 S D) G| := abs_sub _ _
      _ = |β| * |ipRho S (g0 S D) G| + 2 * |α| * |β| * |ipRho S (chiH2 S D) G| := by
          rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_mul, abs_two]
      _ ≤ |β| * (e02C.N3E2 * nG) + 2 * |α| * |β| * (e02C.NH2R * nG) := by
          gcongr
      _ = |β| * K3 * nG := by simp only [K3]; ring
  -- 4. (a, b)
  have gA1 := ga_chiA1 hlo hr hT hag h0 (S := S) (D := D)
  have gB1 := ga_chiB1 hlo hr hT hag h0 (S := S) (D := D)
  set K4 := u0pr e02C |α| + wprt e02C N P
  have X4 : |a * ipRho S (chiA1 S D α w) G + b * ipRho S (chiB1 S D α w) G|
      ≤ Real.sqrt (a ^ 2 + b ^ 2) * K4 * nG := by
    have e : a * ipRho S (chiA1 S D α w) G + b * ipRho S (chiB1 S D α w) G
        = ipRho S (fun x => a * chiA1 S D α w x + b * chiB1 S D α w x) G := by
      rw [ipRho_add hhi ((gc _).mul gA1) ((gc _).mul gB1) gG, ipRho_cmul, ipRho_cmul]
    rw [e]
    refine (ipRho_cs hhi (((gc _).mul gA1).add ((gc _).mul gB1)) gG).trans ?_
    exact mul_le_mul_of_nonneg_right (chiAB_norm H hP) hnG0
  -- 5. forcing
  have gF : GA S.xChi1 (pForc S D α) :=
    (ga_cont_global cont_chi).mul (GA.of_cont (cont_PhiF hlo hT hag h0))
  have X5 : ipRho S (pForc S D α) G ≤ Fn eiC |α| * nG :=
    (le_abs_self _).trans ((ipRho_cs hhi gF gG).trans (mul_le_mul_of_nonneg_right (hFn_of H hα) hnG0))
  -- coefficient bounds
  have hFn0 : 0 ≤ Fn eiC |α| := (nrm_nonneg' _).trans (hFn_of H hα)
  have hK3 : 0 ≤ K3 := by simp only [K3]; have : (0 : ℝ) ≤ e02C.N3E2 := by norm_num [e02C]
                          have : (0 : ℝ) ≤ e02C.NH2R := by norm_num [e02C]
                          positivity
  obtain ⟨p0, -, -, -⟩ := supHyp_nonneg hP
  have hA0 : 0 ≤ N.A := by simp only [N]; rw [normsA_eq]; exact nrm_nonneg' _
  have hW0 : 0 ≤ N.W1 := Real.sqrt_nonneg _
  have hK4 : 0 ≤ K4 := by
    simp only [K4]; unfold u0pr wprt
    have : (0 : ℝ) ≤ e02C.GABN := by norm_num [e02C]
    have : (0 : ℝ) ≤ e02C.RA2 + e02C.RB2 := by norm_num [e02C]
    have : (0 : ℝ) ≤ 1 + e02C.CA0 + e02C.CB0 := by norm_num [e02C]
    have : (0 : ℝ) ≤ e02C.CA1 + e02C.CB1 := by norm_num [e02C]
    have : (0 : ℝ) ≤ e02C.XW_COEF := by norm_num [e02C]
    positivity
  have hNF : (0 : ℝ) ≤ e02C.NF12 := by norm_num [e02C]
  have hdab0 : 0 ≤ dab := Real.sqrt_nonneg _
  set RAB := (e02C.DAB + eiC.CAB0_dlead + eiC.MAB * |α|) * N.A + eiC.QAB * Qs N + ABs eiC |α| P
    + eiC.PHIAB * Fn eiC |α|
  have T2 : e02C.NF12 * dab * nG ≤ e02C.NF12 * RAB * Dq e02C N :=
    mul_le_mul (mul_le_mul_of_nonneg_left hF hNF) hDq hnG0 (mul_nonneg hNF (hdab0.trans hF))
  have T3 : |β| * K3 * nG ≤ (BTx eiC |α| N P + BTc eiC |α|) * K3 * Dq e02C N :=
    mul_le_mul (mul_le_mul_of_nonneg_right hMB.2 hK3) hDq hnG0
      (mul_nonneg ((abs_nonneg _).trans hMB.2) hK3)
  have T4 : Real.sqrt (a ^ 2 + b ^ 2) * K4 * nG ≤ AB eiC |α| N P * K4 * Dq e02C N :=
    mul_le_mul (mul_le_mul_of_nonneg_right hMB.1 hK4) hDq hnG0
      (mul_nonneg ((Real.sqrt_nonneg _).trans hMB.1) hK4)
  have T5 : Fn eiC |α| * nG ≤ Fn eiC |α| * Dq e02C N := mul_le_mul_of_nonneg_left hDq hFn0
  have key : rhsE2mod e02C eiC |α| N P = e02C.MODE2 * N.A ^ 2
      + e02C.NF12 * RAB * Dq e02C N + (BTx eiC |α| N P + BTc eiC |α|) * K3 * Dq e02C N
      + AB eiC |α| N P * K4 * Dq e02C N + Fn eiC |α| * Dq e02C N := by
    simp only [RAB, K3, K4]; unfold rhsE2mod E2RM forcE2 FE2 AB ABc BTc u0pr; ring
  rw [key]
  have a2 := neg_abs_le ((a - y1) * ipRho S (f1 S) G + (b - y2) * ipRho S (f2 S) G)
  have a3 := le_abs_self (-β * ipRho S (g0 S D) G - 2 * α * β * ipRho S (chiH2 S D) G)
  have a4 := le_abs_self (a * ipRho S (chiA1 S D α w) G + b * ipRho S (chiB1 S D α w) G)
  have hsplit : -β * ipRho S (g0 S D) G - 2 * α * β * ipRho S (chiH2 S D) G - a * ipRho S (f1 S) G
      - b * ipRho S (f2 S) G + a * ipRho S (chiA1 S D α w) G + b * ipRho S (chiB1 S D α w) G
      + ipRho S (pForc S D α) G
      = (-(y1 * ipRho S (f1 S) (Drho (wTilde S w))) - y2 * ipRho S (f2 S) (Drho (wTilde S w)))
        - ((a - y1) * ipRho S (f1 S) G + (b - y2) * ipRho S (f2 S) G)
        + (-β * ipRho S (g0 S D) G - 2 * α * β * ipRho S (chiH2 S D) G)
        + (a * ipRho S (chiA1 S D α w) G + b * ipRho S (chiB1 S D α w) G) + ipRho S (pForc S D α) G := by
    simp only [G]; ring
  rw [hsplit]
  linarith [X1, X2, X3, X4, X5, T2, T3, T4, T5, a2, a3, a4]

/-- info: 'CWFlow.Hairclip.ModM.E2_mod_hair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E2_mod_hair

/-- info: 'CWFlow.Hairclip.ModM.chiAB_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chiAB_norm


end CWFlow.Hairclip.ModM
