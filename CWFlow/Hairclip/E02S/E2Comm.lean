import CWFlow.Hairclip.E02S.Split
import CWFlow.Hairclip.EI2.Common

/-!
# WP20P: the E2 commutator piece `E2_comm_statement`, proved

`−⟨[L,χ]w, D_ρw̃⟩_ρ ≤ (DS₀V₂ + DS₁V₁ + DS₂V₀ + DS₃ w_strip)·D_q` (`rhs_iv.py:296`; `agent_coup/run_coup.py:33–51`).

* Leibniz (`iteratedDeriv_fun_mul`): off `{x_χ₀, x_χ₁}`, `[L,χ]w = −Σⱼ coefⱼ w^{(j)}` with `coef₃ = 4χ′`, `coef₂ = 6χ″`,
  `coef₁ = 4χ‴ + 2k²χ′`, `coef₀ = χ⁗ + (5km + q/4)χ′ + k²χ″` (`E0TDefs.comCoef*`); for `x < x_χ₀`, `[L,χ]w = 0`.
* On the strip `[x_χ₀, x_χ₁]`: Cauchy–Schwarz term by term; `ρ coefⱼ² ≤ DS² W` (the field `NumE0T.comm`); for
  `j ≥ 1`, `w^{(j)} = v^{(j−1)}` (`ζ = 1` near the strip) so `‖w^{(j)}‖_{W,strip} ≤ V_{j−1}`; for `j = 0`,
  `W ≤ W(30.25) = (1 + 30.25²)⁻²` on the strip (`ψ` increasing), strip length 3, `|w| ≤ S₀ₛ`, and
  `3(1 + 30.25²)⁻² ≤ 6(1 + 31.25²)⁻²` (pre-check `WP20P/tools/precheck_e2comm.py`).
* `‖D_ρw̃‖_ρ ≤ D_q` (`drho`, with `2.2 ≤ t₂₂`, `1.2 ≤ t₁₂` from `E02Arith`).
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.EI CWFlow.Hairclip.K6
  CWFlow.Hairclip.Toolkit

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}

theorem E02Arith.t22 {CE : EIC} {C : E02C} (h : E02Arith CE C) : 2.2 ≤ C.t22 := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem E02Arith.t12 {CE : EIC} {C : E02C} (h : E02Arith CE C) : 1.2 ≤ C.t12 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- WP20R: the `IRW` sign conjunct. -/
theorem E02Arith.irw {CE : EIC} {C : E02C} (h : E02Arith CE C) : 0 ≤ C.IRW := h.2.2.2.2.2.2.2.2.2.2.2.2.2

/-! ### Leibniz -/

/-- **The commutator off the two strip ends** (`[L,χ]g = −Σ coefⱼ g^{(j)}`). -/
theorem pComm_eq (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61) (h0 : x ≠ S.xChi0) (h1 : x ≠ S.xChi1) :
    pComm S w x = -(comAt S comCoef3 x * iteratedDeriv 3 w x + comAt S comCoef2 x * iteratedDeriv 2 w x
      + comAt S comCoef1 x * iteratedDeriv 1 w x + comAt S comCoef0 x * iteratedDeriv 0 w x) := by
  have hc : ContDiffAt ℝ 4 S.chi x := contDiffAt_chi S h0 h1 4
  have hw : ContDiffAt ℝ 4 w x := hr.w4.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have e : wTilde S w = fun y => S.chi y * w y := rfl
  have l1' := iteratedDeriv_fun_mul (n := 1) (hc.of_le (by norm_num)) (hw.of_le (by norm_num))
  have l2' := iteratedDeriv_fun_mul (n := 2) (hc.of_le (by norm_num)) (hw.of_le (by norm_num))
  have l4' := iteratedDeriv_fun_mul (n := 4) hc hw
  norm_num [Finset.sum_range_succ, Nat.choose, iteratedDeriv_one, iteratedDeriv_zero] at l1' l2' l4'
  unfold pComm LAt Lop comAt comCoef0 comCoef1 comCoef2 comCoef3 l1 c0
  simp only [e, iteratedDeriv_one, iteratedDeriv_zero]
  rw [l1', l2', l4']
  ring

/-- Left of the strip the commutator vanishes (`χ = 1` near `x`). -/
theorem pComm_zero {x : ℝ} (hx : x < S.xChi0) : pComm S w x = 0 := by
  have hj : ∀ j, iteratedDeriv j (wTilde S w) x = iteratedDeriv j w x := fun j =>
    iteratedDeriv_wTilde_of_ltL0 S hx j
  have h0 := hj 0; have h1 := hj 1
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at h0 h1
  unfold pComm LAt
  rw [h0, h1, hj 2, hj 3, hj 4, S.chi_of_le hx.le]
  ring

/-! ### Bounds of the coefficient functions -/

theorem ga_chij (j : ℕ) : GA S.xChi1 (iteratedDeriv (j + 1) S.chi) := by
  obtain ⟨Z, hZ⟩ := chi_jet_bound S (j + 1)
  refine GA.of_BM (Bv := {S.xChi0, S.xChi1}) ⟨measurable_iteratedDeriv_succ _ j, Z, fun x _ hxB => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxB
  exact hZ x hxB.1 hxB.2

theorem ga_comCoef :
    GA S.xChi1 (comAt S comCoef3) ∧ GA S.xChi1 (comAt S comCoef2) ∧ GA S.xChi1 (comAt S comCoef1) ∧
      GA S.xChi1 (comAt S comCoef0) := by
  have c1 := ga_chij (S := S) 0; have c2 := ga_chij (S := S) 1; have c3 := ga_chij (S := S) 2; have c4 := ga_chij (S := S) 3
  have ck := ga_cont_global (S := S) (EIMod.continuous_k S)
  have cm := ga_cont_global (S := S) (EIMod.continuous_m S)
  have cq := ga_cont_global (S := S) (EIMod.continuous_q S)
  have k4 : GA S.xChi1 fun _ : ℝ => (4 : ℝ) := ga_cont_global continuous_const
  have k6 : GA S.xChi1 fun _ : ℝ => (6 : ℝ) := ga_cont_global continuous_const
  have k2 : GA S.xChi1 fun _ : ℝ => (2 : ℝ) := ga_cont_global continuous_const
  have k5 : GA S.xChi1 fun _ : ℝ => (5 : ℝ) := ga_cont_global continuous_const
  have k14 : GA S.xChi1 fun _ : ℝ => (1 / 4 : ℝ) := ga_cont_global continuous_const
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : comAt S comCoef3 = fun x => (fun _ : ℝ => (4 : ℝ)) x * iteratedDeriv (0 + 1) S.chi x := by
      funext x; simp [comAt, comCoef3]
    rw [e]; exact k4.mul c1
  · have e : comAt S comCoef2 = fun x => (fun _ : ℝ => (6 : ℝ)) x * iteratedDeriv (1 + 1) S.chi x := by
      funext x; simp [comAt, comCoef2]
    rw [e]; exact k6.mul c2
  · have e : comAt S comCoef1 = fun x => (fun _ : ℝ => (4 : ℝ)) x * iteratedDeriv (2 + 1) S.chi x
        + (fun _ : ℝ => (2 : ℝ)) x * iteratedDeriv (0 + 1) S.chi x * (S.k x * S.k x) := by
      funext x; simp only [comAt, comCoef1]; ring_nf
    rw [e]; exact (k4.mul c3).add ((k2.mul c1).mul (ck.mul ck))
  · have e : comAt S comCoef0 = fun x => iteratedDeriv (3 + 1) S.chi x
        + iteratedDeriv (0 + 1) S.chi x * ((fun _ : ℝ => (1 / 4 : ℝ)) x * S.q x
          + (fun _ : ℝ => (5 : ℝ)) x * S.k x * S.m x)
        + iteratedDeriv (1 + 1) S.chi x * (S.k x * S.k x) := by
      funext x; simp only [comAt, comCoef0]; ring_nf
    rw [e]; exact (c4.add (c1.mul ((k14.mul cq).add ((k5.mul ck).mul cm)))).add (c2.mul (ck.mul ck))

/-! ### The weight `W` on the strip -/

theorem wW_le_3025 {x : ℝ} (hx : 30.25 ≤ x) : wW x ≤ ((1 + (30.25 : ℝ) ^ 2) ^ 2)⁻¹ := by
  rw [← wW_eq (by norm_num) le_rfl]
  unfold wW
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have hi : ∀ a b : ℝ, IntervalIntegrable dpsi volume a b := fun a b => K5.continuous_dpsi.intervalIntegrable a b
  have h := intervalIntegral.integral_interval_sub_left (hi 0 x) (hi 0 30.25)
  have hn : 0 ≤ ∫ t in (30.25 : ℝ)..x, dpsi t :=
    intervalIntegral.integral_nonneg hx fun t ht => dpsi_nonneg (by linarith [ht.1])
  unfold psi
  linarith

/-! ### The piece -/

/-- One commutator term on the strip, `∫_{x_χ₀}^{x_χ₁} ρ (c f) G`. -/
def commT (S : Shrinker) (G c f : ℝ → ℝ) : ℝ := ∫ x in S.xChi0..S.xChi1, rho x * (c x * f x) * G x

/-- **E2 `comm`** (WP20P). -/
theorem E2_comm : E2_comm_statement := by
  intro S D B CE C α a b β w P R hC hT
  have hlo := hC.tipLo; have hhi := hC.tipHi; have hr := hC.reg; have ht := hC.tip
  have hX0 : 0 ≤ S.xChi1 := xChi1_nonneg hhi
  have hx0X : S.xChi0 ≤ S.xChi1 := xChi0_lt_xChi1.le
  have hx0lo : 31.249 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have hXhi : S.xChi1 ≤ 34.25 := xChi1_le hlo
  have hXx0 : S.xChi1 - S.xChi0 = 3 := by unfold Shrinker.xChi1 Shrinker.xChi0; ring
  have h0x0 : 0 ≤ S.xChi0 := by linarith
  obtain ⟨G, hGd⟩ : ∃ G, G = Drho (wTilde S w) := ⟨_, rfl⟩
  rw [← hGd]
  have gG : GA S.xChi1 G := hGd ▸ ga_Drho hlo hhi hr ht
  have gr : GA S.xChi1 rho := ga_cont_global continuous_rhoE
  obtain ⟨g3, g2, g1, g0⟩ := ga_comCoef (S := S)
  have gw := fun j (hj : j ≤ 4) => ga_wj hlo hr j hj
  have gC : GA S.xChi1 (pComm S w) := (ga_LAt hlo fun j hj => ga_vj hlo hhi hr ht j hj).sub
    ((ga_cont_global cont_chi).mul (ga_LAt hlo gw))
  have gW : GA S.xChi1 wW := ga_cont_global K5.continuous_wW
  -- integrability on [0, X] and on the strip
  have ii0 : ∀ f, GA S.xChi1 f → IntervalIntegrable f volume 0 S.xChi1 := fun f hf => hf.ii hX0
  have iiS : ∀ f, GA S.xChi1 f → IntervalIntegrable f volume S.xChi0 S.xChi1 := fun f hf =>
    (ii0 f hf).mono_set (by rw [uIcc_of_le hX0, uIcc_of_le hx0X]; exact Icc_subset_Icc h0x0 le_rfl)
  have iiL : ∀ f, GA S.xChi1 f → IntervalIntegrable f volume 0 S.xChi0 := fun f hf =>
    (ii0 f hf).mono_set (by rw [uIcc_of_le hX0, uIcc_of_le h0x0]; exact Icc_subset_Icc le_rfl hx0X)
  have sqf : ∀ f, GA S.xChi1 f → GA S.xChi1 fun x => f x ^ 2 := fun f hf => by
    simpa [sq] using hf.mul hf
  -- step 1: −⟨[L,χ]w, G⟩ = Σ commT
  have hsplit : -ipRho S (pComm S w) G
      = commT S G (comAt S comCoef3) (iteratedDeriv 3 w) + commT S G (comAt S comCoef2) (iteratedDeriv 2 w)
        + commT S G (comAt S comCoef1) (iteratedDeriv 1 w) + commT S G (comAt S comCoef0) (iteratedDeriv 0 w) := by
    unfold ipRho commT
    have ia := iiL _ ((gr.mul gC).mul gG)
    have ib := iiS _ ((gr.mul gC).mul gG)
    rw [← intervalIntegral.integral_add_adjacent_intervals ia ib]
    have hL : (∫ x in (0 : ℝ)..S.xChi0, rho x * pComm S w x * G x) = 0 := by
      rw [EIJoin.integral_congr_off h0x0 ∅ (g := fun _ => 0) fun x hx _ => by
        simp only [pComm_zero hx.2, mul_zero, zero_mul]]
      simp
    have hR : (∫ x in S.xChi0..S.xChi1, rho x * pComm S w x * G x)
        = ∫ x in S.xChi0..S.xChi1, (-(rho x * (comAt S comCoef3 x * iteratedDeriv 3 w x) * G x
            + rho x * (comAt S comCoef2 x * iteratedDeriv 2 w x) * G x
            + rho x * (comAt S comCoef1 x * iteratedDeriv 1 w x) * G x
            + rho x * (comAt S comCoef0 x * iteratedDeriv 0 w x) * G x)) := by
      refine EIJoin.integral_congr_off hx0X ∅ fun x hx _ => ?_
      have hxO : x ∈ Ioo (-1 : ℝ) 61 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [pComm_eq hr hxO hx.1.ne' hx.2.ne]
      ring
    have it : ∀ c f, GA S.xChi1 c → GA S.xChi1 f →
        IntervalIntegrable (fun x => rho x * (c x * f x) * G x) volume S.xChi0 S.xChi1 := fun c f hc hf =>
      iiS _ ((gr.mul (hc.mul hf)).mul gG)
    have i3 := it _ _ g3 (gw 3 (by norm_num)); have i2 := it _ _ g2 (gw 2 (by norm_num))
    have i1 := it _ _ g1 (gw 1 (by norm_num)); have i0 := it _ _ g0 (gw 0 (by norm_num))
    rw [hL, zero_add, hR, intervalIntegral.integral_neg, neg_neg,
      intervalIntegral.integral_add ((i3.add i2).add i1) i0,
      intervalIntegral.integral_add (i3.add i2) i1, intervalIntegral.integral_add i3 i2]
  -- step 2: each term
  have hρ0 : ∀ x ∈ Icc S.xChi0 S.xChi1, 0 ≤ rho x := fun x _ => (rho_pos x).le
  have hρ0' : ∀ x ∈ Icc (0 : ℝ) S.xChi1, 0 ≤ rho x := fun x _ => (rho_pos x).le
  have hW0 : ∀ x ∈ Icc S.xChi0 S.xChi1, 0 ≤ wW x := fun x _ => (wW_pos x).le
  have nG : wl2 rho S.xChi0 S.xChi1 G ≤ nrm S G :=
    wl2_mono_interval h0x0 hx0X le_rfl hρ0' (ii0 _ (gr.mul (sqf _ gG)))
  obtain ⟨-, -, -, hcDS⟩ := hT.comm
  have hTi : ∀ (c f : ℝ → ℝ) (K : ℝ), GA S.xChi1 c → GA S.xChi1 f → 0 ≤ K →
      (∀ x ∈ Icc S.xChi0 S.xChi1, |c x| * Real.sqrt (rho x / wW x) ≤ K) →
      commT S G c f ≤ K * wl2 wW S.xChi0 S.xChi1 f * nrm S G := by
    intro c f K hc hf hK hb
    have iW : IntervalIntegrable (fun x => wW x * f x ^ 2) volume S.xChi0 S.xChi1 := iiS _ (gW.mul (sqf _ hf))
    have i1 : IntervalIntegrable (fun x => rho x * (c x * f x) ^ 2) volume S.xChi0 S.xChi1 :=
      iiS _ (gr.mul (sqf _ (hc.mul hf)))
    have i2 : IntervalIntegrable (fun x => rho x * G x ^ 2) volume S.xChi0 S.xChi1 := iiS _ (gr.mul (sqf _ gG))
    have i3 : IntervalIntegrable (fun x => rho x * (c x * f x) * G x) volume S.xChi0 S.xChi1 :=
      iiS _ ((gr.mul (hc.mul hf)).mul gG)
    have hcs := (le_abs_self _).trans (abs_integral_W_mul_le hx0X hρ0 i1 i2 i3)
    have hcK : wl2 rho S.xChi0 S.xChi1 (fun x => c x * f x) ≤ K * wl2 wW S.xChi0 S.xChi1 f := by
      refine wl2_le_of_sq_le (mul_nonneg hK (wl2_nonneg _ _ _ _)) ?_
      rw [mul_pow, wl2_sq hx0X hW0, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hx0X i1 (iW.const_mul _) fun x hx => ?_
      have hb' := hb x hx
      have hWp := wW_pos x; have hρp := rho_pos x
      have hs : Real.sqrt (rho x / wW x) ^ 2 = rho x / wW x := Real.sq_sqrt (by positivity)
      have hsq : (|c x| * Real.sqrt (rho x / wW x)) ^ 2 ≤ K ^ 2 :=
        pow_le_pow_left₀ (by positivity) hb' 2
      rw [mul_pow, sq_abs, hs] at hsq
      have hk : rho x * c x ^ 2 ≤ K ^ 2 * wW x := by
        have h2 := mul_le_mul_of_nonneg_right hsq hWp.le
        have e : c x ^ 2 * (rho x / wW x) * wW x = rho x * c x ^ 2 := by field_simp
        linarith
      calc rho x * (c x * f x) ^ 2 = (rho x * c x ^ 2) * f x ^ 2 := by ring
        _ ≤ (K ^ 2 * wW x) * f x ^ 2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
        _ = K ^ 2 * (wW x * f x ^ 2) := by ring
    unfold commT
    calc (∫ x in S.xChi0..S.xChi1, rho x * (c x * f x) * G x)
        ≤ wl2 rho S.xChi0 S.xChi1 (fun x => c x * f x) * wl2 rho S.xChi0 S.xChi1 G := hcs
      _ ≤ (K * wl2 wW S.xChi0 S.xChi1 f) * nrm S G :=
          mul_le_mul hcK nG (wl2_nonneg _ _ _ _) (mul_nonneg hK (wl2_nonneg _ _ _ _))
  -- step 3: the W-norms on the strip
  have hvj : ∀ n : ℕ, n ≤ 2 →
      wl2 wW S.xChi0 S.xChi1 (iteratedDeriv (n + 1) w) ≤ wl2 wW xIR0 xOR1 (iteratedDeriv n (vOf w)) := by
    intro n hn
    have e : wl2 wW S.xChi0 S.xChi1 (iteratedDeriv (n + 1) w) = wl2 wW S.xChi0 S.xChi1 (iteratedDeriv n (vOf w)) := by
      unfold wl2; congr 1
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hx0X] at hx
      have hxZ : x ∈ Ioo (16.25 : ℝ) 57 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hev : vOf w =ᶠ[𝓝 x] deriv w := by
        filter_upwards [isOpen_Ioo.mem_nhds hxZ] with y hy using vOf_Z1 w ⟨hy.1.le, hy.2.le⟩
      rw [hev.iteratedDeriv_eq n, iteratedDeriv_succ']
    rw [e]
    refine wl2_mono_interval (by unfold xIR0; linarith) hx0X (by unfold xOR1; linarith)
      (fun x _ => (wW_pos x).le) ?_
    exact Toolkit.ii_W_sq_of_continuousOn (by norm_num [xIR0, xOR1]) K5.continuous_wW.continuousOn
      (EI2.cont_vj hr (by omega))
  have v2 : wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 3 w) ≤ (normsOf S w).V2 := hvj 2 le_rfl
  have v1 : wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 2 w) ≤ (normsOf S w).V1 := hvj 1 (by norm_num)
  have v0 : wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 1 w) ≤ (normsOf S w).V0 := hvj 0 (by norm_num)
  have hS0 : 0 ≤ P.S0s := (abs_nonneg _).trans (hC.sup.S0s S.xChi0 ⟨by unfold xIR1; linarith, by linarith⟩)
  have hw0 : wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 0 w) ≤ wstrip P := by
    unfold wstrip
    simp only [iteratedDeriv_zero]
    refine wl2_le_of_sq_le (mul_nonneg (Real.sqrt_nonneg _) hS0) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hb : ∀ x ∈ Icc S.xChi0 S.xChi1, wW x * w x ^ 2 ≤ ((1 + (30.25 : ℝ) ^ 2) ^ 2)⁻¹ * P.S0s ^ 2 := by
      intro x hx
      have h1 := wW_le_3025 (x := x) (by linarith [hx.1])
      have h2 : w x ^ 2 ≤ P.S0s ^ 2 := by
        have := hC.sup.S0s x ⟨by unfold xIR1; linarith [hx.1], by linarith [hx.2]⟩
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    have iW0 : IntervalIntegrable (fun x => wW x * w x ^ 2) volume S.xChi0 S.xChi1 := by
      have := iiS _ (gW.mul (sqf _ (gw 0 (by norm_num))))
      simpa using this
    calc (∫ x in S.xChi0..S.xChi1, wW x * w x ^ 2)
        ≤ ∫ x in S.xChi0..S.xChi1, ((1 + (30.25 : ℝ) ^ 2) ^ 2)⁻¹ * P.S0s ^ 2 :=
          intervalIntegral.integral_mono_on hx0X iW0 intervalIntegrable_const hb
      _ = 3 * (((1 + (30.25 : ℝ) ^ 2) ^ 2)⁻¹ * P.S0s ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hXx0]
      _ ≤ 6 * ((1 + (31.25 : ℝ) ^ 2) ^ 2)⁻¹ * P.S0s ^ 2 := by
          have := sq_nonneg P.S0s
          nlinarith
  -- step 4: D_q
  have hDq : nrm S G ≤ Dq C (normsOf S w) := by
    have h := drho S C.t22 C.t12 hC.arith.t22 hC.arith.t12 hlo hhi (wTilde S w) (specClass_wTilde hlo hhi hr ht)
    rw [← hGd] at h
    simpa [Dq, normsOf, shapeRhoSq, nrm] using h
  -- assembly
  have hm : S.xChi0 ∈ Icc S.xChi0 S.xChi1 := ⟨le_rfl, hx0X⟩
  have p0 : ∀ y : ℝ, 0 ≤ |y| * Real.sqrt (rho S.xChi0 / wW S.xChi0) := fun y =>
    mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have d0 : 0 ≤ C.DS0 := (p0 _).trans (hcDS _ hm).1
  have d1 : 0 ≤ C.DS1 := (p0 _).trans (hcDS _ hm).2.1
  have d2 : 0 ≤ C.DS2 := (p0 _).trans (hcDS _ hm).2.2.1
  have d3 : 0 ≤ C.DS3 := (p0 _).trans (hcDS _ hm).2.2.2
  have t0 := hTi _ _ C.DS0 g3 (gw 3 (by norm_num)) d0 fun x hx => (hcDS x hx).1
  have t1 := hTi _ _ C.DS1 g2 (gw 2 (by norm_num)) d1 fun x hx => (hcDS x hx).2.1
  have t2 := hTi _ _ C.DS2 g1 (gw 1 (by norm_num)) d2 fun x hx => (hcDS x hx).2.2.1
  have t3 := hTi _ _ C.DS3 g0 (gw 0 (by norm_num)) d3 fun x hx => (hcDS x hx).2.2.2
  have nG0 : 0 ≤ nrm S G := Real.sqrt_nonneg _
  have hV0 : 0 ≤ (normsOf S w).V0 := Real.sqrt_nonneg _
  have hV1 : 0 ≤ (normsOf S w).V1 := Real.sqrt_nonneg _
  have hV2 : 0 ≤ (normsOf S w).V2 := Real.sqrt_nonneg _
  have hws : 0 ≤ wstrip P := mul_nonneg (Real.sqrt_nonneg _) hS0
  have hsum : 0 ≤ C.DS0 * (normsOf S w).V2 + C.DS1 * (normsOf S w).V1 + C.DS2 * (normsOf S w).V0
      + C.DS3 * wstrip P := by positivity
  have m0 := mul_le_mul_of_nonneg_left v2 d0
  have m1 := mul_le_mul_of_nonneg_left v1 d1
  have m2 := mul_le_mul_of_nonneg_left v0 d2
  have m3 := mul_le_mul_of_nonneg_left hw0 d3
  unfold rhsE2comm
  rw [hsplit]
  calc _ ≤ C.DS0 * wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 3 w) * nrm S G
          + C.DS1 * wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 2 w) * nrm S G
          + C.DS2 * wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 1 w) * nrm S G
          + C.DS3 * wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 0 w) * nrm S G := by
        linarith [t0, t1, t2, t3]
    _ = (C.DS0 * wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 3 w) + C.DS1 * wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 2 w)
          + C.DS2 * wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 1 w)
          + C.DS3 * wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 0 w)) * nrm S G := by ring
    _ ≤ (C.DS0 * (normsOf S w).V2 + C.DS1 * (normsOf S w).V1 + C.DS2 * (normsOf S w).V0
          + C.DS3 * wstrip P) * nrm S G := by
        refine mul_le_mul_of_nonneg_right ?_ nG0
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hDq hsum

/-- info: 'CWFlow.Hairclip.E02S.E2_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E2_comm

end CWFlow.Hairclip.E02S
