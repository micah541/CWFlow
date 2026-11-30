import CWFlow.Hairclip.E02S.E2Nl2

/-!
# WP20R, E2_nl unit E4 (part 3): **`E2_nl : E2_nl_statement`**

Zones `[0, 12]` (tip tables `ND*`, `|w″| ≤ w2tip`), `[12, x_χ₀]` and `[x_χ₀, x_χ₁]` (far tables `NF*`,
`|w″| ≤ supw2f`), the box radii `etaE2` from `E2Box`, `JetBox16`, `E0Box`, `EIBox.Bc`, and `al > 0` along the segment
from `NumE0T.drift` (`AG_MIN`, `E02Arith`). See the module doc of `E2Nl2`.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S.E2N

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.EI
  CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : E02C} {α : ℝ} {w : ℝ → ℝ}

theorem abs_chi_le (x : ℝ) : |S.chi x| ≤ 1 := by
  have h0 := chi32_nonneg (S.sigma x)
  have h1 := chi32_le_one (S.sigma x)
  unfold Shrinker.chi
  rw [abs_le]; constructor <;> linarith

/-- `al > 0` along the segment `t·w`. -/
theorem seg_al (hT : NumE0T S D C) (hag : 0 < C.AG_MIN) (h0 : E0Box α w) (hb : S.xChi1 ≤ 34.25) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) S.xChi1) : ∀ t ∈ Icc (0 : ℝ) 1, 1 - S.k x * (u0 D α x + t * w x) ≠ 0 := by
  intro t ht
  have hd := (hT.drift x hx α h0.1).1
  have hw : |t * w x| ≤ 0.02 := by
    rw [abs_mul, abs_of_nonneg ht.1]
    have := h0.2 x ⟨hx.1, hx.2.trans hb⟩
    nlinarith [abs_nonneg (w x), ht.2]
  have := NlJ.ag_le (S.k x) (u0d D α x 0) (t * w x) hw
  have e : u0d D α x 0 = u0 D α x := by simp [u0d]
  rw [e] at this hd
  linarith

theorem seg_box {e a b : ℝ} (ha : |a| ≤ e) (hb : |b| ≤ e) :
    ∀ t ∈ Icc (0 : ℝ) 1, |t * a| ≤ e ∧ |t * b| ≤ e := by
  intro t ht
  rw [abs_mul, abs_mul, abs_of_nonneg ht.1]
  exact ⟨by nlinarith [abs_nonneg a, ht.2], by nlinarith [abs_nonneg b, ht.2]⟩

/-- **`E2_nl`.** -/
theorem E2_nl : E2_nl_statement := by
  intro S D B CE C α a b β w P R hC hNT hT hE0 hE2 hJ
  have hlo := hC.tipLo; have hhi := hC.tipHi; have hr := hC.reg; have ht := hC.tip
  obtain ⟨-, -, -, -, -, -, hag, -⟩ := hC.arith
  have hb : 0 ≤ S.xChi1 := xChi1_nonneg hhi
  have hb34 : S.xChi1 ≤ 34.25 := xChi1_le hlo
  have hx0lo : 31.249 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have hx0b : S.xChi0 ≤ S.xChi1 := xChi0_lt_xChi1.le
  have hα := hE0.1
  set G := Drho (wTilde S w) with hGd
  set F := pNl S D α w with hFd
  have gG : GA S.xChi1 G := ga_Drho hlo hhi hr ht
  have gF : GA S.xChi1 F := GA.of_cont (cont_chi.continuousOn.mul (cont_NAt hlo hr hT hag hE0))
  have gw : ∀ j ≤ 4, GA S.xChi1 (iteratedDeriv j w) := fun j hj => ga_wj hlo hr j hj
  have gr : GA S.xChi1 rho := GA.of_cont EI.continuous_rho.continuousOn
  have gI : GA S.xChi1 fun x => rho x * F x * G x := (gr.mul gF).mul gG
  -- table data
  have hz : |(0 : ℝ)| ≤ etaE2 0 := by norm_num [etaE2]
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hNT.tip 0 ⟨le_rfl, by norm_num⟩ 0 0 0 (by norm_num) hz hz
  have hz12 : |(0 : ℝ)| ≤ etaE2 12 := by norm_num [etaE2]
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f7'⟩ := hNT.far 12 ⟨le_rfl, by linarith⟩ 0 0 0 (by norm_num) hz12 hz12
  have pND : 0 ≤ C.ND1 ∧ 0 ≤ C.ND2 ∧ 0 ≤ C.ND3 ∧ 0 ≤ C.ND4 ∧ 0 ≤ C.ND5 ∧ 0 ≤ C.ND6 ∧ 0 ≤ C.ND7 ∧ 0 ≤ C.ND8 :=
    ⟨(abs_nonneg _).trans n1, (abs_nonneg _).trans n2, (abs_nonneg _).trans n3, (abs_nonneg _).trans n4,
      (abs_nonneg _).trans n5, (abs_nonneg _).trans n6, (abs_nonneg _).trans n7, (abs_nonneg _).trans n8⟩
  have pNF : 0 ≤ C.NF1 ∧ 0 ≤ C.NF2 ∧ 0 ≤ C.NF3 ∧ 0 ≤ C.NF4 ∧ 0 ≤ C.NF5 ∧ 0 ≤ C.NF6 ∧ 0 ≤ C.NF7 :=
    ⟨(abs_nonneg _).trans f1, (abs_nonneg _).trans f2, (abs_nonneg _).trans f3, (abs_nonneg _).trans f4,
      (abs_nonneg _).trans f5, (abs_nonneg _).trans f6, (abs_nonneg _).trans f7⟩
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := pND
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := pNF
  set t2 := R.w2tip
  set s := supw2f CE P R
  have ht2 : 0 ≤ t2 := (abs_nonneg _).trans (hC.rsup.w2tip 0 ⟨le_rfl, by norm_num⟩)
  have hsI : 0 ≤ P.sI2r := (abs_nonneg _).trans (hC.sup.sI2r xIR1 ⟨le_rfl, by norm_num [xIR1]⟩)
  have hsP : P.sI2r ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hs : 0 ≤ s := hsI.trans hsP
  -- pointwise, tip zone
  have tip_pt : ∀ x ∈ Icc (0 : ℝ) 12, |F x|
      ≤ kf C.ND4 C.ND5 (C.ND3 + C.ND6 * t2 + C.ND8 * t2 ^ 2) (C.ND2 + C.ND7 * t2) C.ND1 w x := by
    intro x hx
    have hxb : x ∈ Icc (0 : ℝ) S.xChi1 := ⟨hx.1, by linarith [hx.2]⟩
    have he : |w x| ≤ etaE2 x ∧ |deriv w x| ≤ etaE2 x := by
      by_cases h8 : x ≤ 8
      · simp only [etaE2, if_pos h8]; exact hE2.2 x ⟨hx.1, h8⟩
      · simp only [etaE2, if_neg h8, if_pos (show x ≤ 16.25 by linarith [hx.2])]
        exact hJ x ⟨hx.1, by linarith [hx.2]⟩
    obtain ⟨c1, c2, c3, -, -, c6, c7, c8⟩ := hNT.tip x hx α (w x) (deriv w x) hα he.1 he.2
    have hA : ∀ t ∈ Icc (0 : ℝ) 1, |atB S D A0C α x (t * w x) (t * deriv w x)| ≤ C.ND4 ∧
        |atB S D A1C α x (t * w x) (t * deriv w x)| ≤ C.ND5 := by
      intro t htt
      obtain ⟨e0, e1⟩ := seg_box he.1 he.2 t htt
      obtain ⟨-, -, -, a4, a5, -⟩ := hNT.tip x hx α _ _ hα e0 e1
      exact ⟨a4, a5⟩
    have hN := nl_pt c1 c2 c3 c6 c7 c8 hA (seg_al hT hag hE0 hb34 hxb) (hC.rsup.w2tip x hx)
    rw [nlB_eq] at hN
    calc |F x| = |S.chi x| * |NAt S D α w x| := by simp [hFd, pNl, abs_mul]
      _ ≤ 1 * |NAt S D α w x| := mul_le_mul_of_nonneg_right (abs_chi_le x) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hN
  -- pointwise, far zones
  have far_pt : ∀ x ∈ Icc (12 : ℝ) S.xChi1, |F x|
      ≤ kf C.NF7 C.NF7 (C.NF3 + C.NF4 * s + C.NF6 * s ^ 2) (C.NF2 + C.NF5 * s) C.NF1 w x := by
    intro x hx
    have hxb : x ∈ Icc (0 : ℝ) S.xChi1 := ⟨by linarith [hx.1], hx.2⟩
    have he : |w x| ≤ etaE2 x ∧ |deriv w x| ≤ etaE2 x := by
      have h8 : ¬ x ≤ 8 := by linarith [hx.1]
      by_cases h16 : x ≤ 16.25
      · simp only [etaE2, if_neg h8, if_pos h16]; exact hJ x ⟨by linarith [hx.1], h16⟩
      · simp only [etaE2, if_neg h8, if_neg h16]
        exact ⟨hE0.2 x ⟨by linarith [hx.1], hx.2.trans hb34⟩,
          hC.box.Bc x ⟨by rw [xIR1_eq]; linarith, by norm_num [xOR1]; linarith [hx.2]⟩⟩
    have hs2 : |iteratedDeriv 2 w x| ≤ s := by
      by_cases h16 : x ≤ 16.25
      · have := hC.rsup.rs 5 2 x ⟨by simp [regLo]; linarith [hx.1], by simp [regHi]; exact h16⟩
        refine this.trans ?_
        simp only [s, supw2f]
        exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      · have hxI : x ∈ Icc xIR1 34.25 := ⟨by rw [xIR1_eq]; linarith, hx.2.trans hb34⟩
        have hv := (EI.v_Z1 hr ⟨hxI.1, by norm_num [xOR0]; linarith [hxI.2]⟩).2.1
        have := hC.sup.sI2r x hxI
        rw [hv] at this
        exact this.trans hsP
    obtain ⟨c1, c2, c3, c4, c5, c6, -, -⟩ := hNT.far x hx α (w x) (deriv w x) hα he.1 he.2
    have hA : ∀ t ∈ Icc (0 : ℝ) 1, |atB S D A0C α x (t * w x) (t * deriv w x)| ≤ C.NF7 ∧
        |atB S D A1C α x (t * w x) (t * deriv w x)| ≤ C.NF7 := by
      intro t htt
      obtain ⟨e0, e1⟩ := seg_box he.1 he.2 t htt
      obtain ⟨-, -, -, -, -, -, a7, a7'⟩ := hNT.far x hx α _ _ hα e0 e1
      exact ⟨a7, a7'⟩
    have hN := nl_pt c1 c2 c3 c4 c5 c6 hA (seg_al hT hag hE0 hb34 hxb) hs2
    rw [nlB_eq] at hN
    calc |F x| = |S.chi x| * |NAt S D α w x| := by simp [hFd, pNl, abs_mul]
      _ ≤ 1 * |NAt S D α w x| := mul_le_mul_of_nonneg_right (abs_chi_le x) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hN
  -- the three zones
  have K1 : 0 ≤ C.ND4 ∧ 0 ≤ C.ND5 ∧ 0 ≤ C.ND3 + C.ND6 * t2 + C.ND8 * t2 ^ 2 ∧ 0 ≤ C.ND2 + C.ND7 * t2 ∧ 0 ≤ C.ND1 :=
    ⟨d4, d5, by positivity, by positivity, d1⟩
  have K2 : 0 ≤ C.NF7 ∧ 0 ≤ C.NF7 ∧ 0 ≤ C.NF3 + C.NF4 * s + C.NF6 * s ^ 2 ∧ 0 ≤ C.NF2 + C.NF5 * s ∧ 0 ≤ C.NF1 :=
    ⟨g7, g7, by positivity, by positivity, g1⟩
  have z1 := zone_le hb le_rfl (by norm_num) (by linarith) gF gG gw K1 tip_pt
  have z2 := zone_le hb (by norm_num) (by linarith) hx0b gF gG gw K2 fun x hx => far_pt x ⟨hx.1, hx.2.trans hx0b⟩
  have z3 := zone_le hb (by linarith) hx0b le_rfl gF gG gw K2 fun x hx => far_pt x ⟨by linarith [hx.1], hx.2⟩
  -- core norms
  have gv := fun j (hj : j ≤ 4) => ga_vj hlo hhi hr ht j hj
  have sqf : ∀ f, GA S.xChi1 f → GA S.xChi1 fun x => f x ^ 2 := fun f hf => by simpa [sq] using hf.mul hf
  have coreN : ∀ j ≤ 4, ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi ≤ S.xChi0 →
      wl2 rho lo hi (iteratedDeriv j w) ≤ wl2 rho 0 S.xChi1 (iteratedDeriv j (wTilde S w)) := by
    intro j hj lo hi hlo' hlh hhi'
    have e : wl2 rho lo hi (iteratedDeriv j w) = wl2 rho lo hi (iteratedDeriv j (wTilde S w)) := by
      unfold wl2; congr 1
      refine EIJoin.integral_congr_off hlh ∅ fun x hx _ => ?_
      rw [iteratedDeriv_wTilde_of_ltL0 S (by linarith [hx.2]) j]
    rw [e]
    exact wl2_mono_interval hlo' hlh (hhi'.trans hx0b) (fun x _ => (rho_pos x).le) ((gr.mul (sqf _ (gv j hj))).ii hb)
  have nA : wl2 rho 0 S.xChi1 (iteratedDeriv 0 (wTilde S w)) = (normsOf S w).A := by
    simp [normsOf, shapeRhoSq, normRhoSq, wl2]
  have nW1 : wl2 rho 0 S.xChi1 (iteratedDeriv 1 (wTilde S w)) = (normsOf S w).W1 := by
    simp [normsOf, shapeRhoSq, normRhoSq, wl2]
  have nB : wl2 rho 0 S.xChi1 (iteratedDeriv 2 (wTilde S w)) = (normsOf S w).B := by
    simp [normsOf, shapeRhoSq, normRhoSq, wl2]
  have nW3 : wl2 rho 0 S.xChi1 (iteratedDeriv 3 (wTilde S w)) = (normsOf S w).W3 := by
    simp [normsOf, shapeRhoSq, normRhoSq, wl2]
  have nD4 : wl2 rho 0 S.xChi1 (iteratedDeriv 4 (wTilde S w)) = (normsOf S w).D4 := by
    simp [normsOf, shapeRhoSq, normRhoSq, wl2]
  -- strip norms
  obtain ⟨-, -, hSRW, -⟩ := hT.strip
  have hρW : ∀ x ∈ Icc S.xChi0 S.xChi1, rho x ≤ C.SRW ^ 2 * wW x := by
    intro x hx
    have h1 := (hSRW x hx).2
    have hw := wW_pos x
    have h0 : 0 ≤ Real.sqrt (rho x / wW x) := Real.sqrt_nonneg _
    have h2 := pow_le_pow_left₀ h0 h1 2
    rw [Real.sq_sqrt (div_nonneg (rho_pos x).le hw.le)] at h2
    rwa [div_le_iff₀ hw] at h2
  have hSRW0 : 0 ≤ C.SRW := (Real.sqrt_nonneg _).trans (hSRW S.xChi0 ⟨le_rfl, hx0b⟩).2
  have gW : GA S.xChi1 wW := GA.of_cont K5.continuous_wW.continuousOn
  have iiS : ∀ f, GA S.xChi1 f → IntervalIntegrable f volume S.xChi0 S.xChi1 := fun f hf =>
    ii_mono (by linarith) hx0b le_rfl (hf.ii hb)
  have stripRW : ∀ j ≤ 4, wl2 rho S.xChi0 S.xChi1 (iteratedDeriv j w) ≤ C.SRW * wl2 wW S.xChi0 S.xChi1 (iteratedDeriv j w) :=
    fun j hj => wl2_le_ratio hx0b (fun x _ => (wW_pos x).le) hSRW0 hρW (iiS _ (gr.mul (sqf _ (gw j hj))))
      (iiS _ (gW.mul (sqf _ (gw j hj))))
  have hvj : ∀ n : ℕ, n ≤ 3 →
      wl2 wW S.xChi0 S.xChi1 (iteratedDeriv (n + 1) w) ≤ wl2 wW xIR0 xOR1 (iteratedDeriv n (vOf w)) := by
    intro n hn
    have e : wl2 wW S.xChi0 S.xChi1 (iteratedDeriv (n + 1) w) = wl2 wW S.xChi0 S.xChi1 (iteratedDeriv n (vOf w)) := by
      unfold wl2; congr 1
      refine EIJoin.integral_congr_off hx0b ∅ fun x hx _ => ?_
      have hxZ : x ∈ Ioo (16.25 : ℝ) 57 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hev : vOf w =ᶠ[𝓝 x] deriv w := by
        filter_upwards [isOpen_Ioo.mem_nhds hxZ] with y hy using vOf_Z1 w ⟨hy.1.le, hy.2.le⟩
      rw [hev.iteratedDeriv_eq n, iteratedDeriv_succ']
    rw [e]
    refine wl2_mono_interval (by unfold xIR0; linarith) hx0b (by unfold xOR1; linarith)
      (fun x _ => (wW_pos x).le) ?_
    exact Toolkit.ii_W_sq_of_continuousOn (by norm_num [xIR0, xOR1]) K5.continuous_wW.continuousOn
      (EI2.cont_vj hr (by omega))
  have v3 : wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 4 w) ≤ (normsOf S w).V3 := (hvj 3 le_rfl).trans_eq (by
    simp [normsOf, VSq, wl2])
  have v2 : wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 3 w) ≤ (normsOf S w).V2 := (hvj 2 (by norm_num)).trans_eq (by
    simp [normsOf, VSq, wl2])
  have v1 : wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 2 w) ≤ (normsOf S w).V1 := (hvj 1 (by norm_num)).trans_eq (by
    simp [normsOf, VSq, wl2])
  have v0 : wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 1 w) ≤ (normsOf S w).V0 := (hvj 0 (by norm_num)).trans_eq (by
    simp [normsOf, VSq, wl2])
  have hS0 : 0 ≤ P.S0s := (abs_nonneg _).trans (hC.sup.S0s S.xChi0 ⟨by unfold xIR1; linarith, by linarith⟩)
  have hXx0 : S.xChi1 - S.xChi0 = 3 := by unfold Shrinker.xChi1 Shrinker.xChi0; ring
  have hw0 : wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 0 w) ≤ wstrip P := by
    unfold wstrip
    simp only [iteratedDeriv_zero]
    refine wl2_le_of_sq_le (mul_nonneg (Real.sqrt_nonneg _) hS0) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hbd : ∀ x ∈ Icc S.xChi0 S.xChi1, wW x * w x ^ 2 ≤ ((1 + (30.25 : ℝ) ^ 2) ^ 2)⁻¹ * P.S0s ^ 2 := by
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
          intervalIntegral.integral_mono_on hx0b iW0 intervalIntegrable_const hbd
      _ = 3 * (((1 + (30.25 : ℝ) ^ 2) ^ 2)⁻¹ * P.S0s ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hXx0]
      _ = (3 * ((1 + (30.25 : ℝ) ^ 2) ^ 2)⁻¹) * P.S0s ^ 2 := by ring
      _ ≤ (6 * ((1 + (31.25 : ℝ) ^ 2) ^ 2)⁻¹) * P.S0s ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  -- D_q
  have hDq : wl2 rho 0 S.xChi1 G ≤ Dq C (normsOf S w) := by
    have h := drho S C.t22 C.t12 hC.arith.t22 hC.arith.t12 hlo hhi (wTilde S w) (specClass_wTilde hlo hhi hr ht)
    rw [← hGd] at h
    simpa [Dq, normsOf, shapeRhoSq, nrm, normRhoSq, wl2] using h
  set nG := wl2 rho 0 S.xChi1 G
  have hnG : 0 ≤ nG := wl2_nonneg _ _ _ _
  -- zone sums against the norms
  have N0 := (normsOf S w)
  have c0 := fun j hj => coreN j hj 0 12 le_rfl (by norm_num) (by linarith)
  have c12 := fun j hj => coreN j hj 12 S.xChi0 (by norm_num) (by linarith) le_rfl
  have sum1 : C.ND4 * wl2 rho 0 12 (iteratedDeriv 0 w) + C.ND5 * wl2 rho 0 12 (iteratedDeriv 1 w)
      + (C.ND3 + C.ND6 * t2 + C.ND8 * t2 ^ 2) * wl2 rho 0 12 (iteratedDeriv 2 w)
      + (C.ND2 + C.ND7 * t2) * wl2 rho 0 12 (iteratedDeriv 3 w) + C.ND1 * wl2 rho 0 12 (iteratedDeriv 4 w)
      ≤ C.ND4 * (normsOf S w).A + C.ND5 * (normsOf S w).W1 + (C.ND3 + C.ND6 * t2 + C.ND8 * t2 ^ 2) * (normsOf S w).B
        + (C.ND2 + C.ND7 * t2) * (normsOf S w).W3 + C.ND1 * (normsOf S w).D4 := by
    have := mul_le_mul_of_nonneg_left ((c0 0 (by norm_num)).trans_eq nA) d4
    have := mul_le_mul_of_nonneg_left ((c0 1 (by norm_num)).trans_eq nW1) d5
    have := mul_le_mul_of_nonneg_left ((c0 2 (by norm_num)).trans_eq nB) K1.2.2.1
    have := mul_le_mul_of_nonneg_left ((c0 3 (by norm_num)).trans_eq nW3) K1.2.2.2.1
    have := mul_le_mul_of_nonneg_left ((c0 4 le_rfl).trans_eq nD4) d1
    linarith
  have sum2 : C.NF7 * wl2 rho 12 S.xChi0 (iteratedDeriv 0 w) + C.NF7 * wl2 rho 12 S.xChi0 (iteratedDeriv 1 w)
      + (C.NF3 + C.NF4 * s + C.NF6 * s ^ 2) * wl2 rho 12 S.xChi0 (iteratedDeriv 2 w)
      + (C.NF2 + C.NF5 * s) * wl2 rho 12 S.xChi0 (iteratedDeriv 3 w) + C.NF1 * wl2 rho 12 S.xChi0 (iteratedDeriv 4 w)
      ≤ C.NF7 * (normsOf S w).A + C.NF7 * (normsOf S w).W1 + (C.NF3 + C.NF4 * s + C.NF6 * s ^ 2) * (normsOf S w).B
        + (C.NF2 + C.NF5 * s) * (normsOf S w).W3 + C.NF1 * (normsOf S w).D4 := by
    have := mul_le_mul_of_nonneg_left ((c12 0 (by norm_num)).trans_eq nA) g7
    have := mul_le_mul_of_nonneg_left ((c12 1 (by norm_num)).trans_eq nW1) g7
    have := mul_le_mul_of_nonneg_left ((c12 2 (by norm_num)).trans_eq nB) K2.2.2.1
    have := mul_le_mul_of_nonneg_left ((c12 3 (by norm_num)).trans_eq nW3) K2.2.2.2.1
    have := mul_le_mul_of_nonneg_left ((c12 4 le_rfl).trans_eq nD4) g1
    linarith
  have sum3 : C.NF7 * wl2 rho S.xChi0 S.xChi1 (iteratedDeriv 0 w) + C.NF7 * wl2 rho S.xChi0 S.xChi1 (iteratedDeriv 1 w)
      + (C.NF3 + C.NF4 * s + C.NF6 * s ^ 2) * wl2 rho S.xChi0 S.xChi1 (iteratedDeriv 2 w)
      + (C.NF2 + C.NF5 * s) * wl2 rho S.xChi0 S.xChi1 (iteratedDeriv 3 w)
      + C.NF1 * wl2 rho S.xChi0 S.xChi1 (iteratedDeriv 4 w)
      ≤ C.SRW * (C.NF7 * wstrip P + C.NF7 * (normsOf S w).V0 + (C.NF3 + C.NF4 * s + C.NF6 * s ^ 2) * (normsOf S w).V1
        + (C.NF2 + C.NF5 * s) * (normsOf S w).V2 + C.NF1 * (normsOf S w).V3) := by
    have b0 := (stripRW 0 (by norm_num)).trans (mul_le_mul_of_nonneg_left hw0 hSRW0)
    have b1 := (stripRW 1 (by norm_num)).trans (mul_le_mul_of_nonneg_left v0 hSRW0)
    have b2 := (stripRW 2 (by norm_num)).trans (mul_le_mul_of_nonneg_left v1 hSRW0)
    have b3 := (stripRW 3 (by norm_num)).trans (mul_le_mul_of_nonneg_left v2 hSRW0)
    have b4 := (stripRW 4 le_rfl).trans (mul_le_mul_of_nonneg_left v3 hSRW0)
    calc _ ≤ C.NF7 * (C.SRW * wstrip P) + C.NF7 * (C.SRW * (normsOf S w).V0)
          + (C.NF3 + C.NF4 * s + C.NF6 * s ^ 2) * (C.SRW * (normsOf S w).V1)
          + (C.NF2 + C.NF5 * s) * (C.SRW * (normsOf S w).V2) + C.NF1 * (C.SRW * (normsOf S w).V3) := by
          gcongr ?_ + ?_ + ?_ + ?_ + ?_
          · exact mul_le_mul_of_nonneg_left b0 g7
          · exact mul_le_mul_of_nonneg_left b1 g7
          · exact mul_le_mul_of_nonneg_left b2 K2.2.2.1
          · exact mul_le_mul_of_nonneg_left b3 K2.2.2.2.1
          · exact mul_le_mul_of_nonneg_left b4 g1
      _ = _ := by ring
  -- assembly
  have hsplit : ipRho S F G = (∫ x in (0 : ℝ)..12, rho x * F x * G x) + (∫ x in (12 : ℝ)..S.xChi0, rho x * F x * G x)
      + ∫ x in S.xChi0..S.xChi1, rho x * F x * G x := by
    unfold ipRho
    have i012 := ii_mono le_rfl (by norm_num : (0 : ℝ) ≤ 12) (by linarith) (gI.ii hb)
    have i12x := ii_mono (by norm_num : (0 : ℝ) ≤ 12) (by linarith) hx0b (gI.ii hb)
    have ixb := ii_mono (by linarith) hx0b le_rfl (gI.ii hb)
    rw [integral_add_adjacent_intervals i012 i12x, integral_add_adjacent_intervals (i012.trans i12x) ixb]
  have eND : ND C CE (normsOf S w) P R + E2NS C CE (normsOf S w) P R
      = ((C.ND4 * (normsOf S w).A + C.ND5 * (normsOf S w).W1 + (C.ND3 + C.ND6 * t2 + C.ND8 * t2 ^ 2) * (normsOf S w).B
          + (C.ND2 + C.ND7 * t2) * (normsOf S w).W3 + C.ND1 * (normsOf S w).D4)
          + (C.NF7 * (normsOf S w).A + C.NF7 * (normsOf S w).W1 + (C.NF3 + C.NF4 * s + C.NF6 * s ^ 2) * (normsOf S w).B
          + (C.NF2 + C.NF5 * s) * (normsOf S w).W3 + C.NF1 * (normsOf S w).D4)
          + C.SRW * (C.NF7 * wstrip P + C.NF7 * (normsOf S w).V0 + (C.NF3 + C.NF4 * s + C.NF6 * s ^ 2) * (normsOf S w).V1
          + (C.NF2 + C.NF5 * s) * (normsOf S w).V2 + C.NF1 * (normsOf S w).V3)) := by
    simp only [ND, E2NS, t2, s]; ring
  have hNDNS : 0 ≤ ND C CE (normsOf S w) P R + E2NS C CE (normsOf S w) P R := by
    have hA : 0 ≤ (normsOf S w).A := Real.sqrt_nonneg _
    have hW1 : 0 ≤ (normsOf S w).W1 := Real.sqrt_nonneg _
    have hB : 0 ≤ (normsOf S w).B := Real.sqrt_nonneg _
    have hW3 : 0 ≤ (normsOf S w).W3 := Real.sqrt_nonneg _
    have hD4 : 0 ≤ (normsOf S w).D4 := Real.sqrt_nonneg _
    have hV0 : 0 ≤ (normsOf S w).V0 := Real.sqrt_nonneg _
    have hV1 : 0 ≤ (normsOf S w).V1 := Real.sqrt_nonneg _
    have hV2 : 0 ≤ (normsOf S w).V2 := Real.sqrt_nonneg _
    have hV3 : 0 ≤ (normsOf S w).V3 := Real.sqrt_nonneg _
    have hws : 0 ≤ wstrip P := mul_nonneg (Real.sqrt_nonneg _) hS0
    have k3 := K1.2.2.1; have k4 := K1.2.2.2.1; have l3 := K2.2.2.1; have l4 := K2.2.2.2.1
    rw [eND]
    (repeat' (first | assumption | apply add_nonneg | apply mul_nonneg | apply pow_nonneg)) <;>
      first | assumption | positivity
  have key : ipRho S F G ≤ (ND C CE (normsOf S w) P R + E2NS C CE (normsOf S w) P R) * nG := by
    rw [hsplit, eND]
    have m1 := z1.trans (mul_le_mul_of_nonneg_right sum1 hnG)
    have m2 := z2.trans (mul_le_mul_of_nonneg_right sum2 hnG)
    have m3 := z3.trans (mul_le_mul_of_nonneg_right sum3 hnG)
    calc _ ≤ _ := add_le_add (add_le_add m1 m2) m3
      _ = _ := by ring
  unfold rhsE2nl
  exact key.trans (mul_le_mul_of_nonneg_left hDq hNDNS)

/-- info: 'CWFlow.Hairclip.E02S.E2N.E2_nl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E2_nl

end CWFlow.Hairclip.E02S.E2N
