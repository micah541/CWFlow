import CWFlow.Hairclip.E02S.Drho
import CWFlow.Hairclip.EI.JoinReg

/-!
# WP20P: the two split identities `E0_split_statement`, `E2_split_statement`, proved

`χ·(Lw + Φ_F + N(w) + M) = Lw̃ − [L,χ]w + χM + χΦ_F + χN(w)` pointwise (`ring`), so the pairings split by linearity of
the integral once each of the five products `ρ·piece·g` (`g = w̃` or `D_ρw̃`) is interval integrable on `[0, x_χ₁]`.

Integrability route (adapted from `EI/JoinReg`, `EI/JoinSplit`): the predicate `GA b f` = a.e.-strongly measurable and
a.e. bounded on `(0, b]` (no global measurability needed: `w` is arbitrary outside `(−1, 61)`), closed under sums and
products; continuous functions on `[0, b]` and the `BM` functions of `Drho.lean` (the fourth derivative of `w̃`, `φ″`) are
`GA`. The pieces `χM`, `χΦ_F`, `χN(w)` are continuous on `[0, x_χ₁]` because the denominators `1 − k(u₀ + w)` and
`1 − ku₀` are `≥ AG_MIN > 0` there (`NumE0T.drift` + `E0Box`); `Φ_F`, `N_low` through `EIJoin.GP_contDiffAt`,
`EIJoin.GN_contDiffAt`.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.EI CWFlow.Hairclip.K6

/-! ### `GA`: a.e. bounded, a.e.-strongly measurable on `(0, b]` -/

/-- `f` is a.e.-strongly measurable and a.e. bounded on `(0, b]`. -/
def GA (b : ℝ) (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Ioc 0 b)) ∧ ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict (Ioc 0 b)), |f x| ≤ M

namespace GA

variable {b : ℝ} {f g : ℝ → ℝ}

theorem ii (hb : 0 ≤ b) (hf : GA b f) : IntervalIntegrable f volume 0 b := by
  obtain ⟨hm, M, hM⟩ := hf
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  refine ⟨hm, HasFiniteIntegral.restrict_of_bounded (C := M) measure_Ioc_lt_top ?_⟩
  filter_upwards [hM] with x hx
  rwa [Real.norm_eq_abs]

theorem mul (hf : GA b f) (hg : GA b g) : GA b fun x => f x * g x := by
  obtain ⟨hfm, Mf, hMf⟩ := hf; obtain ⟨hgm, Mg, hMg⟩ := hg
  refine ⟨hfm.mul hgm, |Mf| * |Mg|, ?_⟩
  filter_upwards [hMf, hMg] with x h1 h2
  rw [abs_mul]
  exact mul_le_mul (h1.trans (le_abs_self _)) (h2.trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)

theorem add (hf : GA b f) (hg : GA b g) : GA b fun x => f x + g x := by
  obtain ⟨hfm, Mf, hMf⟩ := hf; obtain ⟨hgm, Mg, hMg⟩ := hg
  refine ⟨hfm.add hgm, Mf + Mg, ?_⟩
  filter_upwards [hMf, hMg] with x h1 h2
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem neg (hf : GA b f) : GA b fun x => -f x := by
  obtain ⟨hfm, Mf, hMf⟩ := hf
  exact ⟨hfm.neg, Mf, by filter_upwards [hMf] with x h1; rwa [abs_neg]⟩

theorem sub (hf : GA b f) (hg : GA b g) : GA b fun x => f x - g x := by
  have := hf.add hg.neg
  simpa [sub_eq_add_neg] using this

theorem of_cont (hc : ContinuousOn f (Icc 0 b)) : GA b f := by
  refine ⟨(hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn hc
  refine ⟨M, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [Real.norm_eq_abs] using hM x (Ioc_subset_Icc_self hx)

theorem of_BM {Bv : Finset ℝ} (hf : BM b Bv f) : GA b f := by
  obtain ⟨hm, M, hM⟩ := hf
  refine ⟨hm.aestronglyMeasurable, M, ?_⟩
  have hB : ∀ᵐ x ∂(volume.restrict (Ioc 0 b)), x ∉ (Bv : Set ℝ) :=
    ae_restrict_of_ae (Bv.finite_toSet.countable.ae_notMem volume)
  filter_upwards [hB, ae_restrict_mem measurableSet_Ioc] with x hxB hx
  exact hM x (Ioc_subset_Icc_self hx) (by simpa using hxB)

end GA

/-! ### Setting -/

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : E02C} {α : ℝ} {w : ℝ → ℝ}

theorem xChi1_nonneg (hhi : S.sigmaTip ≤ -2.249) : 0 ≤ S.xChi1 := by unfold Shrinker.xChi1; linarith

theorem Icc_sub61 (hlo : -2.25 ≤ S.sigmaTip) : Icc (0 : ℝ) S.xChi1 ⊆ Ioo (-1) 61 := fun x hx =>
  ⟨by linarith [hx.1], by linarith [hx.2, xChi1_le hlo]⟩

/-- Jets of `w` up to order 4 are continuous on `[0, x_χ₁]`. -/
theorem cont_wj (hlo : -2.25 ≤ S.sigmaTip) (hr : EIReg D B w) (j : ℕ) (hj : j ≤ 4) :
    ContinuousOn (iteratedDeriv j w) (Icc 0 S.xChi1) :=
  (continuousOn_iteratedDeriv_of isOpen_Ioo hr.w4 (by exact_mod_cast hj)).mono (Icc_sub61 hlo)

theorem cont_w (hlo : -2.25 ≤ S.sigmaTip) (hr : EIReg D B w) : ContinuousOn w (Icc 0 S.xChi1) := by
  simpa using cont_wj hlo hr 0 (by norm_num)

theorem cont_w1 (hlo : -2.25 ≤ S.sigmaTip) (hr : EIReg D B w) : ContinuousOn (deriv w) (Icc 0 S.xChi1) := by
  simpa [iteratedDeriv_one] using cont_wj hlo hr 1 (by norm_num)

/-- The denominators: `0 < 1 − k(u₀ + w)` and `0 < 1 − ku₀` on `[0, x_χ₁]` (`NumE0T.drift` + `E0Box`). -/
theorem denoms (hlo : -2.25 ≤ S.sigmaTip) (hT : NumE0T S D C) (hag : 0 < C.AG_MIN) (h0 : E0Box α w) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) S.xChi1) :
    0 < 1 - S.k x * (u0 D α x + w x) ∧ 0 < 1 - S.k x * u0 D α x := by
  have hd := (hT.drift x hx α h0.1).1
  have hw : |w x| ≤ 0.02 := h0.2 x ⟨hx.1, hx.2.trans (xChi1_le hlo)⟩
  have e : u0d D α x 0 = u0 D α x := by simp [u0d]
  rw [e] at hd
  have hk := abs_nonneg (S.k x)
  have h1 : S.k x * (u0 D α x + w x) ≤ |S.k x| * (|u0 D α x| + 0.02) := by
    calc S.k x * (u0 D α x + w x) ≤ |S.k x * (u0 D α x + w x)| := le_abs_self _
      _ = |S.k x| * |u0 D α x + w x| := abs_mul _ _
      _ ≤ |S.k x| * (|u0 D α x| + 0.02) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) hk
  have h2 : S.k x * u0 D α x ≤ |S.k x| * (|u0 D α x| + 0.02) := by
    calc S.k x * u0 D α x ≤ |S.k x * u0 D α x| := le_abs_self _
      _ = |S.k x| * |u0 D α x| := abs_mul _ _
      _ ≤ |S.k x| * (|u0 D α x| + 0.02) := mul_le_mul_of_nonneg_left (by linarith) hk
  constructor <;> linarith

theorem ga_cont_global {f : ℝ → ℝ} (hf : Continuous f) : GA S.xChi1 f := GA.of_cont hf.continuousOn

theorem cont_chi : Continuous S.chi := (contDiff_chi S).continuous

/-! ### The pieces are `GA` -/

section pieces

variable (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hr : EIReg D B w) (ht : E02Tip w)
  (hT : NumE0T S D C) (hag : 0 < C.AG_MIN) (h0 : E0Box α w)
include hlo

theorem ga_dphi2 : GA S.xChi1 dphi2 := by
  refine GA.of_BM (Bv := ∅) ⟨measurable_deriv _, 1.2 + 1.21, fun x hx _ => ?_⟩
  have h := phi_bounds ⟨hx.1, hx.2.trans (xChi1_le hlo)⟩
  have h1 : |dphi x| ≤ 1.1 := by rw [abs_le] at h ⊢; constructor <;> nlinarith [h.1.1, h.1.2]
  have h2 : dphi x ^ 2 ≤ 1.21 := by
    have := abs_le.mp h1; nlinarith [this.1, this.2]
  have := abs_le.mp h.2
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (dphi x)]

include hhi hr ht in
/-- Jets of `w̃` up to order 4 are `GA` on `(0, x_χ₁]`. -/
theorem ga_vj (j : ℕ) (hj : j ≤ 4) : GA S.xChi1 (iteratedDeriv j (wTilde S w)) := by
  have hv := specClass_wTilde hlo hhi hr ht
  rcases Nat.lt_or_ge j 4 with h | h
  · have hsub : Icc (0 : ℝ) S.xChi1 ⊆ Ioo (-1) (S.xChi1 + 1) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact GA.of_cont ((continuousOn_iteratedDeriv_of isOpen_Ioo hv.c3 (by exact_mod_cast (by omega : j ≤ 3))).mono hsub)
  · obtain rfl : j = 4 := le_antisymm hj h
    obtain ⟨Bv, -, M4, hM4⟩ := hv.c4
    exact GA.of_BM (Bv := Bv) ⟨measurable_iteratedDeriv_succ _ 3, M4, hM4⟩

/-- `L v` is `GA` once the jets of `v` are. -/
theorem ga_LAt {v : ℝ → ℝ} (hv : ∀ j ≤ 4, GA S.xChi1 (iteratedDeriv j v)) : GA S.xChi1 (LAt S v) := by
  have ck := ga_cont_global (S := S) (EIMod.continuous_k S)
  have cm := ga_cont_global (S := S) (EIMod.continuous_m S)
  have cp := ga_cont_global (S := S) (EIMod.continuous_p S)
  have cq := ga_cont_global (S := S) (EIMod.continuous_q S)
  have e : LAt S v = fun x => -iteratedDeriv 4 v x - (S.k x * S.k x) * iteratedDeriv 2 v x
      - ((5 * S.k x) * S.m x + (1 / 4) * S.q x) * iteratedDeriv 1 v x
      + (1 / 4 + (-3) * (S.m x * S.m x) + (-1) * (S.k x * S.p x)) * iteratedDeriv 0 v x := by
    funext x; simp only [LAt, Lop, l1, c0, iteratedDeriv_one, iteratedDeriv_zero]; ring
  rw [e]
  have c14 : GA S.xChi1 fun _ : ℝ => (1 / 4 : ℝ) := ga_cont_global (S := S) continuous_const
  have c5 : GA S.xChi1 fun _ : ℝ => (5 : ℝ) := ga_cont_global (S := S) continuous_const
  have cm3 : GA S.xChi1 fun _ : ℝ => (-3 : ℝ) := ga_cont_global (S := S) continuous_const
  have cm1 : GA S.xChi1 fun _ : ℝ => (-1 : ℝ) := ga_cont_global (S := S) continuous_const
  exact ((((hv 4 le_rfl).neg).sub ((ck.mul ck).mul (hv 2 (by norm_num)))).sub
    (((c5.mul ck).mul cm |>.add (c14.mul cq)).mul (hv 1 (by norm_num)))).add
    (((c14.add (cm3.mul (cm.mul cm))).add (cm1.mul (ck.mul cp))).mul (hv 0 (by norm_num)))

include hhi hr ht in
theorem ga_Drho : GA S.xChi1 (Drho (wTilde S w)) := by
  have e : Drho (wTilde S w) = fun x => iteratedDeriv 4 (wTilde S w) x
      - (fun _ : ℝ => (2 : ℝ)) x * dphi x * iteratedDeriv 3 (wTilde S w) x
      + (dphi x * dphi x - dphi2 x) * iteratedDeriv 2 (wTilde S w) x := by
    funext x; unfold Drho; ring
  rw [e]
  have cd := ga_cont_global (S := S) continuous_dphiE
  have c2 : GA S.xChi1 fun _ : ℝ => (2 : ℝ) := ga_cont_global (S := S) continuous_const
  exact ((ga_vj hlo hhi hr ht 4 le_rfl).sub ((c2.mul cd).mul (ga_vj hlo hhi hr ht 3 (by norm_num)))).add
    (((cd.mul cd).sub (ga_dphi2 hlo)).mul (ga_vj hlo hhi hr ht 2 (by norm_num)))

include hr in
theorem ga_wj (j : ℕ) (hj : j ≤ 4) : GA S.xChi1 (iteratedDeriv j w) := GA.of_cont (cont_wj hlo hr j hj)

include hr in
theorem cont_wTilde : ContinuousOn (wTilde S w) (Icc 0 S.xChi1) := by
  have e : wTilde S w = fun x => S.chi x * w x := rfl
  rw [e]; exact cont_chi.continuousOn.mul (cont_w hlo hr)

/-! #### `χM`, `χΦ_F`, `χN(w)` are continuous on `[0, x_χ₁]` -/

include hr hT hag h0 in
theorem cont_MAt (a b β : ℝ) : ContinuousOn (MAt S D α a b β (uOf D α w)) (Icc 0 S.xChi1) := by
  have hu4 : ContDiffOn ℝ 4 (uOf D α w) (Ioo (-1) 61) := by
    have e : uOf D α w = fun x => u0 D α x + w x := rfl
    rw [e]; exact (u0_contDiff D α).contDiffOn.add hr.w4
  have cu : ContinuousOn (uOf D α w) (Icc 0 S.xChi1) := hu4.continuousOn.mono (Icc_sub61 hlo)
  have cu1 : ContinuousOn (deriv (uOf D α w)) (Icc 0 S.xChi1) := by
    have := (continuousOn_iteratedDeriv_of isOpen_Ioo hu4 (j := 1) (by norm_num)).mono (Icc_sub61 hlo)
    simpa [iteratedDeriv_one] using this
  have ck := (EIMod.continuous_k S).continuousOn (s := Icc 0 S.xChi1)
  have cq := (EIMod.continuous_q S).continuousOn (s := Icc 0 S.xChi1)
  have cp := (EIMod.continuous_p S).continuousOn (s := Icc 0 S.xChi1)
  have cc := (EIMod.continuous_cosTh S).continuousOn (s := Icc 0 S.xChi1)
  have cs := (EIMod.continuous_sinTh S).continuousOn (s := Icc 0 S.xChi1)
  have cps := D.psi3_contDiff.continuous.continuousOn (s := Icc 0 S.xChi1)
  have ch := D.h2_contDiff.continuous.continuousOn (s := Icc 0 S.xChi1)
  have hden : ∀ x ∈ Icc (0 : ℝ) S.xChi1, alG (S.k x) (uOf D α w x) ≠ 0 := fun x hx =>
    (denoms hlo hT hag h0 hx).1.ne'
  have cal : ContinuousOn (fun x => alG (S.k x) (uOf D α w x)) (Icc 0 S.xChi1) := by
    unfold alG; exact continuousOn_const.sub (ck.mul cu)
  have cA : ContinuousOn (fun x => A1 (S.k x) (S.q x) (uOf D α w x) (deriv (uOf D α w) x)) (Icc 0 S.xChi1) := by
    unfold A1; exact cu.neg.add ((cu1.mul cq).div cal hden)
  have cB : ContinuousOn (fun x => B1 (S.k x) (cosTh S x) (uOf D α w x) (deriv (uOf D α w) x)) (Icc 0 S.xChi1) := by
    unfold B1; exact (cu1.mul cc).div cal hden
  have e : MAt S D α a b β (uOf D α w) = fun x => -β * D.psi3 x - 2 * α * β * D.h2 x - a * S.p x
      - b * (-sinTh S x) + a * A1 (S.k x) (S.q x) (uOf D α w x) (deriv (uOf D α w) x)
      + b * B1 (S.k x) (cosTh S x) (uOf D α w x) (deriv (uOf D α w) x) := by
    funext x; simp only [MAt, EIMod.psi2_eq]
  rw [e]
  exact (((((continuousOn_const.mul cps).sub (continuousOn_const.mul ch)).sub (continuousOn_const.mul cp)).sub
    (continuousOn_const.mul cs.neg)).add (continuousOn_const.mul cA)).add (continuousOn_const.mul cB)

include hT hag h0 in
theorem cont_PhiF : ContinuousOn (PhiF S D α) (Icc 0 S.xChi1) := by
  rw [EIJoin.PhiF_eq_GP]
  have hJ : Continuous fun y => fun i => EIJoin.fP D S α i y := by
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [EIMod.continuous_k S, EIMod.continuous_m S, EIMod.continuous_p S, EIMod.continuous_q S,
      by show Continuous (u0 D α); simpa using EIMod.continuous_u0j D α 0 (by norm_num),
      by show Continuous (deriv (u0 D α)); simpa [iteratedDeriv_one] using EIMod.continuous_u0j D α 1 (by norm_num),
      EIMod.continuous_u0j D α 2 (by norm_num), EIMod.continuous_u0j D α 3 (by norm_num),
      EIMod.continuous_u0j D α 4 le_rfl, D.psi3_contDiff.continuous, D.h2_contDiff.continuous]
  intro x hx
  have hne : 1 - EIJoin.fP D S α 0 x * EIJoin.fP D S α 4 x ≠ 0 := by
    simpa [EIJoin.fP] using (denoms hlo hT hag h0 hx).2.ne'
  exact ((EIJoin.GP_contDiffAt D.lamt α _ hne).continuousAt.comp hJ.continuousAt).continuousWithinAt

include hr hT hag h0 in
theorem cont_NAt : ContinuousOn (NAt S D α w) (Icc 0 S.xChi1) := by
  have e : NAt S D α w = fun x => cAt S D α w x * iteratedDeriv 4 w x + NlowAt S D α w x := by
    funext x; exact NAt_eq S D α w x
  rw [e, EIJoin.NlowAt_eq_GN]
  have ck := (EIMod.continuous_k S).continuousOn (s := Icc 0 S.xChi1)
  have cu0 : ContinuousOn (u0 D α) (Icc 0 S.xChi1) := by
    simpa using (EIMod.continuous_u0j D α 0 (by norm_num)).continuousOn
  have cu01 : ContinuousOn (deriv (u0 D α)) (Icc 0 S.xChi1) := by
    simpa [iteratedDeriv_one] using (EIMod.continuous_u0j D α 1 (by norm_num)).continuousOn
  have hJ : ContinuousOn (fun y => fun i => EIJoin.fN D S α w i y) (Icc 0 S.xChi1) := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    exacts [ck, (EIMod.continuous_m S).continuousOn, (EIMod.continuous_p S).continuousOn,
      (EIMod.continuous_q S).continuousOn, cu0, cu01,
      (EIMod.continuous_u0j D α 2 (by norm_num)).continuousOn, (EIMod.continuous_u0j D α 3 (by norm_num)).continuousOn,
      (EIMod.continuous_u0j D α 4 le_rfl).continuousOn, cont_w hlo hr, cont_w1 hlo hr,
      cont_wj hlo hr 2 (by norm_num), cont_wj hlo hr 3 (by norm_num)]
  have cN : ContinuousOn (fun y => EIJoin.GN (fun i => EIJoin.fN D S α w i y)) (Icc 0 S.xChi1) := by
    intro x hx
    have h1 : 1 - EIJoin.fN D S α w 0 x * (EIJoin.fN D S α w 4 x + EIJoin.fN D S α w 9 x) ≠ 0 := by
      simpa [EIJoin.fN] using (denoms hlo hT hag h0 hx).1.ne'
    have h2 : 1 - EIJoin.fN D S α w 0 x * EIJoin.fN D S α w 4 x ≠ 0 := by
      simpa [EIJoin.fN] using (denoms hlo hT hag h0 hx).2.ne'
    exact (EIJoin.GN_contDiffAt _ h1 h2).continuousAt.comp_continuousWithinAt (hJ x hx)
  have cal : ContinuousOn (fun x => alG (S.k x) (u0 D α x + w x)) (Icc 0 S.xChi1) := by
    unfold alG; exact continuousOn_const.sub (ck.mul (cu0.add (cont_w hlo hr)))
  have cS : ContinuousOn (fun x => alG (S.k x) (u0 D α x + w x) ^ 2 + (deriv (u0 D α) x + deriv w x) ^ 2)
      (Icc 0 S.xChi1) := (cal.pow 2).add ((cu01.add (cont_w1 hlo hr)).pow 2)
  have hpos : ∀ x ∈ Icc (0 : ℝ) S.xChi1,
      0 < alG (S.k x) (u0 D α x + w x) ^ 2 + (deriv (u0 D α) x + deriv w x) ^ 2 := by
    intro x hx
    have := (denoms hlo hT hag h0 hx).1
    unfold alG; positivity
  have cJ : ContinuousOn (fun x => Jinv (S.k x) (u0 D α x + w x) (deriv (u0 D α) x + deriv w x)) (Icc 0 S.xChi1) := by
    unfold Jinv Jg
    exact (Real.continuous_sqrt.comp_continuousOn cS).inv₀ fun x hx => (Real.sqrt_pos.2 (hpos x hx)).ne'
  have cc : ContinuousOn (cAt S D α w) (Icc 0 S.xChi1) := by
    have e2 : cAt S D α w = fun x => 1 - Jinv (S.k x) (u0 D α x + w x) (deriv (u0 D α) x + deriv w x) ^ 4 := by
      funext x; rfl
    rw [e2]; exact continuousOn_const.sub (cJ.pow 4)
  exact (cc.mul (cont_wj hlo hr 4 le_rfl)).add cN

end pieces

/-! ### The split identities -/

/-- Generic split: for any `GA` test function `g`, the pairing of `∂_τw̃` with `g` splits into the five pieces. -/
theorem split_generic (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hr : EIReg D B w) (ht : E02Tip w)
    (hT : NumE0T S D C) (hag : 0 < C.AG_MIN) (h0 : E0Box α w) (a b β : ℝ) {g : ℝ → ℝ} (hg : GA S.xChi1 g) :
    ipRho S (wtTau S D α a b β w) g
      = ipRho S (pLin S w) g - ipRho S (pComm S w) g + ipRho S (pMod S D α a b β w) g + ipRho S (pForc S D α) g
        + ipRho S (pNl S D α w) g := by
  have hb := xChi1_nonneg hhi
  have gr : GA S.xChi1 rho := ga_cont_global (S := S) continuous_rhoE
  have gchi : GA S.xChi1 S.chi := ga_cont_global cont_chi
  have gvj := fun j (hj : j ≤ 4) => ga_vj hlo hhi hr ht j hj
  have gwj := fun j (hj : j ≤ 4) => ga_wj hlo hr j hj
  have gLv : GA S.xChi1 (pLin S w) := ga_LAt hlo gvj
  have gLw : GA S.xChi1 (LAt S w) := ga_LAt hlo gwj
  have gC : GA S.xChi1 (pComm S w) := gLv.sub (gchi.mul gLw)
  have gM : GA S.xChi1 (pMod S D α a b β w) := gchi.mul (GA.of_cont (cont_MAt hlo hr hT hag h0 a b β))
  have gF : GA S.xChi1 (pForc S D α) := gchi.mul (GA.of_cont (cont_PhiF hlo hT hag h0))
  have gN : GA S.xChi1 (pNl S D α w) := gchi.mul (GA.of_cont (cont_NAt hlo hr hT hag h0))
  have ii : ∀ f, GA S.xChi1 f → IntervalIntegrable (fun x => rho x * f x * g x) volume 0 S.xChi1 :=
    fun f hf => ((gr.mul hf).mul hg).ii hb
  unfold ipRho
  have e : (fun x => rho x * wtTau S D α a b β w x * g x)
      = fun x => rho x * pLin S w x * g x - rho x * pComm S w x * g x + rho x * pMod S D α a b β w x * g x
          + rho x * pForc S D α x * g x + rho x * pNl S D α w x * g x := by
    funext x
    simp only [wtTau, wRHS1, pLin, pComm, pMod, pForc, pNl]
    ring
  rw [e, integral_add (((ii _ gLv).sub (ii _ gC)).add (ii _ gM) |>.add (ii _ gF)) (ii _ gN),
    integral_add (((ii _ gLv).sub (ii _ gC)).add (ii _ gM)) (ii _ gF),
    integral_add ((ii _ gLv).sub (ii _ gC)) (ii _ gM), integral_sub (ii _ gLv) (ii _ gC)]

/-- **E0 split identity** (WP20P). -/
theorem E0_split : E0_split_statement := by
  intro S D B C α a b β w hlo hhi hr ht hT hag h0
  exact split_generic hlo hhi hr ht hT hag h0 a b β (GA.of_cont (cont_wTilde hlo hr))

/-- **E2 split identity** (WP20P). -/
theorem E2_split : E2_split_statement := by
  intro S D B C α a b β w hlo hhi hr ht hT hag h0
  exact split_generic hlo hhi hr ht hT hag h0 a b β (ga_Drho hlo hhi hr ht)

/-- info: 'CWFlow.Hairclip.E02S.E0_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E0_split
/-- info: 'CWFlow.Hairclip.E02S.E2_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E2_split

end CWFlow.Hairclip.E02S
