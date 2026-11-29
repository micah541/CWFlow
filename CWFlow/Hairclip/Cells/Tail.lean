import CWFlow.Hairclip.Cells.Reflected
import CWFlow.Hairclip.Cells.Compare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# WP-22: proof of `tail_statement` (the tail lemma, first touch)

`ℓ = max(L_F, E)`, `E = N e^{−ρ(t−τ_t)}`, `Ā = κ√ℓ`. Continuous induction on `{Y ≤ ℓ ∧ g ≤ Ā}`:

* scaled state (`scaled_anchor`): with `λ² = ℓ/N ≤ 1`, `x′ = x/λ`, `a′ = g/λ ≤ κ√N ≤ a*`, `Lyap(x′) = ΛN/ℓ` in the
  anchor cell, joint scaling and the anchor certificate give `totS(g, x) ≤ U_s Λ ≤ −ρΛ`;
* `Y`: from the last zero `s′` of `Y − ℓ`, `(Y − ℓ)(t) − (Y − ℓ)(s′) ≤ ∫(2(totS + F₀) + ρℓ) ≤ 0`
  (`ℓ(s′) − ℓ(t) ≤ ρ∫ℓ`, `ρℓ ≥ ρL_F ≥ 2F₀`);
* `α`: `Ā` has a right derivative `≥ −(ρ/2)Ā`; where `g > Ā`, `(g − Ā)′ ≤ −|λ̃|(g − Ā) < 0` because
  `β(g, Λ) < (|λ̃| − ρ/2)κ√ℓ` near the point (whole-tail condition at `l = ℓ`).
-/

open Set Real MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Cells

theorem VState.smul_smul_inv (x : VState) {l : ℝ} (hl : l ≠ 0) : (x.smul (1 / l)).smul l = x := by
  obtain ⟨A, B, D4, V0, V2, V4⟩ := x
  simp only [VState.smul, VState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp

/-- The scaled anchor bound. -/
theorem scaled_anchor {totS : Rhs} {tl : Tail} (hanc : AnchorBound totS tl) (hJ : JointScaling totS)
    {N ℓ κ Λv gv : ℝ} {xv : VState} (hN : 0 < N) (hℓ : 0 < ℓ) (hℓN : ℓ ≤ N) (hastar : 0 ≤ (tl.astar : ℝ))
    (hκN : κ ^ 2 * N ≤ (tl.astar : ℝ) ^ 2) (hg0 : 0 ≤ gv) (hg : gv ≤ κ * Real.sqrt ℓ) (hx : xv.Nonneg)
    (hly : lyap xv = Λv) (hlo : (tl.lo : ℝ) ≤ Λv * N / ℓ) (hhi : Λv * N / ℓ ≤ tl.hi) :
    totS gv xv ≤ (tl.Us : ℝ) * Λv := by
  set l := Real.sqrt (ℓ / N) with hldef
  have hq : 0 < ℓ / N := div_pos hℓ hN
  have hl : 0 < l := Real.sqrt_pos.2 hq
  have hl2 : l ^ 2 = ℓ / N := Real.sq_sqrt hq.le
  have hl1 : l ≤ 1 := by
    rw [hldef, Real.sqrt_le_one]
    exact (div_le_one hN).2 hℓN
  clear_value l
  set a' := gv / l
  set x' := xv.smul (1 / l)
  have hx' : x'.Nonneg := hx.smul (by positivity)
  have hxx : x'.smul l = xv := xv.smul_smul_inv hl.ne'
  have haa : l * a' = gv := by simp only [a']; field_simp
  have hJ' := hJ l a' x' hl hl1 (div_nonneg hg0 hl.le) hx'
  rw [haa, hxx] at hJ'
  have hlyx : lyap x' = Λv * N / ℓ := by
    simp only [x']
    rw [lyap_smul, hly, div_pow, one_pow, hl2]
    field_simp
  -- `a' ≤ a*` through squares
  have hg2 : gv ^ 2 ≤ κ ^ 2 * ℓ := by
    have := pow_le_pow_left₀ hg0 hg 2
    rwa [mul_pow, Real.sq_sqrt hℓ.le] at this
  have ha2 : a' ^ 2 ≤ (tl.astar : ℝ) ^ 2 := by
    have : a' ^ 2 = gv ^ 2 * N / ℓ := by simp only [a']; rw [div_pow, hl2]; field_simp
    rw [this]
    calc gv ^ 2 * N / ℓ ≤ κ ^ 2 * ℓ * N / ℓ := by gcongr
      _ = κ ^ 2 * N := by field_simp
      _ ≤ _ := hκN
  have ha' : a' ≤ tl.astar := (pow_le_pow_iff_left₀ (div_nonneg hg0 hl.le) hastar two_ne_zero).1 ha2
  have hanc' := hanc a' x' (div_nonneg hg0 hl.le) ha' hx' (by rw [hlyx]; exact hlo) (by rw [hlyx]; exact hhi)
  rw [hlyx] at hanc'
  calc totS gv xv ≤ l ^ 2 * totS a' x' := hJ'
    _ ≤ l ^ 2 * ((tl.Us : ℝ) * (Λv * N / ℓ)) := mul_le_mul_of_nonneg_left hanc' (sq_nonneg l)
    _ = (tl.Us : ℝ) * Λv := by rw [hl2]; field_simp

theorem tail_lemma : tail_statement := by
  intro totS F0 twoC ac tl τt σ Λ Y g x hnn hanc hJ hτσ hF0 htwoC hρ hρUs hρlam hfloor hLF hLFN hloN hC4 hκ
    hastar hκN hαcond hΛc hYc hgc hpt hGi hYinc hαd hY0 hg0
  obtain ⟨hlam, -⟩ := ac.nonnegB_spec hnn
  set lam : ℝ := (ac.lamtAbs : ℝ) with hlamdef
  set ρ : ℝ := (tl.rho : ℝ) with hρdef
  set LF : ℝ := (tl.LF : ℝ) with hLFdef
  set N : ℝ := (tl.N : ℝ) with hNdef
  set κ : ℝ := (tl.kappa : ℝ) with hκdef
  set hi : ℝ := (tl.hi : ℝ) with hhidef
  set Us : ℝ := (tl.Us : ℝ) with hUsdef
  clear_value lam ρ LF N κ hi Us
  have hN : 0 < N := lt_of_lt_of_le hLF hLFN
  -- barriers
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun t => N * Real.exp (-ρ * (t - τt)) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ → ℝ, ℓ = fun t => max LF (E t) := ⟨_, rfl⟩
  obtain ⟨Ab, hAb⟩ : ∃ Ab : ℝ → ℝ, Ab = fun t => κ * Real.sqrt (ℓ t) := ⟨_, rfl⟩
  have hE' : ∀ t, HasDerivAt E (-ρ * E t) t := by
    intro t
    have h1 : HasDerivAt (fun t => -ρ * (t - τt)) (-ρ) t := by
      simpa using ((hasDerivAt_id t).sub_const τt).const_mul (-ρ)
    have h2 := HasDerivAt.const_mul N (HasDerivAt.exp h1)
    subst hE
    exact h2.congr_deriv (by ring)
  have hEc : Continuous E := by subst hE; fun_prop
  have hℓc : Continuous ℓ := by subst hℓ; exact continuous_const.max hEc
  have hAbc : Continuous Ab := by subst hAb; exact continuous_const.mul hℓc.sqrt
  have hℓt : ∀ t, ℓ t = max LF (E t) := fun t => by rw [hℓ]
  have hAbt : ∀ t, Ab t = κ * Real.sqrt (ℓ t) := fun t => by rw [hAb]
  have hEt : ∀ t, E t = N * Real.exp (-ρ * (t - τt)) := fun t => by rw [hE]
  have hEanti : ∀ s t, s ≤ t → E t ≤ E s := by
    intro s t hst
    rw [hEt, hEt]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hN.le
  have hEN : ∀ t, τt ≤ t → E t ≤ N := by
    intro t ht
    have := hEanti τt t ht
    rwa [hEt τt, sub_self, mul_zero, Real.exp_zero, mul_one] at this
  have hEnn : ∀ t, 0 ≤ E t := fun t => by rw [hEt]; exact mul_nonneg hN.le (Real.exp_pos _).le
  have hℓLF : ∀ t, LF ≤ ℓ t := fun t => by rw [hℓt]; exact le_max_left _ _
  have hℓpos : ∀ t, 0 < ℓ t := fun t => lt_of_lt_of_le hLF (hℓLF t)
  have hℓN : ∀ t, τt ≤ t → ℓ t ≤ N := fun t ht => by rw [hℓt]; exact max_le hLFN (hEN t ht)
  have hEℓ : ∀ t, E t ≤ ℓ t := fun t => by rw [hℓt]; exact le_max_right _ _
  have hAbnn : ∀ t, 0 ≤ Ab t := fun t => by rw [hAbt]; exact mul_nonneg hκ.le (Real.sqrt_nonneg _)
  -- `ℓ(s) − ℓ(t) ≤ ρ ∫_s^t ℓ`
  have hℓdec : ∀ s t, s ≤ t → ℓ s - ℓ t ≤ ρ * ∫ u in s..t, ℓ u := by
    intro s t hst
    have hℓi : IntervalIntegrable ℓ volume s t := hℓc.intervalIntegrable _ _
    have hIℓ : 0 ≤ ∫ u in s..t, ℓ u := intervalIntegral.integral_nonneg hst fun u _ => (hℓpos u).le
    rcases le_or_gt (E s) LF with h | h
    · have h1 : ℓ s = LF := by rw [hℓt]; exact max_eq_left h
      have := hℓLF t
      have := mul_nonneg hρ.le hIℓ
      linarith
    · have h1 : ℓ s = E s := by rw [hℓt]; exact max_eq_right h.le
      have hFTC : E t - E s = ∫ u in s..t, -ρ * E u :=
        (integral_eq_sub_of_hasDerivAt (fun u _ => hE' u) ((continuous_const.mul hEc).intervalIntegrable _ _)).symm
      rw [intervalIntegral.integral_const_mul] at hFTC
      have hmono : (∫ u in s..t, E u) ≤ ∫ u in s..t, ℓ u :=
        intervalIntegral.integral_mono_on hst (hEc.intervalIntegrable _ _) hℓi fun u _ => hEℓ u
      have := hEℓ t
      have := mul_le_mul_of_nonneg_left hmono hρ.le
      linarith
  -- right derivative of `Ā`
  have hAb' : ∀ u, ∃ d, HasDerivWithinAt Ab d (Ici u) u ∧ -(ρ / 2) * Ab u ≤ d := by
    intro u
    rcases lt_or_ge LF (E u) with h | h
    · have hev : ℓ =ᶠ[𝓝 u] E := by
        filter_upwards [hEc.continuousAt.eventually (lt_mem_nhds h)] with t ht
        rw [hℓt]; exact max_eq_right ht.le
      have hℓd : HasDerivAt ℓ (-ρ * E u) u := (hE' u).congr_of_eventuallyEq hev
      have hsq := (hℓd.sqrt (hℓpos u).ne').const_mul κ
      refine ⟨κ * (-ρ * E u / (2 * Real.sqrt (ℓ u))), ?_, ?_⟩
      · rw [hAb]; exact hsq.hasDerivWithinAt
      · have hEu : E u = ℓ u := by rw [hℓt]; exact (max_eq_right h.le).symm
        rw [hAbt, hEu]
        have hs0 : 0 < Real.sqrt (ℓ u) := Real.sqrt_pos.2 (hℓpos u)
        have hss : ℓ u = Real.sqrt (ℓ u) * Real.sqrt (ℓ u) := (Real.mul_self_sqrt (hℓpos u).le).symm
        set s := Real.sqrt (ℓ u)
        clear_value s
        rw [hss]
        field_simp
        ring_nf
        rfl
    · refine ⟨0, ?_, by have := hAbnn u; nlinarith⟩
      have hcst : ∀ t ∈ Ici u, Ab t = κ * Real.sqrt LF := by
        intro t ht
        rw [hAbt, hℓt, max_eq_left ((hEanti u t ht).trans h)]
      exact (hasDerivWithinAt_const u (Ici u) (κ * Real.sqrt LF)).congr hcst (hcst u (Set.mem_Ici.2 le_rfl))
  -- the induction set
  obtain ⟨S, hSdef⟩ : ∃ S : Set ℝ, S = {t | Y t ≤ ℓ t ∧ g t ≤ Ab t} := ⟨_, rfl⟩
  have hK : IsClosed {q : ℝ × ℝ | q.1 ≤ 0 ∧ q.2 ≤ 0} :=
    (isClosed_le continuous_fst continuous_const).inter (isClosed_le continuous_snd continuous_const)
  have hSc : IsClosed (S ∩ Icc τt σ) := by
    have hcont : ContinuousOn (fun t => (Y t - ℓ t, g t - Ab t)) (Icc τt σ) :=
      (hYc.sub hℓc.continuousOn).prodMk (hgc.sub hAbc.continuousOn)
    have := hcont.preimage_isClosed_of_isClosed isClosed_Icc hK
    convert this using 1
    ext t
    simp only [hSdef, mem_inter_iff, mem_ofPred_eq, mem_preimage, sub_nonpos]
    tauto
  have hℓ0 : ℓ τt = N := by
    rw [hℓt, hEt, sub_self, mul_zero, Real.exp_zero, mul_one]; exact max_eq_right hLFN
  have hS0 : τt ∈ S := by
    rw [hSdef]
    refine ⟨by rw [hℓ0]; exact hY0, by rw [hAbt, hℓ0]; exact hg0⟩
  have hqc : ContinuousOn (fun u => Λ u * N / ℓ u) (Icc τt σ) :=
    (hΛc.mul continuousOn_const).div hℓc.continuousOn fun u _ => (hℓpos u).ne'
  have hβc : ContinuousOn (fun u => ac.beta (g u) (Λ u) - (lam - ρ / 2) * Ab u) (Icc τt σ) :=
    (ac.beta_continuous.comp_continuousOn (hgc.prodMk hΛc)).sub (continuousOn_const.mul hAbc.continuousOn)
  have hloc : ∀ y ∈ S ∩ Ico τt σ, S ∈ 𝓝[>] y := by
    rintro y ⟨hyS, hy⟩
    rw [hSdef] at hyS
    obtain ⟨hYy, hgy⟩ := hyS
    have hyI : y ∈ Icc τt σ := Ico_subset_Icc_self hy
    obtain ⟨hYΛ, hΛY, hlyap, hxnn, hg0y⟩ := hpt y hyI
    have hΛy0 : 0 ≤ Λ y := hlyap ▸ lyap_nonneg
    have hℓy := hℓpos y
    -- `ΛN/ℓ < hi` at `y`
    have hqy : Λ y * N / ℓ y < hi := by
      rw [div_lt_iff₀ hℓy]
      have h1 : Λ y * N ≤ (ℓ y + twoC) * N := mul_le_mul_of_nonneg_right (by linarith) hN.le
      have h2 : twoC * N * LF ≤ twoC * N * ℓ y := mul_le_mul_of_nonneg_left (hℓLF y) (by positivity)
      have h3 : N * (LF + twoC) * ℓ y < hi * LF * ℓ y := mul_lt_mul_of_pos_right hC4 hℓy
      have h4 : N * ℓ y * LF ≤ N * ℓ y * ℓ y := mul_le_mul_of_nonneg_left (hℓLF y) (by positivity)
      -- (ℓ + 2C')N LF ≤ N (LF + 2C') ℓ  <  hi LF ℓ
      have h5 : (ℓ y + twoC) * N * LF ≤ N * (LF + twoC) * ℓ y := by nlinarith
      have h6 : Λ y * N * LF < hi * ℓ y * LF := by nlinarith
      exact lt_of_mul_lt_mul_right h6 hLF.le
    -- the α-condition at `y`
    have hβy : ac.beta (g y) (Λ y) - (lam - ρ / 2) * Ab y < 0 := by
      have hl : ℓ y ∈ Icc LF N := ⟨hℓLF y, hℓN y hy.1⟩
      have h1 := hαcond (ℓ y) hl
      have h2 : ac.beta (g y) (Λ y) ≤ ac.beta (κ * Real.sqrt (ℓ y)) (ℓ y + twoC) :=
        ac.beta_mono hnn hg0y (by rw [← hAbt]; exact hgy) hΛy0 (by linarith)
      rw [hAbt]
      linarith
    have hev : ∀ᶠ u in 𝓝[Icc τt σ] y,
        (ac.beta (g u) (Λ u) - (lam - ρ / 2) * Ab u < 0) ∧ Λ u * N / ℓ u < hi :=
      ((hβc y hyI).eventually_lt continuousWithinAt_const hβy).and
        ((hqc y hyI).eventually_lt continuousWithinAt_const hqy)
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set ε : ℝ := min (δ / 2) (σ - y) with hεdef
    have hε : 0 < ε := lt_min (by linarith) (by linarith [hy.2])
    have hεb : y + ε ≤ σ := by have := min_le_right (δ / 2) (σ - y); linarith
    have hεδ : ε < δ := by have := min_le_left (δ / 2) (σ - y); linarith
    clear_value ε
    have hsub : Icc y (y + ε) ⊆ Icc τt σ := Icc_subset_Icc hy.1 hεb
    have hnear : ∀ u ∈ Icc y (y + ε),
        (ac.beta (g u) (Λ u) - (lam - ρ / 2) * Ab u < 0) ∧ Λ u * N / ℓ u < hi := by
      intro u hu
      refine hδs ⟨?_, hsub hu⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
      linarith [hu.2]
    -- (α)
    have hα : ∀ u ∈ Icc y (y + ε), g u ≤ Ab u := by
      have hh := nonpos_of_pos_deriv_neg (h := fun u => g u - Ab u) (a := y) (b := y + ε)
        ((hgc.mono hsub).sub hAbc.continuousOn) (by show g y - Ab y ≤ 0; linarith) (by
          intro u hu hpos
          change 0 < g u - Ab u at hpos
          have huI : u ∈ Ico τt σ := ⟨hy.1.trans hu.1, hu.2.trans_le hεb⟩
          have hgpos : 0 < g u := lt_of_le_of_lt (hAbnn u) (by linarith)
          obtain ⟨d, hd, hdle⟩ := hαd u huI hgpos
          obtain ⟨dA, hdA, hdAle⟩ := hAb' u
          refine ⟨d - dA, ?_, hd.sub hdA⟩
          have hβu := (hnear u (Ico_subset_Icc_self hu)).1
          have hprod : 0 < lam * (g u - Ab u) := mul_pos hlam hpos
          linarith)
      intro u hu; have := hh u hu; change g u - Ab u ≤ 0 at this; linarith
    -- (Y)
    have hY : ∀ u ∈ Icc y (y + ε), Y u ≤ ℓ u := by
      by_contra hneg
      push Not at hneg
      obtain ⟨u₀, hu₀, hu₀Y⟩ := hneg
      have hGc : ContinuousOn (fun u => Y u - ℓ u) (Icc y (y + ε)) := (hYc.mono hsub).sub hℓc.continuousOn
      set T : Set ℝ := Icc y u₀ ∩ (fun u => Y u - ℓ u) ⁻¹' Iic 0 with hT
      have hTc : IsClosed T := (hGc.mono (Icc_subset_Icc le_rfl hu₀.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
      have hTne : T.Nonempty := ⟨y, ⟨le_rfl, hu₀.1⟩, by simp only [mem_preimage, mem_Iic]; linarith⟩
      have hTb : BddAbove T := ⟨u₀, fun u hu => hu.1.2⟩
      set s' := sSup T with hs'def
      clear_value s'
      have hs'T : s' ∈ T := by rw [hs'def]; exact hTc.csSup_mem hTne hTb
      have hGs' : Y s' - ℓ s' ≤ 0 := hs'T.2
      have hs'u : s' < u₀ := lt_of_le_of_ne hs'T.1.2 (fun he => by rw [he] at hGs'; linarith)
      have hs'I : s' ∈ Icc y (y + ε) := ⟨hs'T.1.1, hs'T.1.2.trans hu₀.2⟩
      have hgt : ∀ u ∈ Ioo s' u₀, 0 < Y u - ℓ u := by
        intro u hu
        by_contra hle; push Not at hle
        have : u ≤ s' := by rw [hs'def]; exact le_csSup hTb ⟨⟨hs'T.1.1.trans hu.1.le, hu.2.le⟩, hle⟩
        linarith [hu.1]
      have hpw : ∀ u ∈ Ioo s' u₀, 2 * (totS (g u) (x u) + F0) + ρ * ℓ u ≤ 0 := by
        intro u hu
        have huI : u ∈ Icc y (y + ε) := ⟨hs'I.1.trans hu.1.le, hu.2.le.trans hu₀.2⟩
        have huIb := hsub huI
        obtain ⟨hYΛu, hΛYu, hlyapu, hxnnu, hg0u⟩ := hpt u huIb
        have hGu := hgt u hu
        have hℓu := hℓpos u
        have hΛ0 : 0 ≤ Λ u := hlyapu ▸ lyap_nonneg
        have hlo' : (tl.lo : ℝ) ≤ Λ u * N / ℓ u := by
          rw [le_div_iff₀ hℓu]
          have : ℓ u * N ≤ Λ u * N := mul_le_mul_of_nonneg_right (by linarith) hN.le
          have : (tl.lo : ℝ) * ℓ u ≤ N * ℓ u := mul_le_mul_of_nonneg_right hloN hℓu.le
          linarith
        have hcert := scaled_anchor hanc hJ hN hℓu (hℓN u huIb.1) hastar hκN hg0u
          (by rw [← hAbt]; exact hα u huI) hxnnu hlyapu hlo' (by rw [← hhidef]; exact (hnear u huI).2.le)
        rw [← hUsdef] at hcert
        have h1 : Us * Λ u ≤ -ρ * Λ u := mul_le_mul_of_nonneg_right (by linarith) hΛ0
        have h2 : ρ * Y u ≤ ρ * Λ u := mul_le_mul_of_nonneg_left hYΛu hρ.le
        have h3 : ρ * LF ≤ ρ * ℓ u := mul_le_mul_of_nonneg_left (hℓLF u) hρ.le
        have h4 : 0 < ρ * (Y u - ℓ u) := mul_pos hρ hGu
        linarith
      have hs'b : τt ≤ s' := hy.1.trans hs'I.1
      have hub : u₀ ≤ σ := hu₀.2.trans hεb
      have hYi := hYinc s' u₀ hs'b hs'u.le hub
      have hGi' : IntervalIntegrable (fun u => totS (g u) (x u)) volume s' u₀ :=
        ii_mono hGi ⟨hs'b, hs'u.le.trans hub⟩ ⟨hs'b.trans hs'u.le, hub⟩
      have hℓi : IntervalIntegrable ℓ volume s' u₀ := hℓc.intervalIntegrable _ _
      have hdec := hℓdec s' u₀ hs'u.le
      have hsum : (∫ u in s'..u₀, (2 * (totS (g u) (x u) + F0) + ρ * ℓ u))
          = 2 * (∫ u in s'..u₀, (totS (g u) (x u) + F0)) + ρ * ∫ u in s'..u₀, ℓ u := by
        rw [intervalIntegral.integral_add ((hGi'.add intervalIntegrable_const).const_mul 2) (hℓi.const_mul ρ),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hmono : (∫ u in s'..u₀, (2 * (totS (g u) (x u) + F0) + ρ * ℓ u)) ≤ ∫ u in s'..u₀, (0 : ℝ) :=
        integral_mono_on_of_le_Ioo hs'u.le (((hGi'.add intervalIntegrable_const).const_mul 2).add
          (hℓi.const_mul ρ)) intervalIntegrable_const hpw
      rw [intervalIntegral.integral_zero, hsum] at hmono
      linarith
    have hsubS : Ioo y (y + ε) ⊆ S := fun u hu => by
      rw [hSdef]; exact ⟨hY u (Ioo_subset_Icc_self hu), hα u (Ioo_subset_Icc_self hu)⟩
    exact mem_of_superset (Ioo_mem_nhdsGT (by linarith)) hsubS
  have hall := hSc.Icc_subset_of_forall_mem_nhdsWithin hS0 hloc
  intro t ht
  have := hall ht
  rw [hSdef] at this
  obtain ⟨h1, h2⟩ := this
  have hell : ellTail LF N ρ τt t = ℓ t := by simp only [ellTail]; rw [hℓt, hEt]
  rw [hell]
  rw [hAbt] at h2
  exact ⟨h1, h2⟩

/-- info: 'CWFlow.Hairclip.Cells.tail_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms tail_lemma

end CWFlow.Hairclip.Cells
