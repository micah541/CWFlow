import CWFlow.Hairclip.U1P.ModB

/-!
# WP-19: **Proposition (P2′)(c) proved** (`modulation_c_statement`): no breakdown before `T_max`

`v44/U1_regularity_v44.tex:147`, proof (c) (U1:157). Records `writeup/lean_wp/WP19/`.

If a solution on `[τ₁, τ_m)`, `τ_m < ∞`, stays in a set `𝔅` with the properties `ContSet` and cannot be continued,
then `T_end < ∞` and `t(τ) → T_end`. Proof as in the text: on `𝔅`, `|a|, |b|, |β| ≤ c̄` and `|α| ≤ α_max`, so
`log λ` is Lipschitz (`λ ∈ [ℓ₀, ℓ₁]`, `ℓ₀ > 0`) and `P` is Lipschitz on `[τ₁, τ_m)`; hence `P(τ) → P*`
(`cauchy_map_iff_exists_tendsto`). `t` is increasing with limit `t*`. If `t* < T_end`, `P*` lies in the closed set
`𝔅 ∩ {t(τ₁) ≤ t ≤ t*, λ ≥ ℓ₀} ⊆ 𝒪` (`ContSet.closed`), the one-sided derivative at `τ_m` exists
(`hasDerivWithinAt_Iic_of_tendsto_deriv`), and WP-15b's `ode_extend` continues the solution past `τ_m`: contradiction.
So `t* = T_end`.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp

theorem modField_fst (S : Shrinker) (D : Step3.SlowData) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (P : P4) :
    (modField S D γ θtip P).1 = P.2.1 ^ 4 := rfl

theorem modField_lam (S : Shrinker) (D : Step3.SlowData) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (P : P4) :
    (modField S D γ θtip P).2.1 = -(1 / 4 - AMod S D γ θtip P 0) * P.2.1 := rfl

/-- **Proposition (P2′)(c)** (WP-19-S `modulation_c_statement`, unchanged). -/
theorem modulation_c_holds : modulation_c_statement := by
  intro S D t₀ Tend γ θtip hγ hsym htip hf3 𝔅 cbar αmax hC τ₁ τm P hlt hsol hB hno
  set I : Set ℝ := {t : ℝ | t₀ < t ∧ (t : EReal) < Tend} with hI
  set 𝒪 := OMod S D I γ θtip with h𝒪def
  have h𝒪 : IsOpen 𝒪 := OMod_open S D hγ hsym htip hf3
  have hv := modField_smooth S D hγ hsym htip hf3
  have hPO : ∀ τ ∈ Ico τ₁ τm, P τ ∈ 𝒪 := fun τ hτ => (hsol τ hτ).1
  have hPd : ∀ τ ∈ Ico τ₁ τm, HasDerivWithinAt P (modField S D γ θtip (P τ)) (Ici τ₁) τ := fun τ hτ =>
    (hsol τ hτ).2
  have hτ₁ : τ₁ ∈ Ico τ₁ τm := ⟨le_rfl, hlt⟩
  -- the frame point is in `𝒪_GS`: `t ∈ I`, `λ > 0`
  have hOGS : ∀ τ ∈ Ico τ₁ τm, (P τ).1 ∈ I ∧ 0 < (P τ).2.1 := fun τ hτ => ⟨(hPO τ hτ).1.1, (hPO τ hτ).1.2.1⟩
  have hcbar : 0 ≤ cbar := (abs_nonneg _).trans (hC.modBound _ (hB τ₁ hτ₁) 0)
  -- components
  have ht : ∀ τ ∈ Ico τ₁ τm, HasDerivWithinAt (fun σ => (P σ).1) ((P τ).2.1 ^ 4) (Ici τ₁) τ := fun τ hτ =>
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ (hPd τ hτ)
  have hl : ∀ τ ∈ Ico τ₁ τm, HasDerivWithinAt (fun σ => (P σ).2.1)
      (-(1 / 4 - AMod S D γ θtip (P τ) 0) * (P τ).2.1) (Ici τ₁) τ := fun τ hτ =>
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt
      τ (hPd τ hτ)
  have hPc : ∀ {a b : ℝ}, τ₁ ≤ a → b < τm → ContinuousOn P (Icc a b) := fun ha hb σ hσ =>
    ((hPd σ ⟨ha.trans hσ.1, lt_of_le_of_lt hσ.2 hb⟩).continuousWithinAt).mono fun x hx =>
      (show τ₁ ≤ x from ha.trans hx.1)
  -- `log λ` is Lipschitz
  set K0 := (1 / 4 + cbar) * (τm - τ₁) with hK0
  have hlog : ∀ τ ∈ Ico τ₁ τm, |Real.log (P τ).2.1 - Real.log (P τ₁).2.1| ≤ K0 := by
    intro τ hτ
    have hcont : ContinuousOn (fun σ => Real.log (P σ).2.1) (Icc τ₁ τ) := fun σ hσ =>
      ((((hl σ ⟨hσ.1, lt_of_le_of_lt hσ.2 hτ.2⟩).continuousWithinAt).log
        (hOGS σ ⟨hσ.1, lt_of_le_of_lt hσ.2 hτ.2⟩).2.ne').mono fun x hx => hx.1)
    have hd : ∀ x ∈ Ico τ₁ τ, HasDerivWithinAt (fun σ => Real.log (P σ).2.1)
        (-(1 / 4 - AMod S D γ θtip (P x) 0)) (Ici x) x := by
      intro x hx
      have hxI : x ∈ Ico τ₁ τm := ⟨hx.1, lt_trans hx.2 hτ.2⟩
      have h := ((hl x hxI).log (hOGS x hxI).2.ne').mono fun z hz => (show τ₁ ≤ z from hx.1.trans hz)
      refine h.congr_deriv ?_
      field_simp [(hOGS x hxI).2.ne']
    have hb : ∀ x ∈ Ico τ₁ τ, ‖-(1 / 4 - AMod S D γ θtip (P x) 0)‖ ≤ 1 / 4 + cbar := by
      intro x hx
      have ha := hC.modBound _ (hB x ⟨hx.1, lt_trans hx.2 hτ.2⟩) 0
      rw [Real.norm_eq_abs, abs_neg]
      calc |1 / 4 - AMod S D γ θtip (P x) 0| ≤ |1 / 4| + |AMod S D γ θtip (P x) 0| := abs_sub _ _
        _ ≤ 1 / 4 + cbar := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
    have h := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hd hb τ ⟨hτ.1, le_rfl⟩
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith [hτ.2]) (by positivity)
  set ℓ0 := (P τ₁).2.1 * Real.exp (-K0) with hℓ0
  set ℓ1 := (P τ₁).2.1 * Real.exp K0 with hℓ1
  have hl1 : 0 < (P τ₁).2.1 := (hOGS τ₁ hτ₁).2
  have hℓ0p : 0 < ℓ0 := mul_pos hl1 (Real.exp_pos _)
  have hlam : ∀ τ ∈ Ico τ₁ τm, ℓ0 ≤ (P τ).2.1 ∧ (P τ).2.1 ≤ ℓ1 := by
    intro τ hτ
    have h := abs_le.1 (hlog τ hτ)
    have hp := (hOGS τ hτ).2
    have e : (P τ).2.1 = (P τ₁).2.1 * Real.exp (Real.log (P τ).2.1 - Real.log (P τ₁).2.1) := by
      rw [Real.exp_sub, Real.exp_log hp, Real.exp_log hl1]; field_simp
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h.1) hl1.le,
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h.2) hl1.le⟩
  have hℓ1p : 0 ≤ ℓ1 := (mul_pos hl1 (Real.exp_pos _)).le
  -- `P` is Lipschitz
  set M := max (max (ℓ1 ^ 4) ((1 / 4 + cbar) * ℓ1)) (max (ℓ1 * cbar) (|D.lamt| * αmax + cbar)) with hM
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ ℓ1 ^ 4).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hbound : ∀ τ ∈ Ico τ₁ τm, ‖modField S D γ θtip (P τ)‖ ≤ M := by
    intro τ hτ
    obtain ⟨hl0, hl1'⟩ := hlam τ hτ
    have hlp := (hOGS τ hτ).2
    have ha := hC.modBound _ (hB τ hτ) 0
    have hb := hC.modBound _ (hB τ hτ) 1
    have hβ := hC.modBound _ (hB τ hτ) 2
    have hα := hC.alphaBound _ (hB τ hτ)
    simp only [modField, Lift.frameField, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg (by positivity)]
      exact (pow_le_pow_left₀ hlp.le hl1' 4).trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [abs_mul, abs_neg, abs_of_pos hlp]
      have : |1 / 4 - AMod S D γ θtip (P τ) 0| ≤ 1 / 4 + cbar :=
        (abs_sub _ _).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith)
      exact (mul_le_mul this hl1' hlp.le (by linarith)).trans ((le_max_right _ _).trans (le_max_left _ _))
    · rw [abs_neg, abs_mul, abs_of_pos hlp]
      exact (mul_le_mul hl1' hb (abs_nonneg _) hℓ1p).trans ((le_max_left _ _).trans (le_max_right _ _))
    · calc |D.lamt * (P τ).2.2.2 + AMod S D γ θtip (P τ) 2|
          ≤ |D.lamt| * |(P τ).2.2.2| + |AMod S D γ θtip (P τ) 2| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ |D.lamt| * αmax + cbar := by gcongr
        _ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hlip : ∀ σ τ, τ₁ ≤ σ → σ ≤ τ → τ < τm → ‖P τ - P σ‖ ≤ M * (τ - σ) := by
    intro σ τ hσ hστ hτ
    exact norm_image_sub_le_of_norm_deriv_right_le_segment (hPc hσ hτ)
      (fun x hx => (hPd x ⟨hσ.trans hx.1, lt_trans hx.2 hτ⟩).mono
        fun z hz => (show τ₁ ≤ z from (hσ.trans hx.1).trans hz))
      (fun x hx => hbound x ⟨hσ.trans hx.1, lt_trans hx.2 hτ⟩) τ ⟨hστ, le_rfl⟩
  -- the limit `P*`
  have hcau : Cauchy (map P (𝓝[<] τm)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    set δ := ε / (M + 1) with hδ
    have hδ0 : 0 < δ := div_pos hε (by linarith)
    set a := max τ₁ (τm - δ) with ha
    have haτ : a < τm := max_lt hlt (by linarith)
    refine ⟨P '' Ioo a τm, mem_map.2 (mem_of_superset (Ioo_mem_nhdsLT haτ) fun x hx => ⟨x, hx, rfl⟩), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hx1 : τ₁ ≤ x := (le_max_left _ _).trans hx.1.le
    have hy1 : τ₁ ≤ y := (le_max_left _ _).trans hy.1.le
    have hxa : τm - δ < x := lt_of_le_of_lt (le_max_right _ _) hx.1
    have hya : τm - δ < y := lt_of_le_of_lt (le_max_right _ _) hy.1
    have hMδ : M * δ < ε := by
      rw [hδ, mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    rw [dist_eq_norm]
    rcases le_total x y with hxy | hxy
    · have := hlip x y hx1 hxy hy.2
      rw [norm_sub_rev]
      calc ‖P y - P x‖ ≤ M * (y - x) := this
        _ ≤ M * δ := mul_le_mul_of_nonneg_left (by linarith [hy.2]) hM0
        _ < ε := hMδ
    · have := hlip y x hy1 hxy hx.2
      calc ‖P x - P y‖ ≤ M * (x - y) := this
        _ ≤ M * δ := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hM0
        _ < ε := hMδ
  obtain ⟨Ps, hPs⟩ := cauchy_map_iff_exists_tendsto.1 hcau
  -- `t` is increasing
  have hmono : MonotoneOn (fun σ => (P σ).1) (Ico τ₁ τm) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico τ₁ τm) (f' := fun σ => (P σ).2.1 ^ 4)
      (fun σ hσ => (((ht σ hσ).continuousWithinAt).mono fun x hx => hx.1)) (fun x hx => ?_) (fun x _ => by positivity)
    rw [interior_Ico] at hx ⊢
    exact (ht x (Ioo_subset_Ico_self hx)).mono fun z hz => (show τ₁ ≤ z from hz.1.le)
  have hev : ∀ᶠ σ in 𝓝[<] τm, σ ∈ Ioo τ₁ τm := Ioo_mem_nhdsLT hlt
  have htlim : Tendsto (fun σ => (P σ).1) (𝓝[<] τm) (𝓝 Ps.1) := (continuous_fst.tendsto Ps).comp hPs
  have htle : ∀ τ ∈ Ico τ₁ τm, (P τ).1 ≤ Ps.1 := by
    intro τ hτ
    refine ge_of_tendsto htlim ?_
    filter_upwards [Ioo_mem_nhdsLT (show max τ τ₁ < τm from max_lt hτ.2 hlt)] with σ hσ
    exact hmono hτ ⟨(le_max_right _ _).trans hσ.1.le, hσ.2⟩ ((le_max_left _ _).trans hσ.1.le)
  -- `t* ≤ T_end`
  have hEle : ((Ps.1 : ℝ) : EReal) ≤ Tend := by
    have hlimE : Tendsto (fun σ => ((P σ).1 : EReal)) (𝓝[<] τm) (𝓝 (Ps.1 : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp htlim
    refine le_of_tendsto hlimE ?_
    filter_upwards [hev] with σ hσ
    exact (hOGS σ (Ioo_subset_Ico_self hσ)).1.2.le
  -- `t* = T_end`, by contradiction with maximality
  have hEq : ((Ps.1 : ℝ) : EReal) = Tend := by
    refine le_antisymm hEle (not_lt.1 fun hlt' => hno ?_)
    -- `P*` is in `𝒪`
    have hK := hC.closed (P τ₁).1 Ps.1 ℓ0 (hOGS τ₁ hτ₁).1.1 hlt' hℓ0p
    have hPsK : Ps ∈ 𝔅 ∩ {Q : P4 | (P τ₁).1 ≤ Q.1 ∧ Q.1 ≤ Ps.1 ∧ ℓ0 ≤ Q.2.1} := by
      refine hK.mem_of_tendsto hPs ?_
      filter_upwards [hev] with σ hσ
      have hσ' := Ioo_subset_Ico_self hσ
      exact ⟨hB σ hσ', hmono hτ₁ hσ' hσ'.1, htle σ hσ', (hlam σ hσ').1⟩
    have hPsO : Ps ∈ 𝒪 := hC.sub hPsK.1
    -- the closed-interval solution
    classical
    set Q : ℝ → P4 := fun σ => if σ < τm then P σ else Ps with hQ
    have hQP : ∀ σ < τm, Q σ = P σ := fun σ hσ => by simp only [hQ, if_pos hσ]
    have hQm : Q τm = Ps := by simp only [hQ, lt_irrefl, if_false]
    have hderiv : ∀ σ ∈ Ioo τ₁ τm, HasDerivAt P (modField S D γ θtip (P σ)) σ := fun σ hσ =>
      (hPd σ (Ioo_subset_Ico_self hσ)).hasDerivAt (Ici_mem_nhds hσ.1)
    have hQend : HasDerivWithinAt Q (modField S D γ θtip Ps) (Iic τm) τm := by
      have hQe : ∀ σ ∈ Ioo τ₁ τm, Q σ = P σ := fun σ hσ => hQP σ hσ.2
      refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo τ₁ τm) ?_ ?_ (Ioo_mem_nhdsLT hlt) ?_
      · intro σ hσ
        exact ((hderiv σ hσ).differentiableAt.congr_of_eventuallyEq
          (eventually_of_mem (Iio_mem_nhds hσ.2) fun z hz => hQP z hz)).differentiableWithinAt
      · rw [ContinuousWithinAt, hQm]
        exact (hPs.mono_left (nhdsWithin_mono _ fun z hz => hz.2)).congr' (eventually_nhdsWithin_of_forall
          fun z hz => (hQe z hz).symm)
      · have hc : Tendsto (modField S D γ θtip) (𝓝 Ps) (𝓝 (modField S D γ θtip Ps)) :=
          (hv.continuousOn.continuousAt (h𝒪.mem_nhds hPsO)).tendsto
        refine (hc.comp hPs).congr' ?_
        filter_upwards [hev] with σ hσ
        have hd := (hderiv σ hσ).congr_of_eventuallyEq
          (eventually_of_mem (Iio_mem_nhds hσ.2) fun z hz => hQP z hz)
        rw [Function.comp_apply, hd.deriv]
    have hQd : ∀ σ ∈ Icc τ₁ τm, HasDerivWithinAt Q (modField S D γ θtip (Q σ)) (Icc τ₁ τm) σ := by
      intro σ hσ
      rcases lt_or_eq_of_le hσ.2 with h | h
      · rw [hQP σ h]
        refine ((hPd σ ⟨hσ.1, h⟩).mono fun z hz => hz.1).congr_of_eventuallyEq ?_ (hQP σ h)
        exact eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem (Iio_mem_nhds h) fun z hz => hQP z hz)
      · subst h
        rw [hQm]
        exact hQend.mono fun z hz => hz.2
    have hQO : ∀ σ ∈ Icc τ₁ τm, Q σ ∈ 𝒪 := by
      intro σ hσ
      rcases lt_or_eq_of_le hσ.2 with h | h
      · rw [hQP σ h]; exact hPO σ ⟨hσ.1, h⟩
      · rw [h, hQm]; exact hPsO
    obtain ⟨Q', ε, hε, hQ'Q, hQ'⟩ := Lift.ode_extend h𝒪 hv hlt hQd hQO
    refine ⟨τm + ε / 2, Q', by linarith, fun σ hσ => ?_, fun σ hσ => ?_⟩
    · have hσJ : σ ∈ Ioo (τ₁ - ε) (τm + ε) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      exact ⟨(hQ' σ hσJ).1, (hQ' σ hσJ).2.hasDerivWithinAt⟩
    · rw [hQ'Q σ (Ico_subset_Icc_self hσ), hQP σ hσ.2]
  refine ⟨?_, ?_⟩
  · rw [← hEq]; exact EReal.coe_ne_top _
  · rw [← hEq]; exact (continuous_coe_real_ereal.tendsto _).comp htlim

/-- info: 'CWFlow.Hairclip.U1P.modulation_c_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modulation_c_holds

end CWFlow.Hairclip.U1P
