import CWFlow.Hairclip.H6.Defs
import CWFlow.Hairclip.Gauge.All
import CWFlow.Hairclip.LemmaO.OCoreHolds

/-!
# WP-7: Lemma O arc by arc (`AI` Proposition O3) and Lemma O in every member (step 1 of the H6 proof)

* `pos_union`, `ends_eq`: two monotone arcs of the same coordinate that meet have the same end points.
* `arcAt_unique`: the graph arc through the centre of a member at one time is unique; so the arc of (H5) at `t₁` is
  the time-`t₁` interval of the arc of B4 (the two definitions of `Defs2Families` agree).
* `lemmaOArc : lemmaOArc_statement` (`AI` Proposition O3: Lemma O for an arc of an immersed, non-embedded flow).
* `memberDev_cone`, `memberDev_far`: B4 + (H5) + horizon ⇒ `MemberDev` with the certified deviations
  `devC = (0.007481, 0.03956, 0.023915)`, `devF = (0.0043727, 0.038095, 0.028771)` (`lemmaO_v32_consts.json`
  `deviation_upper_at_needed_time`: `(0.00747719, 0.0395462, 0.0239123)`, `(0.00437207, 0.0380937, 0.0287707)`).
-/

open Set Real MeasureTheory CWFlow.Curve CWFlow.Hairclip.Chart

noncomputable section

namespace CWFlow.Hairclip.H6

open Gauge (Cyl GraphArc graphFn)
open LemmaO (dx HypA HypI Params)
open Step3

/-! ### Two monotone arcs of one coordinate -/

/-- Positivity of `∂_u F` on two overlapping intervals gives positivity on their union. -/
theorem pos_union {G : ℝ → ℝ} {a b a' b' : ℝ} (h : ∀ u ∈ Icc a b, 0 < G u) (h' : ∀ u ∈ Icc a' b', 0 < G u)
    (hmeet : max a a' ≤ min b b') : ∀ u ∈ Icc (min a a') (max b b'), 0 < G u := by
  intro u hu
  have ha := le_max_left a a'; have ha' := le_max_right a a'
  have hb := min_le_left b b'; have hb' := min_le_right b b'
  by_cases hub : u ≤ b
  · by_cases hau : a ≤ u
    · exact h u ⟨hau, hub⟩
    · push Not at hau
      refine h' u ⟨?_, by linarith⟩
      rcases min_le_iff.1 hu.1 with h1 | h1 <;> linarith
  · push Not at hub
    refine h' u ⟨by linarith, ?_⟩
    rcases le_max_iff.1 hu.2 with h1 | h1
    · linarith
    · exact h1

/-- **Two monotone arcs of one coordinate that meet coincide** (the argument of `AI` Lemma O4 for one cylinder):
if `∂_u F(t, ·) > 0` on `[a, b]` and on `[a', b']`, the two intervals meet, `F(t, a) = F(t, a')` and
`F(t, b) = F(t, b')`, then `a = a'` and `b = b'`. -/
theorem ends_eq {F : ℝ × ℝ → ℝ} {t a b a' b' : ℝ} (hpos : ∀ u ∈ Icc a b, 0 < pθ F (t, u))
    (hpos' : ∀ u ∈ Icc a' b', 0 < pθ F (t, u)) (hab : a ≤ b) (hab' : a' ≤ b') (hmeet : max a a' ≤ min b b')
    (ha : F (t, a) = F (t, a')) (hb : F (t, b) = F (t, b')) : a = a' ∧ b = b' := by
  have hU := pos_union (G := fun u => pθ F (t, u)) hpos hpos' hmeet
  have hmono := strictMonoOn_slice (F := F) (t := t) hU
  have hlo : min a a' ≤ max b b' := (min_le_left _ _).trans (hab.trans (le_max_left _ _))
  have mem : ∀ v, min a a' ≤ v → v ≤ max b b' → v ∈ Icc (min a a') (max b b') := fun v h1 h2 => ⟨h1, h2⟩
  have hla : a ∈ Icc (min a a') (max b b') := mem a (min_le_left _ _) (hab.trans (le_max_left _ _))
  have hla' : a' ∈ Icc (min a a') (max b b') := mem a' (min_le_right _ _) (hab'.trans (le_max_right _ _))
  have hlb : b ∈ Icc (min a a') (max b b') := mem b ((min_le_left _ _).trans hab) (le_max_left _ _)
  have hlb' : b' ∈ Icc (min a a') (max b b') := mem b' ((min_le_right _ _).trans hab') (le_max_right _ _)
  exact ⟨hmono.injOn hla hla' ha, hmono.injOn hlb hlb' hb⟩

/-- The single-time restriction of a graph arc: `J(s)` is a graph arc at the time `s`. -/
theorem graphArc_slice {γ : ℝ × ℝ → ℂ} {C : Cyl} {ta tb : ℝ} {um up : ℝ → ℝ} (hJ : GraphArc γ C ta tb um up)
    {s : ℝ} (hs : s ∈ Icc ta tb) : GraphArc γ C s s (fun _ => um s) (fun _ => up s) := by
  have e : ∀ r ∈ Icc s s, r = s := fun r hr => le_antisymm hr.2 hr.1
  refine ⟨continuousOn_const, continuousOn_const, fun r _ => hJ.le s hs, fun r hr u hu => ?_,
    fun r hr => ?_, fun r hr => ?_⟩
  · rw [e r hr]; exact hJ.pos s hs u hu
  · rw [e r hr]; exact hJ.left s hs
  · rw [e r hr]; exact hJ.right s hs

/-- **Uniqueness of the arc through the centre at one time**: two graph arcs over `C` at the time `t`, both
containing `θc`, are equal. -/
theorem arcAt_unique {γ : ℝ × ℝ → ℂ} {C : Cyl} {t a b a' b' θc : ℝ}
    (h1 : GraphArc γ C t t (fun _ => a) (fun _ => b)) (h2 : GraphArc γ C t t (fun _ => a') (fun _ => b'))
    (hθ1 : θc ∈ Icc a b) (hθ2 : θc ∈ Icc a' b') : a = a' ∧ b = b' := by
  have ht : t ∈ Icc t t := ⟨le_rfl, le_rfl⟩
  refine ends_eq (F := Gauge.xiOf C γ) (t := t) (h1.pos t ht) (h2.pos t ht) (h1.le t ht) (h2.le t ht)
    (max_le (le_min (hθ1.1.trans hθ1.2) (hθ1.1.trans hθ2.2)) (le_min (hθ2.1.trans hθ1.2) (hθ2.1.trans hθ2.2)))
    ?_ ?_
  · exact (h1.left t ht).trans (h2.left t ht).symm
  · exact (h1.right t ht).trans (h2.right t ht).symm

/-- `invCoord F um up t y` depends only on `um t`, `up t`. -/
theorem invCoord_congr {F : ℝ × ℝ → ℝ} {um up um' up' : ℝ → ℝ} {t y : ℝ} (h1 : um t = um' t)
    (h2 : up t = up' t) : invCoord F um up t y = invCoord F um' up' t y := by
  unfold invCoord
  rw [h1, h2]

/-- The graph function at cylinder time `0` depends only on `J(ta)`. -/
theorem graphFn_zero {γ : ℝ × ℝ → ℂ} {C : Cyl} {ta a b : ℝ} {um up : ℝ → ℝ} (hm : um ta = a) (hp : up ta = b)
    (y : ℝ) : graphFn γ C ta um up (0, y) = graphFn γ C ta (fun _ => a) (fun _ => b) (0, y) := by
  simp only [graphFn, Gauge.stdParam]
  rw [invCoord_congr (F := Gauge.stdXi γ C ta) (t := 0) (y := y) (um' := Gauge.stdEnd C ta fun _ => a)
    (up' := Gauge.stdEnd C ta fun _ => b) (by simp [Gauge.stdEnd, hm]) (by simp [Gauge.stdEnd, hp])]

/-- The derivatives at cylinder time `0` depend only on `J(ta)`. -/
theorem dx_zero {γ : ℝ × ℝ → ℂ} {C : Cyl} {ta a b X : ℝ} {um up : ℝ → ℝ} (hm : um ta = a) (hp : up ta = b)
    (k : ℕ) (x : ℝ) :
    dx X (graphFn γ C ta um up) k 0 x = dx X (graphFn γ C ta (fun _ => a) (fun _ => b)) k 0 x := by
  unfold dx
  congr 1
  funext y
  exact graphFn_zero hm hp y

/-! ### `AI` Proposition O3 -/

/-- **`AI` Proposition O3**: Lemma O for a graph arc, with the same constants. The graph equation is Lemma O1
(`Gauge.graphGauge`); the rest is `LemmaO.lemmaO_core_holds`. -/
theorem lemmaOArc : lemmaOArc_statement := by
  intro P Cs I γ C ta tb um up hCs hadm hX hγ hsub hab hJ hA hI τ hτ
  have hcdf := Gauge.graphGauge I γ C ta tb um up hγ hsub hab hJ
  rw [hX] at hcdf
  exact LemmaO.lemmaO_core_holds P _ Cs _ ⟨hadm, hcdf, hA, hI⟩ hCs τ hτ

/-! ### Lemma O in every member -/

theorem hypA_cast {X X' t K K' : ℝ} {h : ℝ × ℝ → ℝ} (hA : HypA X t K K h) (hX : X = X') (hK : K = K') :
    HypA X' t K' K' h := by subst hX hK; exact hA

theorem hypI_cast {X X' M M' : ℝ} {h : ℝ × ℝ → ℝ} (hI : HypI X M h) (hX : X = X') (hM : M = M') :
    HypI X' M' h := by subst hX hM; exact hI

/-- The cylinder time of the horizon is at most the time ratio of the family. -/
theorem tau_le_ratio {F : OFamily} {lam1 abar t₁ t L : ℝ} (hF : 0 < F.Lrel) (hH : Horizon lam1 abar t₁ t)
    (hL : L = F.Lrel * lam1) : (t - t₁) / L ^ 4 ≤ timeRatio F abar := by
  obtain ⟨hl, ha0, ha1, ht⟩ := hH
  have h4 : 0 < 1 - 4 * abar := by linarith
  have hLp : 0 < L := hL ▸ mul_pos hF hl
  calc (t - t₁) / L ^ 4 ≤ (lam1 ^ 4 / (1 - 4 * abar)) / L ^ 4 :=
        div_le_div_of_nonneg_right ht (pow_pos hLp 4).le
    _ = timeRatio F abar := by
        unfold timeRatio; rw [hL]; field_simp

/-- **Lemma O in every member, generic form.** Under (H5), B4 and the horizon, with Lemma O data `P` matching the
family (`X`, `M`, `K₂ = K₃ = K`) and `C₁, C₂ ≤ c₁, c₂`, `C₃ ≤ c₃`, `√(ratio) ≤ q`, every member satisfies the
deviation bounds `(c₁q, c₂q, d₃)` with `c₃ · ratio ≤ d₃²`. -/
theorem memberDev_of {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ lam1 abar t : ℝ} {Θ : Set ℝ} {F : OFamily} (P : Params)
    {Cs c1 c2 c3 ρ q d3 : ℝ} (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t)
    (hH : Horizon lam1 abar t₁ t) (h5 : OHandOff F γ t₁ lam1 Θ) (hB : OApriori F γ t₁ lam1 Θ t)
    (hF : 0 < F.Lrel) (hCs : P.CsBound Cs) (hadm : P.Admissible) (hFX : F.X = P.X) (hFK : F.K = P.K2)
    (hK3 : P.K3 = P.K2) (hFM : F.M = P.M) (h1 : P.C1 Cs ≤ c1) (h2 : P.C2 Cs ≤ c2) (h3 : P.C3 Cs ≤ c3)
    (hc3 : 0 ≤ c3) (hρ : timeRatio F abar ≤ ρ) (hq : ρ ≤ q ^ 2) (hq0 : 0 ≤ q) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hd3 : c3 * ρ ≤ d3 ^ 2) :
    MemberDev F γ t₁ lam1 Θ t ⟨c1 * q, c2 * q, d3⟩ := by
  intro θc hθ C hC
  obtain ⟨a, b, ⟨hArc, hθab⟩, hD⟩ := h5 θc hθ C hC
  obtain ⟨um, up, hJ, hθJ, hA⟩ := hB θc hθ C hC
  refine ⟨um, up, hJ, hθJ, hA, ?_⟩
  have ht₁ : t₁ ∈ Icc t₁ t := ⟨le_rfl, htt⟩
  obtain ⟨hma, hpb⟩ := arcAt_unique (graphArc_slice hJ ht₁) hArc hθJ hθab
  have hX : C.X = P.X := hC.2.2.2.trans hFX
  have hL : C.L = F.Lrel * lam1 := hC.2.2.1
  have hτb : (t - t₁) / C.L ^ 4 ≤ ρ := (tau_le_ratio hF hH hL).trans hρ
  -- (I) for the graph function of the B4 arc
  have hI : HypI P.X P.M (graphFn γ C t₁ um up) := by
    have hI0 := hypI_cast hD.hI hX hFM
    exact ⟨fun j h1j hj4 x hx => (dx_zero hma hpb j x).symm ▸ hI0.jets j h1j hj4 x hx,
      by simp only [dx_zero hma hpb]; exact hI0.fifth⟩
  have hA' : HypA P.X ((t - t₁) / C.L ^ 4) P.K2 P.K3 (graphFn γ C t₁ um up) := by
    rw [hK3]; exact hypA_cast hA hX hFK
  rw [hX]
  intro τ hτ
  rcases eq_or_lt_of_le htt with he | hlt
  · -- `t = t₁`: only `τ = 0`
    have hτ0 : τ = 0 := by
      apply le_antisymm _ hτ.1
      have := hτ.2; rw [← he, sub_self, zero_div] at this; exact this
    subst hτ0
    refine ⟨fun x _ => ⟨?_, ?_⟩, ?_⟩
    · rw [sub_self, abs_zero]; exact mul_nonneg hc1 hq0
    · rw [sub_self, abs_zero]; exact mul_nonneg hc2 hq0
    · simpa using sq_nonneg d3
  · obtain ⟨hpt, hint⟩ := lemmaOArc P Cs I γ C t₁ t um up hCs hadm hX hγ hsub hlt hJ hA' hI τ hτ
    have hsq : √τ ≤ q := by
      rw [Real.sqrt_le_left hq0]; exact (hτ.2.trans hτb).trans hq
    have hs0 : 0 ≤ √τ := Real.sqrt_nonneg τ
    refine ⟨fun x hx => ⟨(hpt x hx).1.trans ?_, (hpt x hx).2.trans ?_⟩, hint.trans ?_⟩
    · calc P.C1 Cs * √τ ≤ c1 * √τ := mul_le_mul_of_nonneg_right h1 hs0
        _ ≤ c1 * q := mul_le_mul_of_nonneg_left hsq hc1
    · calc P.C2 Cs * √τ ≤ c2 * √τ := mul_le_mul_of_nonneg_right h2 hs0
        _ ≤ c2 * q := mul_le_mul_of_nonneg_left hsq hc2
    · calc P.C3 Cs * τ ≤ c3 * τ := mul_le_mul_of_nonneg_right h3 hτ.1
        _ ≤ c3 * ρ := mul_le_mul_of_nonneg_left (hτ.2.trans hτb) hc3
        _ ≤ d3 ^ 2 := hd3

/-- The certified cone deviations at the horizon (`lemmaO_v32_consts.json` `cases[0]`
`deviation_upper_at_needed_time`: `C₁√t ≤ 0.00747719`, `C₂√t ≤ 0.0395462`, `√(C₃t) ≤ 0.0239123`; here from the
Lean constants `18.70, 98.87, 3574` and the ratio `1.6001·10⁻⁷`). -/
def devC : Dev := ⟨0.007481, 0.03956, 0.023915⟩

/-- The certified far deviations (`far_v32.case`: `0.00437207, 0.0380937, 0.0287707`; here from
`55.83, 486.39, 134945` and the ratio `6.134·10⁻⁹`). -/
def devF : Dev := ⟨0.0043727, 0.038095, 0.028771⟩

/-- **Step 1 of the H6 proof, cone family**: B4 + (H5) + horizon ⇒ the cone deviations `devC`. -/
theorem memberDev_cone {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ lam1 abar t : ℝ} {Θ : Set ℝ} (hγ : IsCDF I γ)
    (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hH : Horizon lam1 abar t₁ t) (h5 : OHandOff coneFam γ t₁ lam1 Θ)
    (hB : OApriori coneFam γ t₁ lam1 Θ t) : MemberDev coneFam γ t₁ lam1 Θ t devC := by
  have h := memberDev_of (c1 := 1870 / 100) (c2 := 9887 / 100) (c3 := 3574) (ρ := 1.6001e-7)
    (q := 4.0002e-4) (d3 := 0.023915) LemmaO.coneP hγ hsub htt hH h5 hB (by norm_num [coneFam])
    LemmaO.lemmaO_numbers_cone.1 LemmaO.cone_adm (by norm_num [coneFam, LemmaO.coneP])
    (by norm_num [coneFam, LemmaO.coneP]) rfl (by norm_num [coneFam, LemmaO.coneP])
    LemmaO.lemmaO_numbers_cone.2.1 LemmaO.lemmaO_numbers_cone.2.2.1 LemmaO.lemmaO_numbers_cone.2.2.2.1
    (by norm_num) (timeRatio_cone hH.2.1 hH.2.2.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  intro θc hθ C hC
  obtain ⟨um, up, h1, h2, h3, h4⟩ := h θc hθ C hC
  refine ⟨um, up, h1, h2, h3, fun τ hτ => ?_⟩
  obtain ⟨hp, hi⟩ := h4 τ hτ
  exact ⟨fun x hx => ⟨(hp x hx).1.trans (by norm_num [devC]), (hp x hx).2.trans (by norm_num [devC])⟩,
    hi.trans (by norm_num [devC])⟩

/-- **Step 1 of the H6 proof, far family**: B4 + (H5) + horizon ⇒ the far deviations `devF`. -/
theorem memberDev_far {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ lam1 abar t : ℝ} {Θ : Set ℝ} (hγ : IsCDF I γ)
    (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hH : Horizon lam1 abar t₁ t) (h5 : OHandOff farFam γ t₁ lam1 Θ)
    (hB : OApriori farFam γ t₁ lam1 Θ t) : MemberDev farFam γ t₁ lam1 Θ t devF := by
  have h := memberDev_of (c1 := 5583 / 100) (c2 := 48639 / 100) (c3 := 134945) (ρ := 6.134e-9)
    (q := 7.8321e-5) (d3 := 0.028771) LemmaO.farP hγ hsub htt hH h5 hB (by norm_num [farFam])
    LemmaO.lemmaO_numbers_far.1 LemmaO.far_adm (by norm_num [farFam, LemmaO.farP])
    (by norm_num [farFam, LemmaO.farP]) rfl (by norm_num [farFam, LemmaO.farP])
    LemmaO.lemmaO_numbers_far.2.1 LemmaO.lemmaO_numbers_far.2.2.1 LemmaO.lemmaO_numbers_far.2.2.2.1
    (by norm_num) (timeRatio_far hH.2.1 hH.2.2.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  intro θc hθ C hC
  obtain ⟨um, up, h1, h2, h3, h4⟩ := h θc hθ C hC
  refine ⟨um, up, h1, h2, h3, fun τ hτ => ?_⟩
  obtain ⟨hp, hi⟩ := h4 τ hτ
  exact ⟨fun x hx => ⟨(hp x hx).1.trans (by norm_num [devF]), (hp x hx).2.trans (by norm_num [devF])⟩,
    hi.trans (by norm_num [devF])⟩

end CWFlow.Hairclip.H6
