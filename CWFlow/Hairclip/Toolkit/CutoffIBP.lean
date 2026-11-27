import CWFlow.Hairclip.Toolkit.Sobolev

/-!
# Toolkit I (WP-18a), part 4: the level-0 cutoff integration by parts (I10) and the zone rule

Text: `ei_lemma_v4c_v44.tex:77` ("Level-0 integration by parts (no boundary term, `ζ = 0` at both ends) (I10):
`⟨v, ζf′⟩_W = −∫(Wζv)′f`, `(Wζv)′ = W(ζv′ + (ζ′ − ψ′ζ)v)`, and `‖ζv′ + (ζ′ − ψ′ζ)v‖_{W,zone} ≤ V₁ + κ_zone V₀`.
*Zone rule*: no integration by parts on a sub-zone; integrals … are split as `∫_IR + ∫_{Z₁} + ∫_OR` after the global
identities"), used by `T₅` (`ei:133–134`, items (v), (vi): `(V₁ + κ_{Z1}V₀)(…)`, `(V₁ + κ_IR V₀) r_{Wρ}(…)`) and `T₇`
(`ei:136`, `F_{nW}(α)(V₁ + κV₀)`); the certification list `ei:151` item (b), (e).

Constants: `κ_zone` = keys `KAP_IR`, `KAP_Z1`, `KAP_OR`, `KAP` of `v4cert/out/c1_cut_sups.json`,
`c1_cut_sups.py:87–91`: `KAP_zone = sup_zone (|ζ′| + ψ′ζ)`. Since `0 ≤ ζ ≤ 1` and `ψ′ ≥ 0` there,
`|ζ′ − ψ′ζ| ≤ |ζ′| + ψ′ζ ≤ κ_zone` (`abs_sub_le_kappa`), which is the hypothesis used below.

The identity is a flux identity (flux `R = Wζvf`, sympy check `WP18a/tools/flux_check_18a.py`, "I10"), valid for
`f ∈ C⁰` differentiable off a finite set with integrable `f′` (`N_low`, `Φ_F`: `C¹`; the lemma allows jumps).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Toolkit

open CWFlow.Hairclip.K6

/-- `(Wζv)′/W = ζv′ + (ζ′ − P₁ζ)v` at a point. -/
def cutoffDer (P1 ζ ζ1 v v1 : ℝ → ℝ) (x : ℝ) : ℝ := ζ x * v1 x + (ζ1 x - P1 x * ζ x) * v x

/-- **(I10), identity** (`ei:77`): `∫_a^b W v ζ f′ = −∫_a^b W (ζv′ + (ζ′ − P₁ζ)v) f` when the flux `Wζvf` vanishes
at `a` and `b` (e.g. `ζ(a) = ζ(b) = 0`). -/
theorem cutoff_ibp_identity {a b : ℝ} (B : Finset ℝ) {W P1 ζ ζ1 v v1 f f1 : ℝ → ℝ} (hab : a ≤ b)
    (hW : WJet1 a b W P1) (hζ : ContinuousOn ζ (Icc a b)) (hζ1 : ContinuousOn ζ1 (Icc a b))
    (dζ : ∀ x ∈ Ioo a b, HasDerivAt ζ (ζ1 x) x) (hv : ContinuousOn v (Icc a b)) (hv1 : ContinuousOn v1 (Icc a b))
    (dv : ∀ x ∈ Ioo a b, HasDerivAt v (v1 x) x) (hf : ContinuousOn f (Icc a b))
    (df : ∀ x ∈ Ioo a b, x ∉ B → HasDerivAt f (f1 x) x) (hf1 : IntervalIntegrable f1 volume a b)
    (hRa : W a * ζ a * v a * f a = 0) (hRb : W b * ζ b * v b * f b = 0) :
    (∫ x in a..b, W x * v x * (ζ x * f1 x)) = ∫ x in a..b, (-(W x * cutoffDer P1 ζ ζ1 v v1 x * f x)) := by
  have cW := hW.cW; have cP := hW.cP1
  have iL : IntervalIntegrable (fun x => W x * v x * (ζ x * f1 x)) volume a b := by
    have := hf1.continuousOn_mul (g := fun x => W x * v x * ζ x) (by rw [uIcc_of_le hab]; fun_prop)
    convert this using 1; funext x; ring
  refine integral_eq_of_flux hab B (R := fun x => W x * ζ x * v x * f x) (by fun_prop) hRa hRb ?_ iL
    (ContinuousOn.intervalIntegrable_of_Icc hab (by unfold cutoffDer; fun_prop))
  intro x hx hxB
  have h := (((hW.dW x hx).mul (dζ x hx)).mul (dv x hx)).mul (df x hx hxB)
  refine h.congr_deriv ?_
  unfold cutoffDer
  simp only [Pi.mul_apply]
  ring

/-- `|ζ′ − P₁ζ| ≤ |ζ′| + P₁ζ` when `P₁ζ ≥ 0` (so `KAP_zone = sup(|ζ′| + ψ′ζ)` bounds `|ζ′ − ψ′ζ|`). -/
theorem abs_sub_le_kappa {z1 p z κ : ℝ} (hpz : 0 ≤ p * z) (hκ : |z1| + p * z ≤ κ) : |z1 - p * z| ≤ κ := by
  calc |z1 - p * z| ≤ |z1| + |p * z| := abs_sub _ _
    _ = |z1| + p * z := by rw [abs_of_nonneg hpz]
    _ ≤ κ := hκ

/-- **(I10), zone bound** (`ei:77`): `|ζ| ≤ 1` and `|ζ′ − P₁ζ| ≤ κ` on the zone give
`‖ζv′ + (ζ′ − P₁ζ)v‖_{W,zone} ≤ ‖v′‖_{W,zone} + κ‖v‖_{W,zone}`. -/
theorem wl2_cutoffDer_le {a b κ : ℝ} {W P1 ζ ζ1 v v1 : ℝ → ℝ} (hab : a ≤ b) (hW0 : ∀ x ∈ Icc a b, 0 ≤ W x)
    (hWc : ContinuousOn W (Icc a b)) (hP : ContinuousOn P1 (Icc a b)) (hζc : ContinuousOn ζ (Icc a b))
    (hζ1c : ContinuousOn ζ1 (Icc a b)) (hv : ContinuousOn v (Icc a b)) (hv1 : ContinuousOn v1 (Icc a b))
    (hζ : ∀ x ∈ Icc a b, |ζ x| ≤ 1) (hκ0 : 0 ≤ κ) (hκ : ∀ x ∈ Icc a b, |ζ1 x - P1 x * ζ x| ≤ κ) :
    wl2 W a b (cutoffDer P1 ζ ζ1 v v1) ≤ wl2 W a b v1 + κ * wl2 W a b v := by
  have ii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc a b) → IntervalIntegrable h volume a b :=
    fun hh => hh.intervalIntegrable_of_Icc hab
  have h1 : wl2 W a b (fun x => ζ x * v1 x) ≤ 1 * wl2 W a b v1 :=
    wl2_le_mul_of_abs_le hab hW0 zero_le_one
      (fun x hx => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hζ x hx) (abs_nonneg _))
      (ii (by fun_prop)) (ii (by fun_prop))
  have h2 : wl2 W a b (fun x => (ζ1 x - P1 x * ζ x) * v x) ≤ κ * wl2 W a b v :=
    wl2_le_mul_of_abs_le hab hW0 hκ0
      (fun x hx => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hκ x hx) (abs_nonneg _))
      (ii (by fun_prop)) (ii (by fun_prop))
  have h3 := wl2_add_le (W := W) (f := fun x => ζ x * v1 x) (g := fun x => (ζ1 x - P1 x * ζ x) * v x) hab hW0
    (ii (by fun_prop)) (ii (by fun_prop)) (ii (by fun_prop))
  unfold cutoffDer
  linarith

/-- One zone of the level-0 pairing: `|∫_zone W (ζv′ + (ζ′ − P₁ζ)v) f| ≤ (‖v′‖ + κ‖v‖)‖f‖` on the zone. -/
theorem abs_integral_cutoffDer_le {a b κ : ℝ} {W P1 ζ ζ1 v v1 f : ℝ → ℝ} (hab : a ≤ b)
    (hW0 : ∀ x ∈ Icc a b, 0 ≤ W x) (hWc : ContinuousOn W (Icc a b)) (hP : ContinuousOn P1 (Icc a b))
    (hζc : ContinuousOn ζ (Icc a b)) (hζ1c : ContinuousOn ζ1 (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hv1 : ContinuousOn v1 (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hζ : ∀ x ∈ Icc a b, |ζ x| ≤ 1) (hκ0 : 0 ≤ κ) (hκ : ∀ x ∈ Icc a b, |ζ1 x - P1 x * ζ x| ≤ κ) :
    |∫ x in a..b, W x * cutoffDer P1 ζ ζ1 v v1 x * f x| ≤ (wl2 W a b v1 + κ * wl2 W a b v) * wl2 W a b f := by
  have ii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc a b) → IntervalIntegrable h volume a b :=
    fun hh => hh.intervalIntegrable_of_Icc hab
  calc |∫ x in a..b, W x * cutoffDer P1 ζ ζ1 v v1 x * f x|
        ≤ wl2 W a b (cutoffDer P1 ζ ζ1 v v1) * wl2 W a b f :=
        abs_integral_W_mul_le hab hW0 (ii (by unfold cutoffDer; fun_prop)) (ii (by fun_prop))
          (ii (by unfold cutoffDer; fun_prop))
    _ ≤ (wl2 W a b v1 + κ * wl2 W a b v) * wl2 W a b f :=
        mul_le_mul_of_nonneg_right (wl2_cutoffDer_le hab hW0 hWc hP hζc hζ1c hv hv1 hζ hκ0 hκ)
          (wl2_nonneg _ _ _ _)

/-- **(I10) with the zone rule** (`ei:77`, `ei:133–136`): on `[a, d]` split into the zones `[a, b]`, `[b, c]`,
`[c, d]` (IR, `Z₁`, OR), with `ζ = 0` at `a` and `d`, `|ζ| ≤ 1`, and `|ζ′ − P₁ζ| ≤ κᵢ` on zone `i`:
`|⟨v, ζf′⟩_W| ≤ Σᵢ (V₁ + κᵢV₀)‖f‖_{W,zoneᵢ}`, with the *global* `V₁ = ‖v′‖_{W,[a,d]}`, `V₀ = ‖v‖_{W,[a,d]}` (the
form of `rhs_iv.py:161–163`, `(V1 + KAP_Z1·V0)(…)`, `(V1 + KAP_IR·V0)·RWR·(…)`). -/
theorem cutoff_ibp_three_zones {a b c d κ1 κ2 κ3 : ℝ} (B : Finset ℝ) {W P1 ζ ζ1 v v1 f f1 : ℝ → ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hW : WJet1 a d W P1)
    (hζc : ContinuousOn ζ (Icc a d)) (hζ1c : ContinuousOn ζ1 (Icc a d)) (dζ : ∀ x ∈ Ioo a d, HasDerivAt ζ (ζ1 x) x)
    (hv : ContinuousOn v (Icc a d)) (hv1 : ContinuousOn v1 (Icc a d)) (dv : ∀ x ∈ Ioo a d, HasDerivAt v (v1 x) x)
    (hf : ContinuousOn f (Icc a d)) (df : ∀ x ∈ Ioo a d, x ∉ B → HasDerivAt f (f1 x) x)
    (hf1 : IntervalIntegrable f1 volume a d) (hζa : ζ a = 0) (hζd : ζ d = 0)
    (hζ : ∀ x ∈ Icc a d, |ζ x| ≤ 1) (hκ10 : 0 ≤ κ1) (hκ20 : 0 ≤ κ2) (hκ30 : 0 ≤ κ3)
    (hκ1 : ∀ x ∈ Icc a b, |ζ1 x - P1 x * ζ x| ≤ κ1) (hκ2 : ∀ x ∈ Icc b c, |ζ1 x - P1 x * ζ x| ≤ κ2)
    (hκ3 : ∀ x ∈ Icc c d, |ζ1 x - P1 x * ζ x| ≤ κ3) :
    |∫ x in a..d, W x * v x * (ζ x * f1 x)|
      ≤ (wl2 W a d v1 + κ1 * wl2 W a d v) * wl2 W a b f + (wl2 W a d v1 + κ2 * wl2 W a d v) * wl2 W b c f
        + (wl2 W a d v1 + κ3 * wl2 W a d v) * wl2 W c d f := by
  have had : a ≤ d := hab.trans (hbc.trans hcd)
  have hW0 : ∀ x ∈ Icc a d, 0 ≤ W x := fun x hx => (hW.pos x hx).le
  have cW := hW.cW; have cP := hW.cP1
  rw [cutoff_ibp_identity B had hW hζc hζ1c dζ hv hv1 dv hf df hf1 (by simp [hζa]) (by simp [hζd]),
    intervalIntegral.integral_neg, abs_neg]
  set G : ℝ → ℝ := fun x => W x * cutoffDer P1 ζ ζ1 v v1 x * f x
  have cG : ContinuousOn G (Icc a d) := by simp only [G]; unfold cutoffDer; fun_prop
  have iG : ∀ {p q : ℝ}, a ≤ p → p ≤ q → q ≤ d → IntervalIntegrable G volume p q := fun hp hpq hq =>
    (cG.mono (Icc_subset_Icc hp hq)).intervalIntegrable_of_Icc hpq
  have hsplit : (∫ x in a..d, G x) = (∫ x in a..b, G x) + (∫ x in b..c, G x) + ∫ x in c..d, G x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (iG le_rfl hab (hbc.trans hcd)) (iG hab hbc hcd),
      intervalIntegral.integral_add_adjacent_intervals (iG le_rfl (hab.trans hbc) hcd) (iG (hab.trans hbc) hcd le_rfl)]
  -- one zone `[p, q] ⊆ [a, d]`, with the zone norms bounded by the global ones
  have zone : ∀ {p q κ : ℝ}, a ≤ p → p ≤ q → q ≤ d → 0 ≤ κ → (∀ x ∈ Icc p q, |ζ1 x - P1 x * ζ x| ≤ κ) →
      |∫ x in p..q, G x| ≤ (wl2 W a d v1 + κ * wl2 W a d v) * wl2 W p q f := by
    intro p q κ hp hpq hq hκ0 hκ
    have hs : Icc p q ⊆ Icc a d := Icc_subset_Icc hp hq
    have h := abs_integral_cutoffDer_le hpq (fun x hx => hW0 x (hs hx)) (cW.mono hs) (cP.mono hs) (hζc.mono hs)
      (hζ1c.mono hs) (hv.mono hs) (hv1.mono hs) (hf.mono hs) (fun x hx => hζ x (hs hx)) hκ0 hκ
    have m1 := wl2_mono_interval hp hpq hq hW0 (ii_W_sq_of_continuousOn had cW hv1)
    have m0 := wl2_mono_interval hp hpq hq hW0 (ii_W_sq_of_continuousOn had cW hv)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (wl2_nonneg _ _ _ _))
    exact add_le_add m1 (mul_le_mul_of_nonneg_left m0 hκ0)
  rw [hsplit]
  have z1 := zone le_rfl hab (hbc.trans hcd) hκ10 hκ1
  have z2 := zone hab hbc hcd hκ20 hκ2
  have z3 := zone (hab.trans hbc) hcd le_rfl hκ30 hκ3
  calc |(∫ x in a..b, G x) + (∫ x in b..c, G x) + ∫ x in c..d, G x|
        ≤ |(∫ x in a..b, G x) + (∫ x in b..c, G x)| + |∫ x in c..d, G x| := abs_add_le _ _
    _ ≤ |∫ x in a..b, G x| + |∫ x in b..c, G x| + |∫ x in c..d, G x| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Toolkit.cutoff_ibp_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cutoff_ibp_identity
/-- info: 'CWFlow.Hairclip.Toolkit.wl2_cutoffDer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wl2_cutoffDer_le
/-- info: 'CWFlow.Hairclip.Toolkit.cutoff_ibp_three_zones' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cutoff_ibp_three_zones

end CWFlow.Hairclip.Toolkit
