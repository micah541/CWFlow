import CWFlow.Hairclip.Toolkit.WL2

/-!
# Toolkit I (WP-18a), part 2: the weighted interpolation `V₁ ≤ (V₀(V₂ + c₁W V₀))^{1/2}`

Text: `ei_lemma_v4c_v44.tex:40` ("`V₁ ≤ (V₀(V₂ + c_{1W}V₀))^{1/2}`, `V₃ ≤ (V₂(V₄ + c_{1W}V₂))^{1/2}`, `c_{1W} = 0.8477`").
Source of the constant: `step3nl_v4c/agent_sob/SOB_NOTES.md` (I1_W) and `sob_constants_P2.py` (`R["c1W"]`):
`c_{1W} = ½ sup_{[a,R]} (ψ′² − ψ″)₊`, key `W/c1W/R=60` of `sob_constants_P2.json` (`constants.py:20`, `C1W`).

**Identity** (flux `R = W f f′ + ½ W ψ′ f²`, checked in sympy by `WP18a/tools/flux_check_18a.py`, "interp"):
`∫_a^b W f′² = −∫_a^b W f f″ + ½ ∫_a^b W (ψ′² − ψ″) f²` whenever `R(a) = R(b) = 0`
(for instance `f(a) = f(b) = 0`; or, in the `ρ`-version of the notes, `f′(0) = 0 = φ′(0)`, `f(X) = 0`).
**Bound**: if `ψ′² − ψ″ ≤ 2c` on `[a, b]`, `c ≥ 0`, then `‖f′‖²_W ≤ ‖f‖_W ‖f″‖_W + c‖f‖²_W`.

Regularity: `f ∈ C¹([a, b])` and `f′` differentiable off a finite set `B` with `f″` integrable (and `W f″²`
integrable), which is the class of `v″` in Theorem U-1 (`Jet4`: `v₂, v₃` continuous, `v₄` with jumps). So both
interpolations of `ei:40` are instances: level 0 (`f = v`, no exceptional set needed) and level 2 (`f = v″`,
`interp_level2`).
The weight is given as in `K6.WJet2`: `W > 0`, `W′ = −P₁W`, `P₁′ = P₂`, i.e. `P₁ = ψ′`, `P₂ = ψ″`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Toolkit

open CWFlow.Hairclip.K6

/-- The flux of the interpolation identity: `R = W f f′ + ½ W P₁ f²`. -/
def interpFlux (W P1 f f1 : ℝ → ℝ) (x : ℝ) : ℝ := W x * f x * f1 x + W x * P1 x * f x ^ 2 / 2

/-- **Interpolation identity** (`ei:40`, (I1_W)): if the flux `W f f′ + ½WP₁f²` vanishes at `a` and `b`,
`∫ W f′² = −∫ W f f″ + ½∫ W (P₁² − P₂) f²`. -/
theorem interp_identity {a b : ℝ} (B : Finset ℝ) {W P1 P2 f f1 f2 : ℝ → ℝ} (hab : a ≤ b)
    (hW : WJet2 a b W P1 P2) (hf : ContinuousOn f (Icc a b)) (hf1 : ContinuousOn f1 (Icc a b))
    (df : ∀ x ∈ Ioo a b, HasDerivAt f (f1 x) x) (df1 : ∀ x ∈ Ioo a b, x ∉ B → HasDerivAt f1 (f2 x) x)
    (hf2 : IntervalIntegrable f2 volume a b)
    (hRa : interpFlux W P1 f f1 a = 0) (hRb : interpFlux W P1 f f1 b = 0) :
    (∫ x in a..b, W x * f1 x ^ 2)
      = (∫ x in a..b, (-(W x * f x * f2 x))) + ∫ x in a..b, W x * (P1 x ^ 2 - P2 x) * f x ^ 2 / 2 := by
  have cW := hW.cW; have cP1 := hW.p1.c; have cP2 := hW.p1.c'
  have iWff2 : IntervalIntegrable (fun x => W x * f x * f2 x) volume a b :=
    ii_W_mul_of_continuousOn_of_ii hab cW hf hf2
  have i3 : IntervalIntegrable (fun x => W x * (P1 x ^ 2 - P2 x) * f x ^ 2 / 2) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)
  have iN : IntervalIntegrable (fun x => -(W x * f x * f2 x)) volume a b := iWff2.neg
  rw [← intervalIntegral.integral_add iN i3]
  refine integral_eq_of_flux hab B (R := interpFlux W P1 f f1) (by unfold interpFlux; fun_prop) hRa hRb ?_
    (ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)) (iN.add i3)
  intro x hx hxB
  have h := (((hW.dW x hx).mul (df x hx)).mul (df1 x hx hxB)).add
    ((((hW.dW x hx).mul (hW.p1.d x hx)).mul ((df x hx).pow 2)).div_const 2)
  unfold interpFlux
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  push_cast
  ring

/-- **Interpolation inequality, squared form** (`ei:40`): with `P₁² − P₂ ≤ 2c` on `[a, b]` (`c = c_{1W}`, key
`W/c1W/R=60`), `‖f′‖²_W ≤ ‖f‖_W ‖f″‖_W + c ‖f‖²_W`. -/
theorem interp_sq_le {a b c : ℝ} (B : Finset ℝ) {W P1 P2 f f1 f2 : ℝ → ℝ} (hab : a ≤ b)
    (hW : WJet2 a b W P1 P2) (hf : ContinuousOn f (Icc a b)) (hf1 : ContinuousOn f1 (Icc a b))
    (df : ∀ x ∈ Ioo a b, HasDerivAt f (f1 x) x) (df1 : ∀ x ∈ Ioo a b, x ∉ B → HasDerivAt f1 (f2 x) x)
    (hf2 : IntervalIntegrable f2 volume a b) (hWf2 : IntervalIntegrable (fun x => W x * f2 x ^ 2) volume a b)
    (hRa : interpFlux W P1 f f1 a = 0) (hRb : interpFlux W P1 f f1 b = 0)
    (hc : ∀ x ∈ Icc a b, P1 x ^ 2 - P2 x ≤ 2 * c) :
    wl2 W a b f1 ^ 2 ≤ wl2 W a b f * wl2 W a b f2 + c * wl2 W a b f ^ 2 := by
  have cW := hW.cW; have cP1 := hW.p1.c; have cP2 := hW.p1.c'
  have hW0 : ∀ x ∈ Icc a b, 0 ≤ W x := fun x hx => (hW.pos x hx).le
  rw [wl2_sq hab hW0, interp_identity B hab hW hf hf1 df df1 hf2 hRa hRb, wl2_sq hab hW0]
  have iWff2 : IntervalIntegrable (fun x => W x * f x * f2 x) volume a b :=
    ii_W_mul_of_continuousOn_of_ii hab cW hf hf2
  have e1 : (∫ x in a..b, (-(W x * f x * f2 x))) ≤ wl2 W a b f * wl2 W a b f2 := by
    rw [intervalIntegral.integral_neg]
    exact (neg_le_abs _).trans
      (abs_integral_W_mul_le hab hW0 (ii_W_sq_of_continuousOn hab cW hf) hWf2 iWff2)
  have e2 : (∫ x in a..b, W x * (P1 x ^ 2 - P2 x) * f x ^ 2 / 2) ≤ c * ∫ x in a..b, W x * f x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop))
      (ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)) fun x hx => ?_
    have h1 := hc x hx
    have h2 : 0 ≤ W x * f x ^ 2 := mul_nonneg (hW0 x hx) (sq_nonneg _)
    nlinarith
  linarith

/-- **Interpolation inequality** (`ei:40`): `‖f′‖_W ≤ (‖f‖_W (‖f″‖_W + c‖f‖_W))^{1/2}`. -/
theorem interp_le {a b c : ℝ} (B : Finset ℝ) {W P1 P2 f f1 f2 : ℝ → ℝ} (hab : a ≤ b)
    (hW : WJet2 a b W P1 P2) (hf : ContinuousOn f (Icc a b)) (hf1 : ContinuousOn f1 (Icc a b))
    (df : ∀ x ∈ Ioo a b, HasDerivAt f (f1 x) x) (df1 : ∀ x ∈ Ioo a b, x ∉ B → HasDerivAt f1 (f2 x) x)
    (hf2 : IntervalIntegrable f2 volume a b) (hWf2 : IntervalIntegrable (fun x => W x * f2 x ^ 2) volume a b)
    (hRa : interpFlux W P1 f f1 a = 0) (hRb : interpFlux W P1 f f1 b = 0)
    (hc : ∀ x ∈ Icc a b, P1 x ^ 2 - P2 x ≤ 2 * c) :
    wl2 W a b f1 ≤ √(wl2 W a b f * (wl2 W a b f2 + c * wl2 W a b f)) := by
  have h := interp_sq_le B hab hW hf hf1 df df1 hf2 hWf2 hRa hRb hc
  rw [← Real.sqrt_sq (wl2_nonneg W a b f1)]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- The flux vanishes where `f` does. -/
theorem interpFlux_eq_zero {W P1 f f1 : ℝ → ℝ} {x : ℝ} (h : f x = 0) : interpFlux W P1 f f1 x = 0 := by
  simp [interpFlux, h]

/-- **Level 0** (`ei:40`, `V₁ ≤ (V₀(V₂ + c_{1W}V₀))^{1/2}`) for `v ∈ Jet4` vanishing at both ends (the cut-off
`v = ζg` vanishes at `10.25` and `60`). -/
theorem interp_level0 {a b c : ℝ} {B : Finset ℝ} {W P1 P2 v0 v1 v2 v3 v4 : ℝ → ℝ} (hab : a ≤ b)
    (hW : WJet2 a b W P1 P2) (hv : Jet4 a b B v0 v1 v2 v3 v4) (h0a : v0 a = 0) (h0b : v0 b = 0)
    (hc : ∀ x ∈ Icc a b, P1 x ^ 2 - P2 x ≤ 2 * c) :
    wl2 W a b v1 ≤ √(wl2 W a b v0 * (wl2 W a b v2 + c * wl2 W a b v0)) :=
  interp_le ∅ hab hW hv.c0 hv.c1 hv.d0 (fun x hx _ => hv.d1 x hx)
    (ContinuousOn.intervalIntegrable_of_Icc hab hv.c2) (ii_W_sq_of_continuousOn hab hW.cW hv.c2)
    (interpFlux_eq_zero h0a) (interpFlux_eq_zero h0b) hc

/-- **Level 2** (`ei:40`, `V₃ ≤ (V₂(V₄ + c_{1W}V₂))^{1/2}`) for `v ∈ Jet4` with `v″ = 0` at both ends
(`ζ″ = 0` at `10.25` and `60`) and `W v⁗²` integrable (`V₄ < ∞`). -/
theorem interp_level2 {a b c : ℝ} {B : Finset ℝ} {W P1 P2 v0 v1 v2 v3 v4 : ℝ → ℝ} (hab : a ≤ b)
    (hW : WJet2 a b W P1 P2) (hv : Jet4 a b B v0 v1 v2 v3 v4) (h2a : v2 a = 0) (h2b : v2 b = 0)
    (hW4 : IntervalIntegrable (fun x => W x * v4 x ^ 2) volume a b)
    (hc : ∀ x ∈ Icc a b, P1 x ^ 2 - P2 x ≤ 2 * c) :
    wl2 W a b v3 ≤ √(wl2 W a b v2 * (wl2 W a b v4 + c * wl2 W a b v2)) :=
  interp_le B hab hW hv.c2 hv.c3 hv.d2 hv.d3 hv.i4 hW4 (interpFlux_eq_zero h2a) (interpFlux_eq_zero h2b) hc

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Toolkit.interp_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_identity
/-- info: 'CWFlow.Hairclip.Toolkit.interp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_le
/-- info: 'CWFlow.Hairclip.Toolkit.interp_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_level0
/-- info: 'CWFlow.Hairclip.Toolkit.interp_level2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_level2

end CWFlow.Hairclip.Toolkit
