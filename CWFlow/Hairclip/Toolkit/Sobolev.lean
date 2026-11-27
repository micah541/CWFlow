import CWFlow.Hairclip.Toolkit.WL2

/-!
# Toolkit I (WP-18a), part 3: zone Sobolev sups (`K_W`, `K_ρ`, `K_{W,IR}`) and the Hardy bounds (`Φ`, `h_f`, `H_f`)

Sources (`ei` = `writeup/lemmaU/bulk/fix27_texts_v44/ei_lemma_v4c_v44.tex`):

* **Right-end Sobolev sup** (`ei:42`, `supv₂ = (V₂K_W(Ψ_{1W}V₂ + 2V₃))^{1/2}`; the `K_ρ` sups `S_{1r}, S_{2r}`):
  `step3nl_v4c/agent_sob/SOB_NOTES.md` (I2), (I2_W): for `f(b) = 0` and `x ∈ [a, b]`,
  `W(x) f(x)² = ∫_x^b W(ψ′f² − 2ff′) ≤ Ψ₁‖f‖²_W + 2‖f‖_W‖f′‖_W`, `Ψ₁ ≥ sup ψ′` (key `W/Psi1/R=60/from_10.25`), and
  `f(x)² ≤ K(Ψ₁‖f‖² + 2‖f‖‖f′‖)` for `K ≥ 1/W(x)` (keys `W/K_W_region/*`, `rho/K_region/*`). `sq_le_right`,
  `sq_le_right_K`, `abs_le_right_K`. The same lemma serves `ρ = e^{−φ}` (`W := ρ`, `P₁ := φ′`).
* **Left-end Sobolev sup with `ψ′ ≥ 0`** (`ei:42`, `S_{1z} = (2K_{W,IR}V₁V₂)^{1/2} + …`; `ei:133` "`sup_IR|f|² ≤
  2K_{W,IR}‖f‖_W‖f′‖_W` for `f` vanishing at `10.25`, since `ψ′ ≥ 0` and `W` decreases"; key `KWIR = 1/W(16.25)`,
  `v4cert/c1_cut_sups.py:85`): `W(x) f(x)² = ∫_a^x W(2ff′ − ψ′f²) ≤ 2‖f‖_W‖f′‖_W`. `sq_le_left`, `sq_le_left_K`.
* **Hardy, pointwise** (`ei:133`, `|w(x)| ≤ |w(16.25)| + Φ(x)^{1/2}V₀`; `ei:134` on `[34.25, 57]` with
  `Φ(x) − Φ(34.25)`): `Φ(x) = ∫_{x₀}^x 1/W` (`v4cert/c4_hardy.py`), by Cauchy–Schwarz. `abs_le_hardy`.
* **Hardy, integrated** (`ei:133`, `‖1_{Z₁}A₀w‖_W ≤ h_{A0}s_{w16} + H_{A0}V₀`; keys `HD[α][hA0, HA0, hB0, HB0, hEA1,
  HEA1]`, and `C0Hb`): if `|F| ≤ A|w|` on `Z = [x₀, x₁]`, `∫_Z W A² ≤ h²`, `∫_Z W A² Φ ≤ H²`, then
  `‖F‖_{W,Z} ≤ h|w(x₀)| + H‖w′‖_{W,Z}`. `wl2_le_hardy`. (`c4_hardy.py` computes `h² ≥ ∫_Z W A²` and
  `H² ≥ ∫_Z W A² Φ` with `A` the per-box sup function, `W ≤ W_up(x_lo)` and `Φ ≤ Φ_up(x_hi)`; those are exactly the
  two hypotheses `hh`, `hH` here.)

All functions here are `C¹` on the interval (`f = v′, v″` or `w`), so continuity hypotheses are used.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Toolkit

open CWFlow.Hairclip.K6

/-- **A weight `W = e^{−ψ}` with `P₁ = ψ′`** on `[a, b]` (first-order part of `K6.WJet2`): `W > 0`, `W′ = −P₁W`,
`W` and `P₁` continuous. -/
structure WJet1 (a b : ℝ) (W P1 : ℝ → ℝ) : Prop where
  pos : ∀ x ∈ Icc a b, 0 < W x
  cW : ContinuousOn W (Icc a b)
  cP1 : ContinuousOn P1 (Icc a b)
  dW : ∀ x ∈ Ioo a b, HasDerivAt W (-(P1 x * W x)) x

theorem WJet2.toWJet1 {a b : ℝ} {W P1 P2 : ℝ → ℝ} (h : WJet2 a b W P1 P2) : WJet1 a b W P1 :=
  ⟨h.pos, h.cW, h.p1.c, h.dW⟩

theorem WJet1.mono {a b c d : ℝ} {W P1 : ℝ → ℝ} (h : WJet1 a b W P1) (hac : a ≤ c) (hdb : d ≤ b) :
    WJet1 c d W P1 :=
  ⟨fun x hx => h.pos x ⟨hac.trans hx.1, hx.2.trans hdb⟩, h.cW.mono (Icc_subset_Icc hac hdb),
    h.cP1.mono (Icc_subset_Icc hac hdb), fun x hx => h.dW x ⟨hac.trans_lt hx.1, hx.2.trans_le hdb⟩⟩

/-- `∫_x^y W|ff′| ≤ ‖f‖_{W,[a,b]}‖f′‖_{W,[a,b]}` for `[x, y] ⊆ [a, b]` (Cauchy–Schwarz on `[x, y]`, then
monotonicity of the norms). -/
theorem integral_W_abs_mul_le_sub {W f g : ℝ → ℝ} {a b x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b)
    (hW : ∀ z ∈ Icc a b, 0 ≤ W z) (hWc : ContinuousOn W (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) :
    ∫ z in x..y, W z * |f z * g z| ≤ wl2 W a b f * wl2 W a b g := by
  have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hax hyb
  have hab : a ≤ b := hax.trans (hxy.trans hyb)
  calc ∫ z in x..y, W z * |f z * g z| ≤ wl2 W x y f * wl2 W x y g :=
        integral_W_abs_mul_le hxy (fun z hz => hW z (hs hz)) (hWc.mono hs) (hf.mono hs) (hg.mono hs)
    _ ≤ wl2 W a b f * wl2 W a b g :=
        mul_le_mul (wl2_mono_interval hax hxy hyb hW (ii_W_sq_of_continuousOn hab hWc hf))
          (wl2_mono_interval hax hxy hyb hW (ii_W_sq_of_continuousOn hab hWc hg)) (wl2_nonneg _ _ _ _)
          (wl2_nonneg _ _ _ _)

/-- FTC for `W f²` on `[x, y] ⊆ [a, b]`: `W(y)f(y)² − W(x)f(x)² = ∫_x^y W(2ff′ − P₁f²)`. -/
theorem W_sq_sub_eq_integral {W P1 f f1 : ℝ → ℝ} {a b x y : ℝ} (hW : WJet1 a b W P1) (hf : ContinuousOn f (Icc a b))
    (hf1 : ContinuousOn f1 (Icc a b)) (df : ∀ z ∈ Ioo a b, HasDerivAt f (f1 z) z) (hax : a ≤ x) (hxy : x ≤ y)
    (hyb : y ≤ b) :
    W y * f y ^ 2 - W x * f x ^ 2 = ∫ z in x..y, (2 * (W z * (f z * f1 z)) - W z * P1 z * f z ^ 2) := by
  have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hax hyb
  have cW := hW.cW.mono hs; have cP := hW.cP1.mono hs; have cf := hf.mono hs; have cf1 := hf1.mono hs
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun z => W z * f z ^ 2) hxy (by fun_prop) (fun z hz => ?_)
    (ContinuousOn.intervalIntegrable_of_Icc hxy (by fun_prop))
  have hz' : z ∈ Ioo a b := ⟨hax.trans_lt hz.1, hz.2.trans_le hyb⟩
  exact ((hW.dW z hz').mul ((df z hz').pow 2)).congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)

/-! ### Right-end Sobolev sup (`K_W`, `K_ρ`) -/

/-- **Right-end Sobolev bound** (SOB_NOTES (I2_W)): `f(b) = 0`, `P₁ ≤ Ψ` on `[a, b]`, `Ψ ≥ 0`, `x ∈ [a, b]`:
`W(x) f(x)² ≤ Ψ‖f‖²_W + 2‖f‖_W‖f′‖_W` (norms on `[a, b]`). -/
theorem sq_le_right {W P1 f f1 : ℝ → ℝ} {a b x Ψ : ℝ} (hW : WJet1 a b W P1) (hf : ContinuousOn f (Icc a b))
    (hf1 : ContinuousOn f1 (Icc a b)) (df : ∀ z ∈ Ioo a b, HasDerivAt f (f1 z) z) (hfb : f b = 0)
    (hΨ : 0 ≤ Ψ) (hP1 : ∀ z ∈ Icc a b, P1 z ≤ Ψ) (hx : x ∈ Icc a b) :
    W x * f x ^ 2 ≤ Ψ * wl2 W a b f ^ 2 + 2 * (wl2 W a b f * wl2 W a b f1) := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hW0 : ∀ z ∈ Icc a b, 0 ≤ W z := fun z hz => (hW.pos z hz).le
  have hs : Icc x b ⊆ Icc a b := Icc_subset_Icc hx.1 le_rfl
  have cW := hW.cW; have cP := hW.cP1
  have hE := W_sq_sub_eq_integral hW hf hf1 df hx.1 hx.2 le_rfl
  rw [hfb] at hE
  have i1 : IntervalIntegrable (fun z => W z * P1 z * f z ^ 2) volume x b :=
    ContinuousOn.intervalIntegrable_of_Icc hx.2 ((by fun_prop : ContinuousOn (fun z => W z * P1 z * f z ^ 2)
      (Icc a b)).mono hs)
  have i2 : IntervalIntegrable (fun z => 2 * (W z * (f z * f1 z))) volume x b :=
    ContinuousOn.intervalIntegrable_of_Icc hx.2 ((by fun_prop : ContinuousOn (fun z => 2 * (W z * (f z * f1 z)))
      (Icc a b)).mono hs)
  rw [intervalIntegral.integral_sub i2 i1] at hE
  -- `∫_x^b W P₁ f² ≤ Ψ ‖f‖²`
  have e1 : (∫ z in x..b, W z * P1 z * f z ^ 2) ≤ Ψ * wl2 W a b f ^ 2 := by
    calc (∫ z in x..b, W z * P1 z * f z ^ 2) ≤ ∫ z in x..b, Ψ * (W z * f z ^ 2) := by
          refine intervalIntegral.integral_mono_on hx.2 i1
            (ContinuousOn.intervalIntegrable_of_Icc hx.2 ((by fun_prop : ContinuousOn
              (fun z => Ψ * (W z * f z ^ 2)) (Icc a b)).mono hs)) fun z hz => ?_
          have h1 := hP1 z (hs hz); have h2 : 0 ≤ W z * f z ^ 2 := mul_nonneg (hW0 z (hs hz)) (sq_nonneg _)
          nlinarith
      _ = Ψ * wl2 W x b f ^ 2 := by
          rw [intervalIntegral.integral_const_mul, wl2_sq hx.2 (fun z hz => hW0 z (hs hz))]
      _ ≤ Ψ * wl2 W a b f ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wl2_nonneg _ _ _ _) ?_ 2) hΨ
          exact wl2_mono_interval hx.1 hx.2 le_rfl hW0 (ii_W_sq_of_continuousOn hab cW hf)
  -- `−∫_x^b 2W f f′ ≤ 2‖f‖‖f′‖`
  have e2 : -(∫ z in x..b, 2 * (W z * (f z * f1 z))) ≤ 2 * (wl2 W a b f * wl2 W a b f1) := by
    rw [intervalIntegral.integral_const_mul]
    have h3 : |∫ z in x..b, W z * (f z * f1 z)| ≤ ∫ z in x..b, W z * |f z * f1 z| := by
      refine (intervalIntegral.abs_integral_le_integral_abs hx.2).trans (le_of_eq ?_)
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le hx.2] at hz
      simp only [abs_mul, abs_of_nonneg (hW0 z (hs hz))]
    have h4 := integral_W_abs_mul_le_sub hx.1 hx.2 le_rfl hW0 cW hf hf1
    have h5 := neg_le_abs (∫ z in x..b, W z * (f z * f1 z))
    linarith
  linarith

/-- **Right-end Sobolev sup** with `K ≥ 1/W(x)` (written `1 ≤ K W(x)`): `f(x)² ≤ K(Ψ‖f‖²_W + 2‖f‖_W‖f′‖_W)`
(`ei:42`, `supv₂² = V₂K_W(Ψ_{1W}V₂ + 2V₃)` with `f = v″`). -/
theorem sq_le_right_K {W P1 f f1 : ℝ → ℝ} {a b x Ψ K : ℝ} (hW : WJet1 a b W P1) (hf : ContinuousOn f (Icc a b))
    (hf1 : ContinuousOn f1 (Icc a b)) (df : ∀ z ∈ Ioo a b, HasDerivAt f (f1 z) z) (hfb : f b = 0)
    (hΨ : 0 ≤ Ψ) (hP1 : ∀ z ∈ Icc a b, P1 z ≤ Ψ) (hx : x ∈ Icc a b) (hK : 1 ≤ K * W x) :
    f x ^ 2 ≤ K * (Ψ * wl2 W a b f ^ 2 + 2 * (wl2 W a b f * wl2 W a b f1)) := by
  have h := sq_le_right hW hf hf1 df hfb hΨ hP1 hx
  have hWx := hW.pos x hx
  have hK0 : 0 ≤ K := by
    by_contra hneg; have := lt_of_not_ge hneg; nlinarith
  calc f x ^ 2 ≤ (K * W x) * f x ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hK
    _ = K * (W x * f x ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hK0

/-- `|f(x)| ≤ (K(Ψ‖f‖² + 2‖f‖‖f′‖))^{1/2}` (the form of the derived sups in `rhs_iv.py`, `gm(·,·)`). -/
theorem abs_le_right_K {W P1 f f1 : ℝ → ℝ} {a b x Ψ K : ℝ} (hW : WJet1 a b W P1) (hf : ContinuousOn f (Icc a b))
    (hf1 : ContinuousOn f1 (Icc a b)) (df : ∀ z ∈ Ioo a b, HasDerivAt f (f1 z) z) (hfb : f b = 0)
    (hΨ : 0 ≤ Ψ) (hP1 : ∀ z ∈ Icc a b, P1 z ≤ Ψ) (hx : x ∈ Icc a b) (hK : 1 ≤ K * W x) :
    |f x| ≤ √(K * (Ψ * wl2 W a b f ^ 2 + 2 * (wl2 W a b f * wl2 W a b f1))) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_le_right_K hW hf hf1 df hfb hΨ hP1 hx hK)

/-! ### Left-end Sobolev sup with `ψ′ ≥ 0` (`K_{W,IR}`) -/

/-- **Left-end Sobolev bound** (`ei:133`): `f(a) = 0`, `P₁ ≥ 0` on `[a, b]`, `x ∈ [a, b]`:
`W(x) f(x)² ≤ 2‖f‖_W‖f′‖_W` (norms on `[a, b]`). -/
theorem sq_le_left {W P1 f f1 : ℝ → ℝ} {a b x : ℝ} (hW : WJet1 a b W P1) (hf : ContinuousOn f (Icc a b))
    (hf1 : ContinuousOn f1 (Icc a b)) (df : ∀ z ∈ Ioo a b, HasDerivAt f (f1 z) z) (hfa : f a = 0)
    (hP1 : ∀ z ∈ Icc a b, 0 ≤ P1 z) (hx : x ∈ Icc a b) :
    W x * f x ^ 2 ≤ 2 * (wl2 W a b f * wl2 W a b f1) := by
  have hW0 : ∀ z ∈ Icc a b, 0 ≤ W z := fun z hz => (hW.pos z hz).le
  have hs : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  have cW := hW.cW; have cP := hW.cP1
  have hE := W_sq_sub_eq_integral hW hf hf1 df le_rfl hx.1 hx.2
  rw [hfa] at hE
  have i1 : IntervalIntegrable (fun z => W z * P1 z * f z ^ 2) volume a x :=
    ContinuousOn.intervalIntegrable_of_Icc hx.1 ((by fun_prop : ContinuousOn (fun z => W z * P1 z * f z ^ 2)
      (Icc a b)).mono hs)
  have i2 : IntervalIntegrable (fun z => 2 * (W z * (f z * f1 z))) volume a x :=
    ContinuousOn.intervalIntegrable_of_Icc hx.1 ((by fun_prop : ContinuousOn (fun z => 2 * (W z * (f z * f1 z)))
      (Icc a b)).mono hs)
  rw [intervalIntegral.integral_sub i2 i1] at hE
  have e1 : 0 ≤ ∫ z in a..x, W z * P1 z * f z ^ 2 :=
    intervalIntegral.integral_nonneg hx.1 fun z hz =>
      mul_nonneg (mul_nonneg (hW0 z (hs hz)) (hP1 z (hs hz))) (sq_nonneg _)
  have e2 : (∫ z in a..x, 2 * (W z * (f z * f1 z))) ≤ 2 * (wl2 W a b f * wl2 W a b f1) := by
    rw [intervalIntegral.integral_const_mul]
    have h3 : |∫ z in a..x, W z * (f z * f1 z)| ≤ ∫ z in a..x, W z * |f z * f1 z| := by
      refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans (le_of_eq ?_)
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le hx.1] at hz
      simp only [abs_mul, abs_of_nonneg (hW0 z (hs hz))]
    have h4 := integral_W_abs_mul_le_sub le_rfl hx.1 hx.2 hW0 cW hf hf1
    have h5 := le_abs_self (∫ z in a..x, W z * (f z * f1 z))
    linarith
  have : W x * f x ^ 2 = W x * f x ^ 2 - W a * 0 ^ 2 := by ring
  linarith

/-- **Left-end Sobolev sup** with `K ≥ 1/W(x)` (`ei:42`, `S_{1z}`, `S_{2z}`: `sup_IR|f|² ≤ 2K_{W,IR}‖f‖_W‖f′‖_W`,
`K_{W,IR} = 1/W(16.25)` = key `KWIR`). -/
theorem sq_le_left_K {W P1 f f1 : ℝ → ℝ} {a b x K : ℝ} (hW : WJet1 a b W P1) (hf : ContinuousOn f (Icc a b))
    (hf1 : ContinuousOn f1 (Icc a b)) (df : ∀ z ∈ Ioo a b, HasDerivAt f (f1 z) z) (hfa : f a = 0)
    (hP1 : ∀ z ∈ Icc a b, 0 ≤ P1 z) (hx : x ∈ Icc a b) (hK : 1 ≤ K * W x) :
    f x ^ 2 ≤ 2 * K * (wl2 W a b f * wl2 W a b f1) := by
  have h := sq_le_left hW hf hf1 df hfa hP1 hx
  have hWx := hW.pos x hx
  have hK0 : 0 ≤ K := by
    by_contra hneg; have := lt_of_not_ge hneg; nlinarith
  calc f x ^ 2 ≤ (K * W x) * f x ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hK
    _ = K * (W x * f x ^ 2) := by ring
    _ ≤ K * (2 * (wl2 W a b f * wl2 W a b f1)) := mul_le_mul_of_nonneg_left h hK0
    _ = 2 * K * (wl2 W a b f * wl2 W a b f1) := by ring

/-- `|f(x)| ≤ (2K‖f‖_W‖f′‖_W)^{1/2}` (`rhs_iv.py:135`, `gm(V1, twoKWIR·V2)`). -/
theorem abs_le_left_K {W P1 f f1 : ℝ → ℝ} {a b x K : ℝ} (hW : WJet1 a b W P1) (hf : ContinuousOn f (Icc a b))
    (hf1 : ContinuousOn f1 (Icc a b)) (df : ∀ z ∈ Ioo a b, HasDerivAt f (f1 z) z) (hfa : f a = 0)
    (hP1 : ∀ z ∈ Icc a b, 0 ≤ P1 z) (hx : x ∈ Icc a b) (hK : 1 ≤ K * W x) :
    |f x| ≤ √(2 * K * (wl2 W a b f * wl2 W a b f1)) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_le_left_K hW hf hf1 df hfa hP1 hx hK)

/-! ### Hardy bounds (`Φ`, `h_f`, `H_f`) -/

/-- **The Hardy function** `Φ(x) = ∫_{x₀}^x 1/W` (`c4_hardy.py`: `Phi(x) = int_16.25^x 1/W`). -/
def hardyPhi (W : ℝ → ℝ) (x0 x : ℝ) : ℝ := ∫ t in x0..x, 1 / W t

theorem hardyPhi_nonneg {W : ℝ → ℝ} {x0 x : ℝ} (hx : x0 ≤ x) (hW : ∀ t ∈ Icc x0 x, 0 < W t) :
    0 ≤ hardyPhi W x0 x :=
  intervalIntegral.integral_nonneg hx fun t ht => (one_div_pos.mpr (hW t ht)).le

theorem continuousOn_hardyPhi {W : ℝ → ℝ} {x0 x1 : ℝ} (hx : x0 ≤ x1) (hW : ∀ t ∈ Icc x0 x1, 0 < W t)
    (hWc : ContinuousOn W (Icc x0 x1)) : ContinuousOn (hardyPhi W x0) (Icc x0 x1) := by
  have hi : ContinuousOn (fun t => 1 / W t) (Icc x0 x1) :=
    continuousOn_const.div hWc fun t ht => (hW t ht).ne'
  have := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
    (hi.intervalIntegrable_of_Icc hx) (left_mem_uIcc (a := x0) (b := x1))
  rwa [uIcc_of_le hx] at this

/-- **Hardy, pointwise** (`ei:133`): `w′ = g` on `[x₀, b]`, `W > 0`: for `x ∈ [x₀, b]`,
`|w(x)| ≤ |w(x₀)| + Φ(x)^{1/2}‖g‖_{W,[x₀,b]}` with `Φ(x) = ∫_{x₀}^x 1/W`. -/
theorem abs_le_hardy {W w g : ℝ → ℝ} {x0 b x : ℝ} (hW : ∀ t ∈ Icc x0 b, 0 < W t) (hWc : ContinuousOn W (Icc x0 b))
    (hw : ContinuousOn w (Icc x0 b)) (hg : ContinuousOn g (Icc x0 b))
    (dw : ∀ t ∈ Ioo x0 b, HasDerivAt w (g t) t) (hx : x ∈ Icc x0 b) :
    |w x| ≤ |w x0| + √(hardyPhi W x0 x) * wl2 W x0 b g := by
  have hs : Icc x0 x ⊆ Icc x0 b := Icc_subset_Icc le_rfl hx.2
  have hW0 : ∀ t ∈ Icc x0 b, 0 ≤ W t := fun t ht => (hW t ht).le
  have hinv : ContinuousOn (fun t => 1 / W t) (Icc x0 b) :=
    continuousOn_const.div hWc fun t ht => (hW t ht).ne'
  have hFTC : ∫ t in x0..x, g t = w x - w x0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hw.mono hs)
      (fun t ht => dw t ⟨ht.1, ht.2.trans_le hx.2⟩) ((hg.mono hs).intervalIntegrable_of_Icc hx.1)
  -- `|∫ g| ≤ ∫ W |(1/W) g| ≤ ‖1/W‖_W ‖g‖_W`
  have h1 : |∫ t in x0..x, g t| ≤ ∫ t in x0..x, W t * |1 / W t * g t| := by
    refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx.1] at ht
    have hWt := hW t (hs ht)
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hWt)]; field_simp
  have h2 : ∫ t in x0..x, W t * |1 / W t * g t| ≤ wl2 W x0 x (fun t => 1 / W t) * wl2 W x0 x g :=
    integral_W_abs_mul_le hx.1 (fun t ht => hW0 t (hs ht)) (hWc.mono hs) (hinv.mono hs) (hg.mono hs)
  have h3 : wl2 W x0 x (fun t => 1 / W t) = √(hardyPhi W x0 x) := by
    unfold wl2 hardyPhi
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx.1] at ht
    have hWt := (hW t (hs ht)).ne'
    field_simp
  have h4 : wl2 W x0 x g ≤ wl2 W x0 b g :=
    wl2_mono_interval le_rfl hx.1 hx.2 hW0 (ii_W_sq_of_continuousOn (hx.1.trans hx.2) hWc hg)
  have h5 : |w x - w x0| ≤ √(hardyPhi W x0 x) * wl2 W x0 b g := by
    rw [← hFTC, ← h3]
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h4 (wl2_nonneg _ _ _ _)))
  calc |w x| = |(w x - w x0) + w x0| := by ring_nf
    _ ≤ |w x - w x0| + |w x0| := abs_add_le _ _
    _ ≤ |w x0| + √(hardyPhi W x0 x) * wl2 W x0 b g := by linarith

/-- **Hardy, integrated** (`ei:133`, `‖1_{Z}A₀w‖_W ≤ h_{A0}|w(x₀)| + H_{A0}V₀`; `HD[*]` keys of `c4_hardy.py`).
On `Z = [x₀, x₁]`: `w′ = g`, `W > 0`, a coefficient bound `|F| ≤ A|w|` with `A ≥ 0` and `W A²` integrable, and the
two certified integrals `∫_Z W A² ≤ h²`, `∫_Z W A² Φ ≤ H²`. Then `‖F‖_{W,Z} ≤ h|w(x₀)| + H‖g‖_{W,Z}`. -/
theorem wl2_le_hardy {W w g A F : ℝ → ℝ} {x0 x1 h H : ℝ} (hx : x0 ≤ x1) (hW : ∀ t ∈ Icc x0 x1, 0 < W t)
    (hWc : ContinuousOn W (Icc x0 x1)) (hw : ContinuousOn w (Icc x0 x1)) (hg : ContinuousOn g (Icc x0 x1))
    (dw : ∀ t ∈ Ioo x0 x1, HasDerivAt w (g t) t)
    (hA0 : ∀ t ∈ Icc x0 x1, 0 ≤ A t) (hFA : ∀ t ∈ Icc x0 x1, |F t| ≤ A t * |w t|)
    (iA : IntervalIntegrable (fun t => W t * A t ^ 2) volume x0 x1)
    (iF : IntervalIntegrable (fun t => W t * F t ^ 2) volume x0 x1)
    (hh0 : 0 ≤ h) (hH0 : 0 ≤ H)
    (hh : ∫ t in x0..x1, W t * A t ^ 2 ≤ h ^ 2)
    (hH : ∫ t in x0..x1, W t * A t ^ 2 * hardyPhi W x0 t ≤ H ^ 2) :
    wl2 W x0 x1 F ≤ h * |w x0| + H * wl2 W x0 x1 g := by
  set V := wl2 W x0 x1 g
  set c := |w x0|
  have hW0 : ∀ t ∈ Icc x0 x1, 0 ≤ W t := fun t ht => (hW t ht).le
  have cΦ := continuousOn_hardyPhi hx hW hWc
  have cS : ContinuousOn (fun t => √(hardyPhi W x0 t)) (Icc x0 x1) := cΦ.sqrt
  have uI : uIcc x0 x1 = Icc x0 x1 := uIcc_of_le hx
  -- the two pieces `G₁ = A c`, `G₂ = A √Φ V`
  set G1 : ℝ → ℝ := fun t => A t * c
  set G2 : ℝ → ℝ := fun t => A t * (√(hardyPhi W x0 t) * V)
  have i1 : IntervalIntegrable (fun t => W t * G1 t ^ 2) volume x0 x1 := by
    have := iA.const_mul (c ^ 2)
    convert this using 1; funext t; simp only [G1]; ring
  have i2 : IntervalIntegrable (fun t => W t * G2 t ^ 2) volume x0 x1 := by
    have := iA.mul_continuousOn (g := fun t => (√(hardyPhi W x0 t) * V) ^ 2) (by rw [uI]; fun_prop)
    convert this using 1; funext t; simp only [G2]; ring
  have i12 : IntervalIntegrable (fun t => W t * G1 t * G2 t) volume x0 x1 := by
    have := iA.mul_continuousOn (g := fun t => c * (√(hardyPhi W x0 t) * V)) (by rw [uI]; fun_prop)
    convert this using 1; funext t; simp only [G1, G2]; ring
  have iS : IntervalIntegrable (fun t => W t * (G1 t + G2 t) ^ 2) volume x0 x1 := by
    have := (i1.add (i12.const_mul 2)).add i2
    convert this using 1; funext t; ring
  -- pointwise: `|F| ≤ A(c + √Φ V) = G₁ + G₂`
  have hpt : ∀ t ∈ Icc x0 x1, |F t| ≤ |G1 t + G2 t| := by
    intro t ht
    have hH := abs_le_hardy hW hWc hw hg dw ht
    have hA := hA0 t ht
    have hpos : 0 ≤ G1 t + G2 t := by
      simp only [G1, G2]
      have : 0 ≤ √(hardyPhi W x0 t) * V := mul_nonneg (Real.sqrt_nonneg _) (wl2_nonneg _ _ _ _)
      have : 0 ≤ c := abs_nonneg _
      positivity
    rw [abs_of_nonneg hpos]
    calc |F t| ≤ A t * |w t| := hFA t ht
      _ ≤ A t * (c + √(hardyPhi W x0 t) * V) := mul_le_mul_of_nonneg_left hH hA
      _ = G1 t + G2 t := by simp only [G1, G2]; ring
  have hG1 : wl2 W x0 x1 G1 ≤ h * c := by
    refine wl2_le_of_sq_le (mul_nonneg hh0 (abs_nonneg _)) ?_
    calc (∫ t in x0..x1, W t * G1 t ^ 2) = c ^ 2 * ∫ t in x0..x1, W t * A t ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; simp only [G1]; ring
      _ ≤ c ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = (h * c) ^ 2 := by ring
  have hG2 : wl2 W x0 x1 G2 ≤ H * V := by
    refine wl2_le_of_sq_le (mul_nonneg hH0 (wl2_nonneg _ _ _ _)) ?_
    have iAΦ : IntervalIntegrable (fun t => W t * A t ^ 2 * hardyPhi W x0 t) volume x0 x1 :=
      iA.mul_continuousOn (by rw [uI]; exact cΦ)
    calc (∫ t in x0..x1, W t * G2 t ^ 2) ≤ ∫ t in x0..x1, V ^ 2 * (W t * A t ^ 2 * hardyPhi W x0 t) := by
          refine intervalIntegral.integral_mono_on hx i2 (iAΦ.const_mul _) fun t ht => le_of_eq ?_
          have hΦ := hardyPhi_nonneg ht.1 fun s hs => hW s ⟨hs.1, hs.2.trans ht.2⟩
          simp only [G2]
          rw [mul_pow, mul_pow, Real.sq_sqrt hΦ]; ring
      _ = V ^ 2 * ∫ t in x0..x1, W t * A t ^ 2 * hardyPhi W x0 t := intervalIntegral.integral_const_mul _ _
      _ ≤ V ^ 2 * H ^ 2 := mul_le_mul_of_nonneg_left hH (sq_nonneg _)
      _ = (H * V) ^ 2 := by ring
  calc wl2 W x0 x1 F ≤ wl2 W x0 x1 (fun t => G1 t + G2 t) := wl2_le_of_abs_le hx hW0 hpt iF iS
    _ ≤ wl2 W x0 x1 G1 + wl2 W x0 x1 G2 := wl2_add_le hx hW0 i1 i2 i12
    _ ≤ h * c + H * V := add_le_add hG1 hG2

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Toolkit.sq_le_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sq_le_right
/-- info: 'CWFlow.Hairclip.Toolkit.abs_le_right_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_le_right_K
/-- info: 'CWFlow.Hairclip.Toolkit.sq_le_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sq_le_left
/-- info: 'CWFlow.Hairclip.Toolkit.abs_le_left_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_le_left_K
/-- info: 'CWFlow.Hairclip.Toolkit.abs_le_hardy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_le_hardy
/-- info: 'CWFlow.Hairclip.Toolkit.wl2_le_hardy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wl2_le_hardy

end CWFlow.Hairclip.Toolkit
