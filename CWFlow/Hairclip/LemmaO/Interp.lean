import CWFlow.Hairclip.LemmaO.E3Ibp

/-!
# Lemma O: interpolation at a fixed time (WP-4)

`writeup/lemmaO/lemmaO.tex`, proof of Theorem 1 (l.141–152) in the cylinder form of `lemmaO_v2.tex` (l.21–24 and
the second alternatives via (S′), l.37–43). At one time `t > 0`, with `g_j = h_j(t) − h_j(0)` on `[-X, X]`:

* `X₁² ≤ E₁ ≤ Λ₁t`, `X₃² ≤ E₃ ≤ C_* t` (`ζ_E = 1` on `|x| ≤ r_E = 1 + 2w`);
* (Y₂): `Y₂ = ‖ζ_q g₂‖ ≤ 2Z_qX₁ + √(X₁X₃) ≤ Y_c√t` (WP-1's general (Y), `l2_mul_le_ibp`, with `(ζ_q, g₁, g₂, g₃)`
  on `[-r_E, r_E]`, plus `‖ζ_q²g₃‖ ≤ X₃`);
* `g_x` pointwise: (S) for `ζ_q g₁` (first alternative) and (S′) on `J = [-1-w, 1+w]` (second alternative);
* `g_xx` pointwise: (S) for `ζ_p g₂` on `J` (first alternative) and (S′) on `J` (second alternative);
* `∫_{-1}^{1} g₃² ≤ E₃ ≤ C_* t`.

All abstract in `g₁, g₂, g₃` (a `C1On` chain on `[-X, X]`); `interp_core` is the result.
How it is applied (R1 item 2.3): at every `t` of a closed interval `[0, t₁]`; `C₁, C₂, C₃` do not depend on `t₁`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.LemmaO

namespace Interp

variable {α β a b : ℝ}

/-- Restriction of a `C1On` pair to a sub-interval. -/
theorem c1On_restrict {u u' : ℝ → ℝ} (h : C1On α β u u') (ha : α ≤ a) (hb : b ≤ β) : C1On a b u u' :=
  ⟨h.cont.mono (Icc_subset_Icc ha hb), fun x hx => h.hasDeriv x ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩,
    h.cont'.mono (Icc_subset_Icc ha hb)⟩

/-- `‖u‖_{L²(a,b)} ≤ ‖u‖_{L²(α,β)}` for `[a, b] ⊂ [α, β]`. -/
theorem l2_mono_interval {u : ℝ → ℝ} (hu : ContinuousOn u (Icc α β)) (ha : α ≤ a) (hab : a ≤ b) (hb : b ≤ β) :
    l2 a b u ≤ l2 α β u := by
  unfold l2
  apply Real.sqrt_le_sqrt
  exact intervalIntegral.integral_mono_interval ha hab hb (Filter.Eventually.of_forall fun z => sq_nonneg (u z))
    ((hu.pow 2).intervalIntegrable_of_Icc (ha.trans (hab.trans hb)))

/-- `l2` depends only on the values on `[a, b]`. -/
theorem l2_congr {u v : ℝ → ℝ} (hab : a ≤ b) (h : ∀ x ∈ Icc a b, u x = v x) : l2 a b u = l2 a b v := by
  unfold l2
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  simp only [h x hx]

/-- A weighted energy on `[-X, X]` with weight `φ ≥ 0`, `φ = 1` on `[a, b]`, dominates `∫_a^b g²`. -/
theorem integral_sq_le_weighted {X : ℝ} {φ g : ℝ → ℝ} (ha : -X ≤ a) (hab : a ≤ b) (hb : b ≤ X)
    (hφ : ContinuousOn φ (Icc (-X) X)) (hg : ContinuousOn g (Icc (-X) X)) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφ1 : ∀ x ∈ Icc a b, φ x = 1) : ∫ x in a..b, g x ^ 2 ≤ ∫ x in (-X)..X, φ x * g x ^ 2 := by
  have e : ∫ x in a..b, g x ^ 2 = ∫ x in a..b, φ x * g x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    simp only [hφ1 x hx, one_mul]
  rw [e]
  exact intervalIntegral.integral_mono_interval ha hab hb
    (Filter.Eventually.of_forall fun z => mul_nonneg (hφ0 z) (sq_nonneg (g z)))
    ((hφ.mul (hg.pow 2)).intervalIntegrable_of_Icc (ha.trans (hab.trans hb)))

/-- `y² ≤ A s²`, `y² ≤ B s²`, `s ≥ 0` ⟹ `|y| ≤ √(min A B) · s`. -/
theorem abs_le_of_sq_le_min {y A B s : ℝ} (hs : 0 ≤ s) (hA : y ^ 2 ≤ A * s ^ 2) (hB : y ^ 2 ≤ B * s ^ 2) :
    |y| ≤ √(min A B) * s := by
  have h : y ^ 2 ≤ min A B * s ^ 2 := by
    rw [min_mul_of_nonneg _ _ (sq_nonneg s)]; exact le_min hA hB
  calc |y| = √(y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
    _ ≤ √(min A B * s ^ 2) := Real.sqrt_le_sqrt h
    _ = √(min A B) * s := by rw [Real.sqrt_mul' _ (sq_nonneg s), Real.sqrt_sq hs]

/-- `l2 a b (ζ f) ≤ l2 a b f` for `0 ≤ ζ ≤ 1` (a cutoff). -/
theorem l2_cutoff_mul_le {ρ wd : ℝ} (hρ : 0 < ρ) (hw : 0 < wd) (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : l2 a b (fun x => cutoff ρ wd x * f x) ≤ l2 a b f :=
  l2_mul_le hab (contDiff_cutoff hρ hw).continuous.continuousOn hf fun x _ => by
    rw [abs_of_nonneg (cutoff_nonneg x)]; exact cutoff_le_one x

/-- (S) for `ζ u`, `ζ = ζ_{ρ,ω}` vanishing at `±r`, at a point where `ζ = 1`:
`u(x)² ≤ ‖u‖ (S₁/ω ‖u‖ + ‖ζ u′‖)` on `[-r, r]`. -/
theorem sq_le_cutoff {r ρ wd : ℝ} (hr : -r ≤ r) (hρ : 0 < ρ) (hw : 0 < wd) {u v : ℝ → ℝ}
    (hu : C1On (-r) r u v) (h0 : ∀ y, r ≤ |y| → cutoff ρ wd y = 0) {x : ℝ} (hx : x ∈ Icc (-r) r)
    (h1 : cutoff ρ wd x = 1) :
    u x ^ 2 ≤ l2 (-r) r u * (S1 / wd * l2 (-r) r u + l2 (-r) r (fun y => cutoff ρ wd y * v y)) := by
  have r0 : 0 ≤ r := by linarith
  have hS := sq_le_l2_mul_l2 hr ((c1On_cutoff hρ hw).mul hu)
    (by simp only [h0 (-r) (by rw [abs_neg, abs_of_nonneg r0]), zero_mul])
    (by simp only [h0 r (by rw [abs_of_nonneg r0]), zero_mul]) hx
  simp only [h1, one_mul] at hS
  have cc := (contDiff_cutoff hρ hw).continuous.continuousOn (s := Icc (-r) r)
  have cc1 := (continuous_cutoff1 hρ hw).continuousOn (s := Icc (-r) r)
  have hu1 : l2 (-r) r (fun y => cutoff ρ wd y * u y) ≤ l2 (-r) r u := l2_cutoff_mul_le hρ hw hr hu.cont
  have hu2 : l2 (-r) r (fun y => cutoff1 ρ wd y * u y + cutoff ρ wd y * v y) ≤
      S1 / wd * l2 (-r) r u + l2 (-r) r (fun y => cutoff ρ wd y * v y) := by
    refine (l2_add_le hr (cc1.mul hu.cont) (cc.mul hu.cont')).trans (add_le_add ?_ le_rfl)
    refine l2_le_of_abs_le (f := fun y => cutoff1 ρ wd y * u y) hr (by unfold S1; positivity)
      (cc1.mul hu.cont) hu.cont fun y _ => ?_
    show |cutoff1 ρ wd y * u y| ≤ S1 / wd * |u y|
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_cutoff1_le hw y) (abs_nonneg _)
  exact hS.trans (mul_le_mul hu1 hu2 (l2_nonneg _) (l2_nonneg _))

/-- (Y₂) on `[-r, r]`: `‖ζ g₂‖ ≤ 2(S₁/ω)‖g₁‖ + √(‖g₁‖‖g₃‖)` for `ζ = ζ_{ρ,ω}` vanishing at `±r`. -/
theorem y2_bound {r ρ wd : ℝ} (hr : -r ≤ r) (hρ : 0 < ρ) (hw : 0 < wd) {g1 g2 g3 : ℝ → ℝ}
    (h12 : C1On (-r) r g1 g2) (h23 : C1On (-r) r g2 g3) (h0 : ∀ y, r ≤ |y| → cutoff ρ wd y = 0) :
    l2 (-r) r (fun x => cutoff ρ wd x * g2 x) ≤
      2 * (S1 / wd) * l2 (-r) r g1 + √(l2 (-r) r g1 * l2 (-r) r g3) := by
  have r0 : 0 ≤ r := by linarith
  have hY := l2_mul_le_ibp hr (c1On_cutoff hρ hw) h12 h23 (h0 (-r) (by rw [abs_neg, abs_of_nonneg r0]))
    (h0 r (by rw [abs_of_nonneg r0])) (fun x _ => abs_cutoff1_le hw x)
  have hw3 : l2 (-r) r (fun x => cutoff ρ wd x ^ 2 * g3 x) ≤ l2 (-r) r g3 :=
    l2_mul_le hr ((contDiff_cutoff hρ hw).continuous.continuousOn.pow 2) h23.cont' fun x _ => by
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (cutoff_nonneg x) (cutoff_le_one x)
  exact hY.trans (add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hw3 (l2_nonneg _))))

/-- (S′) with bounds: `‖u‖ ≤ A`, `‖u′‖ ≤ B` on `[-a, a]` ⟹ `u(x)² ≤ (2a)⁻¹A² + 2AB`. -/
theorem sq_le_avg_bound {a A B : ℝ} (ha : 0 < a) {u v : ℝ → ℝ} (hu : C1On (-a) a u v) {x : ℝ}
    (hx : x ∈ Icc (-a) a) (hA : l2 (-a) a u ≤ A) (hB : l2 (-a) a v ≤ B) :
    u x ^ 2 ≤ (a - -a)⁻¹ * A ^ 2 + 2 * A * B := by
  have hS := sq_le_avg (by linarith) hu hx
  have hi : 0 ≤ (a - -a)⁻¹ := inv_nonneg.2 (by linarith)
  have hA0 := (l2_nonneg u).trans hA
  have p1 : l2 (-a) a u ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (l2_nonneg _) hA 2
  have p2 : l2 (-a) a u * l2 (-a) a v ≤ A * B := mul_le_mul hA hB (l2_nonneg _) hA0
  nlinarith [mul_le_mul_of_nonneg_left p1 hi]

end Interp

open Interp

/-- **Interpolation step of Theorem O at a fixed time** (`lemmaO.tex` l.141–152; `lemmaO_v2.tex` l.21–24, l.37–43).
For a `C1On` chain `g₁ → g₂ → g₃` on `[-X, X]` with `E₁ = ∫ ζ_E²g₁² ≤ Λ₁t` and `E₃ = ∫ ζ_E⁴g₃² ≤ C_s t`, `t > 0`:
`|g₁| ≤ C₁√t`, `|g₂| ≤ C₂√t` on `[-1, 1]` and `∫_{-1}^{1} g₃² ≤ C₃ t`. -/
theorem interp_core (P : Params) (hA : P.Admissible) {Cs t : ℝ} (ht : 0 < t) {g1 g2 g3 : ℝ → ℝ}
    (h12 : C1On (-P.X) P.X g1 g2) (h23 : C1On (-P.X) P.X g2 g3)
    (hE1 : ∫ x in (-P.X)..P.X, zetaE P.X P.w x ^ 2 * g1 x ^ 2 ≤ P.Lam1 * t)
    (hE3 : ∫ x in (-P.X)..P.X, zetaE P.X P.w x ^ 4 * g3 x ^ 2 ≤ Cs * t) :
    (∀ x ∈ Icc (-1 : ℝ) 1, |g1 x| ≤ P.C1 Cs * √t ∧ |g2 x| ≤ P.C2 Cs * √t) ∧
      ∫ x in (-1 : ℝ)..1, g3 x ^ 2 ≤ P.C3 Cs * t := by
  obtain ⟨hX1, hw, hw2, -⟩ := hA
  have hXX : -P.X ≤ P.X := by linarith
  have hρE : 0 < 1 + 2 * P.w := by linarith
  have hWE : 0 < wE P.X P.w := by unfold wE; linarith
  have hρq : 0 < 1 + P.w := by linarith
  have hEE : -(1 + 2 * P.w) ≤ 1 + 2 * P.w := by linarith
  have c1 := h12.cont; have c3 := h23.cont'
  have cE : ContinuousOn (zetaE P.X P.w) (Icc (-P.X) P.X) := (contDiff_cutoff hρE hWE).continuous.continuousOn
  -- `s = √t`
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ t = s ^ 2 := ⟨√t, Real.sqrt_pos.2 ht, (Real.sq_sqrt ht.le).symm⟩
  rw [Real.sqrt_sq hs.le]
  have hΛ : 0 ≤ P.Lam1 := by
    have h0 : 0 ≤ ∫ x in (-P.X)..P.X, zetaE P.X P.w x ^ 2 * g1 x ^ 2 :=
      intervalIntegral.integral_nonneg hXX fun x _ => by positivity
    by_contra hneg; push Not at hneg; nlinarith [mul_pos hs hs]
  have hCs : 0 ≤ Cs := by
    have h0 : 0 ≤ ∫ x in (-P.X)..P.X, zetaE P.X P.w x ^ 4 * g3 x ^ 2 :=
      intervalIntegral.integral_nonneg hXX fun x _ => by positivity
    by_contra hneg; push Not at hneg; nlinarith [mul_pos hs hs]
  have hZq : 0 ≤ P.Zq := by unfold Params.Zq S1; positivity
  -- `X₁, X₃` on `[-r_E, r_E]`
  have hX1 : l2 (-(1 + 2 * P.w)) (1 + 2 * P.w) g1 ≤ √P.Lam1 * s := by
    have h := integral_sq_le_weighted (φ := fun x => zetaE P.X P.w x ^ 2) (by linarith) hEE (by linarith) (cE.pow 2) c1 (fun x => sq_nonneg _)
      (fun x hx => by rw [zetaE_eq_one hw2 (abs_le.2 ⟨hx.1, hx.2⟩), one_pow])
    calc l2 (-(1 + 2 * P.w)) (1 + 2 * P.w) g1 ≤ √(P.Lam1 * s ^ 2) := Real.sqrt_le_sqrt (h.trans hE1)
      _ = √P.Lam1 * s := by rw [Real.sqrt_mul hΛ, Real.sqrt_sq hs.le]
  have hX3 : l2 (-(1 + 2 * P.w)) (1 + 2 * P.w) g3 ≤ √Cs * s := by
    have h := integral_sq_le_weighted (φ := fun x => zetaE P.X P.w x ^ 4) (by linarith) hEE (by linarith) (cE.pow 4) c3 (fun x => by positivity)
      (fun x hx => by rw [zetaE_eq_one hw2 (abs_le.2 ⟨hx.1, hx.2⟩), one_pow])
    calc l2 (-(1 + 2 * P.w)) (1 + 2 * P.w) g3 ≤ √(Cs * s ^ 2) := Real.sqrt_le_sqrt (h.trans hE3)
      _ = √Cs * s := by rw [Real.sqrt_mul hCs, Real.sqrt_sq hs.le]
  have r12 := c1On_restrict h12 (by linarith : -P.X ≤ -(1 + 2 * P.w)) (by linarith : 1 + 2 * P.w ≤ P.X)
  have r23 := c1On_restrict h23 (by linarith : -P.X ≤ -(1 + 2 * P.w)) (by linarith : 1 + 2 * P.w ≤ P.X)
  have j12 := c1On_restrict h12 (by linarith : -P.X ≤ -(1 + P.w)) (by linarith : 1 + P.w ≤ P.X)
  have j23 := c1On_restrict h23 (by linarith : -P.X ≤ -(1 + P.w)) (by linarith : 1 + P.w ≤ P.X)
  have hq0 : ∀ y, 1 + 2 * P.w ≤ |y| → cutoff (1 + P.w) P.w y = 0 := fun y hy =>
    cutoff_eq_zero hw (by linarith)
  have hp0 : ∀ y, 1 + P.w ≤ |y| → cutoff 1 P.w y = 0 := fun y hy => cutoff_eq_zero hw hy
  -- (Y₂)
  have hYc0 : 0 ≤ P.Yc Cs := by unfold Params.Yc; positivity
  have hY2 : l2 (-(1 + 2 * P.w)) (1 + 2 * P.w) (fun x => cutoff (1 + P.w) P.w x * g2 x) ≤ P.Yc Cs * s := by
    refine (y2_bound hEE hρq hw r12 r23 hq0).trans ?_
    have h1 : √(l2 (-(1 + 2 * P.w)) (1 + 2 * P.w) g1 * l2 (-(1 + 2 * P.w)) (1 + 2 * P.w) g3) ≤
        √(√(P.Lam1 * Cs)) * s := by
      calc _ ≤ √((√P.Lam1 * s) * (√Cs * s)) :=
            Real.sqrt_le_sqrt (mul_le_mul hX1 hX3 (l2_nonneg _) (by positivity))
        _ = √(√(P.Lam1 * Cs) * s ^ 2) := by rw [Real.sqrt_mul hΛ]; ring_nf
        _ = √(√(P.Lam1 * Cs)) * s := by rw [Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_sq hs.le]
    have h2 : 2 * (S1 / P.w) * l2 (-(1 + 2 * P.w)) (1 + 2 * P.w) g1 ≤ 2 * P.Zq * (√P.Lam1 * s) :=
      mul_le_mul_of_nonneg_left hX1 (by positivity)
    unfold Params.Yc; nlinarith
  -- on `J = [-(1+w), 1+w]`
  have hJ2 : l2 (-(1 + P.w)) (1 + P.w) g2 ≤ P.Yc Cs * s := by
    rw [l2_congr (by linarith) (u := g2) (v := fun x => cutoff (1 + P.w) P.w x * g2 x) fun x hx => by
      rw [cutoff_eq_one hw (abs_le.2 ⟨hx.1, hx.2⟩), one_mul]]
    exact (l2_mono_interval ((contDiff_cutoff hρq hw).continuous.continuousOn.mul r12.cont')
      (by linarith) (by linarith) (by linarith)).trans hY2
  have hJ1 : l2 (-(1 + P.w)) (1 + P.w) g1 ≤ √P.Lam1 * s :=
    (l2_mono_interval r12.cont (by linarith) (by linarith) (by linarith)).trans hX1
  have hJ3 : l2 (-(1 + P.w)) (1 + P.w) g3 ≤ √Cs * s :=
    (l2_mono_interval r23.cont' (by linarith) (by linarith) (by linarith)).trans hX3
  have hell : P.ell = 1 + P.w - -(1 + P.w) := by unfold Params.ell; ring
  have hsqΛ : √P.Lam1 ^ 2 = P.Lam1 := Real.sq_sqrt hΛ
  refine ⟨fun x hx => ?_, ?_⟩
  swap
  · exact (integral_sq_le_weighted (φ := fun x => zetaE P.X P.w x ^ 4) (by linarith) (by norm_num) (by linarith)
      (cE.pow 4) c3 (fun x => by positivity)
      (fun x hx => by rw [zetaE_eq_one hw2 (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]), one_pow])).trans hE3
  have hxJ : x ∈ Icc (-(1 + P.w)) (1 + P.w) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨?_, ?_⟩
  · have hxa : |x| ≤ 1 + P.w := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have alt1 : g1 x ^ 2 ≤ (√P.Lam1 * (P.Yc Cs + P.Zq * √P.Lam1)) * s ^ 2 := by
      have hS := sq_le_cutoff hEE hρq hw r12 hq0 ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (cutoff_eq_one hw hxa)
      calc g1 x ^ 2 ≤ _ := hS
        _ ≤ (√P.Lam1 * s) * (P.Zq * (√P.Lam1 * s) + P.Yc Cs * s) :=
            mul_le_mul hX1 (add_le_add (mul_le_mul_of_nonneg_left hX1 hZq) hY2)
              (add_nonneg (mul_nonneg hZq (l2_nonneg _)) (l2_nonneg _)) (by positivity)
        _ = _ := by ring
    have alt2 : g1 x ^ 2 ≤ (P.Lam1 / P.ell + 2 * √P.Lam1 * P.Yc Cs) * s ^ 2 := by
      have hS := sq_le_avg_bound (a := 1 + P.w) hρq j12 hxJ hJ1 hJ2
      rw [← hell] at hS
      calc g1 x ^ 2 ≤ _ := hS
        _ = _ := by rw [mul_pow, hsqΛ, div_eq_mul_inv]; ring
    exact abs_le_of_sq_le_min hs.le alt1 alt2
  · have hxa : |x| ≤ 1 := abs_le.2 ⟨hx.1, hx.2⟩
    have alt1 : g2 x ^ 2 ≤ (P.Yc Cs * (√Cs + P.Zq * P.Yc Cs)) * s ^ 2 := by
      have hS := sq_le_cutoff (by linarith) one_pos hw j23 hp0 ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (cutoff_eq_one hw hxa)
      have hp3 : l2 (-(1 + P.w)) (1 + P.w) (fun y => cutoff 1 P.w y * g3 y) ≤ √Cs * s :=
        (l2_cutoff_mul_le one_pos hw (by linarith) j23.cont').trans hJ3
      calc g2 x ^ 2 ≤ _ := hS
        _ ≤ (P.Yc Cs * s) * (P.Zq * (P.Yc Cs * s) + √Cs * s) :=
            mul_le_mul hJ2 (add_le_add (mul_le_mul_of_nonneg_left hJ2 hZq) hp3)
              (add_nonneg (mul_nonneg hZq (l2_nonneg _)) (l2_nonneg _)) (by positivity)
        _ = _ := by ring
    have alt2 : g2 x ^ 2 ≤ (P.Yc Cs ^ 2 / P.ell + 2 * P.Yc Cs * √Cs) * s ^ 2 := by
      have hS := sq_le_avg_bound (a := 1 + P.w) hρq j23 hxJ hJ2 hJ3
      rw [← hell] at hS
      calc g2 x ^ 2 ≤ _ := hS
        _ = _ := by rw [div_eq_mul_inv]; ring
    exact abs_le_of_sq_le_min hs.le alt1 alt2

end CWFlow.Hairclip.LemmaO
