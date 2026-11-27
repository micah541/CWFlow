import CWFlow.Hairclip.P3.Close
import CWFlow.Hairclip.P3.StepsAlg

/-!
# WP-27, Steps 4, 5, 6 of Proposition 1 on a rectangle (l.74–106)

For each step the inequality `∫ EIint_m ≤ −D_m + c_A(1 + An_2 + An_3) Y_m + c_B(1 + An_m + An_{m+1})` that
`close_step` consumes, with `c_A, c_B` explicit in the data (`Σ, K, E, M₁, M₂, α, β`; for Step 6 also `m`, `N = Σ|c|`
over `Q_m`, and a bound `C₀` for `An_n`, `n ≤ m − 1`). `v̄ = √(1 + Σ²)`, `L = (β − α)⁻¹ + v̄`.
-/

open Set Real Filter Topology MeasureTheory Finset
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

open CWFlow.Hairclip.LemmaO

/-- `∫(−f₀ + A f₁ + k₂ f₂ + k₃ f₃ + k₄ f₄ + k) = −∫f₀ + A∫f₁ + k₂∫f₂ + k₃∫f₃ + k₄∫f₄ + k(β − α)`. -/
theorem int_lin5 {α β : ℝ} (hαβ : α ≤ β) {f₀ f₁ f₂ f₃ f₄ : ℝ → ℝ} (h0 : ContinuousOn f₀ (Icc α β))
    (h1 : ContinuousOn f₁ (Icc α β)) (h2 : ContinuousOn f₂ (Icc α β)) (h3 : ContinuousOn f₃ (Icc α β))
    (h4 : ContinuousOn f₄ (Icc α β)) (A k₂ k₃ k₄ k : ℝ) :
    ∫ x in α..β, (-(f₀ x) + A * f₁ x + k₂ * f₂ x + k₃ * f₃ x + k₄ * f₄ x + k) =
      -(∫ x in α..β, f₀ x) + A * (∫ x in α..β, f₁ x) + k₂ * (∫ x in α..β, f₂ x) + k₃ * (∫ x in α..β, f₃ x) +
        k₄ * (∫ x in α..β, f₄ x) + k * (β - α) := by
  have i0 := h0.intervalIntegrable_of_Icc (μ := volume) hαβ
  have i1 := h1.intervalIntegrable_of_Icc (μ := volume) hαβ
  have i2 := h2.intervalIntegrable_of_Icc (μ := volume) hαβ
  have i3 := h3.intervalIntegrable_of_Icc (μ := volume) hαβ
  have i4 := h4.intervalIntegrable_of_Icc (μ := volume) hαβ
  have j0 : IntervalIntegrable (fun x => -(f₀ x)) volume α β := i0.neg
  have j1 : IntervalIntegrable (fun x => A * f₁ x) volume α β := i1.const_mul A
  have j2 : IntervalIntegrable (fun x => k₂ * f₂ x) volume α β := i2.const_mul k₂
  have j3 : IntervalIntegrable (fun x => k₃ * f₃ x) volume α β := i3.const_mul k₃
  have j4 : IntervalIntegrable (fun x => k₄ * f₄ x) volume α β := i4.const_mul k₄
  rw [intervalIntegral.integral_add (f := fun x => -(f₀ x) + A * f₁ x + k₂ * f₂ x + k₃ * f₃ x + k₄ * f₄ x)
      (g := fun _ => k) ((((j0.add j1).add j2).add j3).add j4) intervalIntegrable_const,
    intervalIntegral.integral_add (f := fun x => -(f₀ x) + A * f₁ x + k₂ * f₂ x + k₃ * f₃ x)
      (g := fun x => k₄ * f₄ x) (((j0.add j1).add j2).add j3) j4,
    intervalIntegral.integral_add (f := fun x => -(f₀ x) + A * f₁ x + k₂ * f₂ x)
      (g := fun x => k₃ * f₃ x) ((j0.add j1).add j2) j3,
    intervalIntegral.integral_add (f := fun x => -(f₀ x) + A * f₁ x) (g := fun x => k₂ * f₂ x) (j0.add j1) j2,
    intervalIntegral.integral_add (f := fun x => -(f₀ x)) (g := fun x => A * f₁ x) j0 j1,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul]
  ring


variable {t₁ a b Sg Kb E : ℝ} {h : ℝ × ℝ → ℝ}

theorem RCtx.V_le (C : RCtx t₁ a b Sg Kb E h) {q : ℝ × ℝ} (hq : q ∈ rect t₁ a b) : Vf t₁ a b h q ≤ vbar Sg :=
  Vf_le q (C.hP q hq)

/-- `φ_l² ≤ L An_l + v̄ An_{l+1}` on the window. -/
theorem RCtx.sob (C : RCtx t₁ a b Sg Kb E h) {α β : ℝ} (hα : a ≤ α) (hαβ : α < β) (hβ : β ≤ b) {t : ℝ}
    (ht : t ∈ Icc 0 t₁) (l : ℕ) {x : ℝ} (hx : x ∈ Icc α β) :
    Phi t₁ a b h l (t, x) ^ 2 ≤ Lw α β Sg * An t₁ a b h α β l t + vbar Sg * An t₁ a b h α β (l + 1) t := by
  have := sob_pt C.ht C.hab C.hh hα hαβ hβ (vbar_nonneg Sg) ht
    (fun y hy => C.V_le ⟨ht, hα.trans hy.1, hy.2.trans hβ⟩) l hx
  simp only [Lw]; linarith

/-! ## Step 4 -/

/-- `c_B` of Step 4. -/
def cB4 (Sg Kb E M₁ M₂ α β : ℝ) : ℝ :=
  (16 * (4 * M₁ + Sg * Kb) ^ 2 + 16 * (Sg * Kb) ^ 2) * E +
    (4 * (12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2) ^ 2 * Kb ^ 2 + 4 * (Kb ^ 3) ^ 2) * (β - α)

/-- **Step 4** (l.74–76): `Y_0′ + D_0 ≤ c`. -/
theorem step4 (C : RCtx t₁ a b Sg Kb E h) (hSg : 0 ≤ Sg) {α β M₁ M₂ : ℝ} {η η₁ η₂ : ℝ → ℝ} (hα : a ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ b) (hc : Cut α β M₁ M₂ η η₁ η₂) :
    ∀ t ∈ Ioo 0 t₁, ∫ x in α..β, EIint t₁ a b h η M₁ M₂ Sg Kb 0 t x ≤
      -Yc t₁ a b h η α β 2 t + 0 * (1 + An t₁ a b h α β 2 t + An t₁ a b h α β 3 t) * Yc t₁ a b h η α β 0 t +
        cB4 Sg Kb E M₁ M₂ α β * (1 + An t₁ a b h α β 0 t + An t₁ a b h α β 1 t) := by
  intro t ht
  have htI : t ∈ Icc 0 t₁ := ⟨ht.1.le, ht.2.le⟩
  have cF := fun i => slice_cont (sm_Phi C.ht C.hab C.hh i) htI hα hβ
  have c0 := hc.cont0.continuousOn (s := Icc α β)
  set k1 := 16 * (4 * M₁ + Sg * Kb) ^ 2 + 16 * (Sg * Kb) ^ 2
  set k0 := 4 * (12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2) ^ 2 * Kb ^ 2 + 4 * (Kb ^ 3) ^ 2
  have pt : ∀ x ∈ Icc α β, EIint t₁ a b h η M₁ M₂ Sg Kb 0 t x ≤
      -(η x ^ 4 * Phi t₁ a b h 2 (t, x) ^ 2) + 0 * (η x ^ 4 * Phi t₁ a b h 0 (t, x) ^ 2) +
        k1 * Phi t₁ a b h 1 (t, x) ^ 2 + 0 * Phi t₁ a b h 1 (t, x) ^ 2 + 0 * Phi t₁ a b h 1 (t, x) ^ 2 + k0 := by
    intro x hx
    have hK : |Phi t₁ a b h 0 (t, x)| ≤ Kb := C.hK _ ⟨htI, hα.trans hx.1, hx.2.trans hβ⟩
    have := step4_pt (hc.nonneg x) (hc.le_one x) (c1 := 4 * M₁ + Sg * Kb)
      (c2 := 12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2) (F1 := Phi t₁ a b h 1 (t, x))
      (F2 := Phi t₁ a b h 2 (t, x)) hSg hK
    simp only [EIint, Qs, qev_cons, qev_nil, zero_add, add_zero, Int.cast_neg, Int.cast_one]
    linarith
  have hint := intervalIntegral.integral_mono_on hαβ
    ((continuousOn_EIint C.ht C.hab C.hh C.heq hα hαβ hβ hc Sg Kb 0 htI).intervalIntegrable_of_Icc hαβ)
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hαβ
      (by have := cF 0; have := cF 1; have := cF 2; fun_prop)) pt
  have g0 := cF 0; have g1 := cF 1; have g2 := cF 2
  rw [int_lin5 (f₀ := fun x => η x ^ 4 * Phi t₁ a b h 2 (t, x) ^ 2)
    (f₁ := fun x => η x ^ 4 * Phi t₁ a b h 0 (t, x) ^ 2) (f₂ := fun x => Phi t₁ a b h 1 (t, x) ^ 2)
    (f₃ := fun x => Phi t₁ a b h 1 (t, x) ^ 2) (f₄ := fun x => Phi t₁ a b h 1 (t, x) ^ 2) hαβ
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)] at hint
  have hA1 := C.An1_le hα hαβ hβ htI
  have n0 := An_nonneg (t₁ := t₁) (a := a) (b := b) (h := h) hαβ 0 t
  have n1 := An_nonneg (t₁ := t₁) (a := a) (b := b) (h := h) hαβ 1 t
  have hk1 : 0 ≤ k1 := by positivity
  have hk0 : 0 ≤ k0 := by positivity
  have hcB : 0 ≤ cB4 Sg Kb E M₁ M₂ α β := by
    simp only [cB4]
    have : 0 ≤ E := (An_nonneg hαβ 1 t).trans hA1
    have : 0 ≤ β - α := by linarith
    positivity
  have : k1 * E + k0 * (β - α) = cB4 Sg Kb E M₁ M₂ α β := by simp only [cB4, k1, k0]
  have q1 := mul_le_mul_of_nonneg_left hA1 hk1
  have q2 := mul_nonneg hcB (add_nonneg n0 n1)
  simp only [Yc, An] at *
  linarith

/-! ## Step 5 -/

/-- Step 5, pointwise on the window. -/
theorem step5_ptw (C : RCtx t₁ a b Sg Kb E h) (hSg : 0 ≤ Sg) {α β M₁ M₂ : ℝ} {η η₁ η₂ : ℝ → ℝ} (hα : a ≤ α)
    (hαβ : α < β) (hβ : β ≤ b) (hc : Cut α β M₁ M₂ η η₁ η₂) {t : ℝ} (htI : t ∈ Icc 0 t₁) {G Z : ℝ}
    (hG0 : 0 ≤ G) (hZ0 : 0 ≤ Z)
    (hGZ : ∀ x ∈ Icc α β, (η x ^ 2 * Phi t₁ a b h 2 (t, x)) ^ 2 ≤ G * Z) {x : ℝ} (hx : x ∈ Icc α β) :
    EIint t₁ a b h η M₁ M₂ Sg Kb 1 t x ≤
      -(η x ^ 4 * Phi t₁ a b h 3 (t, x) ^ 2) + (-1 / 4) * (η x ^ 4 * Phi t₁ a b h 3 (t, x) ^ 2) +
        (16 * (4 * M₁ + Sg * Kb) ^ 2 + 3 * Kb) * Phi t₁ a b h 2 (t, x) ^ 2 +
        (Sg * (G * Z) + (4 * (12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2) ^ 2 +
          8 * Sg ^ 2 * (Lw α β Sg * An t₁ a b h α β 1 t + vbar Sg * An t₁ a b h α β 2 t) +
          3 * Kb * (Lw α β Sg * An t₁ a b h α β 1 t + vbar Sg * An t₁ a b h α β 2 t) + 8 * Kb ^ 4)) *
            Phi t₁ a b h 1 (t, x) ^ 2 + 0 * Phi t₁ a b h 1 (t, x) ^ 2 + Sg * (G * Z) := by
  have hK : |Phi t₁ a b h 0 (t, x)| ≤ Kb := C.hK _ ⟨htI, hα.trans hx.1, hx.2.trans hβ⟩
  have h5 := step5_pt (hc.nonneg x) (hc.le_one x) (c1 := 4 * M₁ + Sg * Kb)
    (c2 := 12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2) (F2 := Phi t₁ a b h 2 (t, x))
    (F3 := Phi t₁ a b h 3 (t, x)) hSg hK (C.sob hα hαβ hβ htI 1 hx)
  have hB : 2 * Sg * η x ^ 4 * |Phi t₁ a b h 2 (t, x) * Phi t₁ a b h 1 (t, x) * Phi t₁ a b h 2 (t, x)| ≤
      Sg * (G * Z) * (1 + Phi t₁ a b h 1 (t, x) ^ 2) := by
    have e : 2 * Sg * η x ^ 4 * |Phi t₁ a b h 2 (t, x) * Phi t₁ a b h 1 (t, x) * Phi t₁ a b h 2 (t, x)| =
        Sg * (η x ^ 4 * (|Phi t₁ a b h 2 (t, x)| * |Phi t₁ a b h 2 (t, x)|)) * (2 * |Phi t₁ a b h 1 (t, x)|) := by
      rw [abs_mul, abs_mul]; ring
    have e2 : (η x ^ 2 * Phi t₁ a b h 2 (t, x)) ^ 2 =
        η x ^ 4 * (|Phi t₁ a b h 2 (t, x)| * |Phi t₁ a b h 2 (t, x)|) := by rw [← sq, sq_abs]; ring
    rw [e, ← e2]
    have q1 : 2 * |Phi t₁ a b h 1 (t, x)| ≤ 1 + Phi t₁ a b h 1 (t, x) ^ 2 := by
      have := two_mul_le_sq_add |Phi t₁ a b h 1 (t, x)| 1; rw [sq_abs] at this; linarith
    have := mul_le_mul (mul_le_mul_of_nonneg_left (hGZ x hx) hSg) q1 (by positivity)
      (by positivity : 0 ≤ Sg * (G * Z))
    linarith
  simp only [EIint, Qs, dsL, dsM, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.append_nil, qev_cons, qev_nil, Nat.reduceAdd, add_zero, Int.cast_neg, Int.cast_one]
  linarith [hB, h5]

/-- **Step 5** (l.78–84): `Y_1′ + D_1 ≤ c(1 + a_2²)`. -/
theorem step5 (C : RCtx t₁ a b Sg Kb E h) (hSg : 0 ≤ Sg) {α β M₁ M₂ : ℝ} {η η₁ η₂ : ℝ → ℝ} (hα : a ≤ α)
    (hαβ : α < β) (hβ : β ≤ b) (hc : Cut α β M₁ M₂ η η₁ η₂) :
    ∀ t ∈ Ioo 0 t₁, ∫ x in α..β, EIint t₁ a b h η M₁ M₂ Sg Kb 1 t x ≤
      -Yc t₁ a b h η α β 3 t + 0 * (1 + An t₁ a b h α β 2 t + An t₁ a b h α β 3 t) * Yc t₁ a b h η α β 1 t +
        cB5 Sg Kb E M₁ M₂ α β * (1 + An t₁ a b h α β 1 t + An t₁ a b h α β 2 t) := by
  intro t ht
  have htI : t ∈ Icc 0 t₁ := ⟨ht.1.le, ht.2.le⟩
  have cF := fun i => slice_cont (sm_Phi C.ht C.hab C.hh i) htI hα hβ
  have c0 := hc.cont0.continuousOn (s := Icc α β)
  have hM1 : 0 ≤ M₁ := (abs_nonneg _).trans (hc.b1 0)
  have hKb : 0 ≤ Kb := (abs_nonneg _).trans (C.hK (0, a) ⟨⟨le_rfl, C.ht.le⟩, le_rfl, C.hab.le⟩)
  obtain ⟨G, Z, hG0, hZ0, hGZ, hG, hZ⟩ := sob_cpt C.ht C.hab C.hh hα hαβ hβ hc (vbar_nonneg Sg) htI
    (fun y hy => C.V_le ⟨htI, hα.trans hy.1, hy.2.trans hβ⟩)
  have g1 := cF 1; have g2 := cF 2; have g3 := cF 3
  have hint := intervalIntegral.integral_mono_on hαβ.le
    ((continuousOn_EIint C.ht C.hab C.hh C.heq hα hαβ.le hβ hc Sg Kb 1 htI).intervalIntegrable_of_Icc hαβ.le)
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hαβ.le (by fun_prop))
    (fun x hx => step5_ptw C hSg hα hαβ hβ hc htI hG0 hZ0 hGZ hx)
  rw [int_lin5 (f₀ := fun x => η x ^ 4 * Phi t₁ a b h 3 (t, x) ^ 2)
    (f₁ := fun x => η x ^ 4 * Phi t₁ a b h 3 (t, x) ^ 2) (f₂ := fun x => Phi t₁ a b h 2 (t, x) ^ 2)
    (f₃ := fun x => Phi t₁ a b h 1 (t, x) ^ 2) (f₄ := fun x => Phi t₁ a b h 1 (t, x) ^ 2) hαβ.le
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)] at hint
  have nY3 : 0 ≤ Yc t₁ a b h η α β 3 t := intervalIntegral.integral_nonneg hαβ.le fun x _ =>
    mul_nonneg (pow_nonneg (hc.nonneg x) 4) (sq_nonneg _)
  have := step5_alg (I := ∫ x in α..β, EIint t₁ a b h η M₁ M₂ Sg Kb 1 t x) (M₂ := M₂) hαβ hSg hKb hM1 hG0 hZ0 hG hZ
    (C.An1_le hα hαβ.le hβ htI) (An_nonneg hαβ.le 1 t) (An_nonneg hαβ.le 2 t) nY3 hint
  simp only [Yc]
  linarith only [this]

/-! ## Step 6 -/

/-- `N = Σ|c|` over `Q_m`, `δ = 1/(8(N+1))`. -/
def Nq (m : ℕ) : ℝ := nabs (Qs m)
def dq (m : ℕ) : ℝ := 1 / (8 * (Nq m + 1))

theorem Nq_nonneg (m : ℕ) : 0 ≤ Nq m := nabs_nonneg _
theorem dq_pos (m : ℕ) : 0 < dq m := by unfold dq; have := Nq_nonneg m; positivity
theorem Nq_dq (m : ℕ) : Nq m * dq m ≤ 1 / 8 := by
  unfold dq; have := Nq_nonneg m
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

/-- Step 6, pointwise on the window. -/
theorem step6_ptw (C : RCtx t₁ a b Sg Kb E h) (hSg : 0 ≤ Sg) {α β M₁ M₂ : ℝ} {η η₁ η₂ : ℝ → ℝ} (hα : a ≤ α)
    (hαβ : α < β) (hβ : β ≤ b) (hc : Cut α β M₁ M₂ η η₁ η₂) {m : ℕ} (hm : 2 ≤ m) {C₀ : ℝ} (hC0 : 0 ≤ C₀) {t : ℝ}
    (htI : t ∈ Icc 0 t₁) (hC : ∀ n, n ≤ m - 1 → An t₁ a b h α β n t ≤ C₀) {x : ℝ} (hx : x ∈ Icc α β) :
    EIint t₁ a b h η M₁ M₂ Sg Kb m t x ≤
      -(η x ^ 4 * Phi t₁ a b h (m + 2) (t, x) ^ 2) +
        (Nq m * (Kb ^ 4 / dq m + 2 * (Lw α β Sg * An t₁ a b h α β 1 t + vbar Sg * An t₁ a b h α β 2 t) +
          (Lw α β Sg * An t₁ a b h α β 2 t + vbar Sg * An t₁ a b h α β 3 t) + Kb ^ 2 + 1) +
          8 * Sg ^ 2 * (Lw α β Sg * An t₁ a b h α β 1 t + vbar Sg * An t₁ a b h α β 2 t) +
          Sg * (Lw α β Sg * An t₁ a b h α β 2 t + vbar Sg * An t₁ a b h α β 3 t)) * (η x ^ 4 * Phi t₁ a b h m (t, x) ^ 2) +
        (16 * (4 * M₁ + Sg * Kb) ^ 2 + Nq m * Kb ^ 2 + Sg) * Phi t₁ a b h (m + 1) (t, x) ^ 2 +
        4 * (12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2) ^ 2 * Phi t₁ a b h m (t, x) ^ 2 +
        Nq m * (Lw α β Sg * C₀ + vbar Sg * (C₀ + An t₁ a b h α β m t)) * ((Lw α β Sg + vbar Sg) * C₀) *
          (∑ n ∈ range m, Phi t₁ a b h n (t, x) ^ 2) + 0 := by
  set F : ℕ → ℝ := fun n => Phi t₁ a b h n (t, x)
  set L := Lw α β Sg
  set vb := vbar Sg
  have hvb := vbar_nonneg Sg
  have hL0 := Lw_nonneg hαβ Sg
  have nA : ∀ n, 0 ≤ An t₁ a b h α β n t := fun n => An_nonneg hαβ.le n t
  have h0 : |F 0| ≤ Kb := C.hK _ ⟨htI, hα.trans hx.1, hx.2.trans hβ⟩
  have h1 : F 1 ^ 2 ≤ L * An t₁ a b h α β 1 t + vb * An t₁ a b h α β 2 t := C.sob hα hαβ hβ htI 1 hx
  have h2 : F 2 ^ 2 ≤ L * An t₁ a b h α β 2 t + vb * An t₁ a b h α β 3 t := C.sob hα hαβ hβ htI 2 hx
  have hmax : ∀ n, n ≤ m - 1 → F n ^ 2 ≤ L * C₀ + vb * (C₀ + An t₁ a b h α β m t) := by
    intro n hn
    have s := C.sob hα hαβ hβ htI n hx
    have a1 := mul_le_mul_of_nonneg_left (hC n hn) hL0
    have a2 : An t₁ a b h α β (n + 1) t ≤ C₀ + An t₁ a b h α β m t := by
      rcases (show n + 1 ≤ m - 1 ∨ n + 1 = m by omega) with h' | h'
      · linarith [hC (n + 1) h', nA m]
      · rw [h']; linarith
    have a3 := mul_le_mul_of_nonneg_left a2 hvb
    linarith
  have hsc : ∀ n, n ≤ m - 2 → F n ^ 2 ≤ (L + vb) * C₀ := by
    intro n hn
    have s := C.sob hα hαβ hβ htI n hx
    have a1 := mul_le_mul_of_nonneg_left (hC n (by omega)) hL0
    have a3 := mul_le_mul_of_nonneg_left (hC (n + 1) (by omega)) hvb
    linarith
  have he0 := hc.nonneg x; have he1 := hc.le_one x
  have hQ := qsum_le (m := m) (Φ := Phi t₁ a b h) (q := (t, x)) (e := η x) (Qs m) (Qs_deg m)
    (fun i k l hs => mono_any (F := F) hm he0 he1 (dq_pos m) h0 h1 h2 hmax hsc hs)
  have h6 := step6_pt (Fm := F m) (Fm1 := F (m + 1)) (Fm2 := F (m + 2)) (F1 := F 1) (F2 := F 2)
    (c1 := 4 * M₁ + Sg * Kb) (c2 := 12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2)
    (Q := qev (Phi t₁ a b h) (Qs m) (t, x)) he0 he1 hSg h1 h2 (Nq_nonneg m) (Nq_dq m) hQ
  simp only [EIint]
  simp only [monoA, F] at h6
  have : Nq m * (Kb ^ 2 * Phi t₁ a b h (m + 1) (t, x) ^ 2 +
      (∑ n ∈ range m, Phi t₁ a b h n (t, x) ^ 2) * (L * C₀ + vb * (C₀ + An t₁ a b h α β m t)) * ((L + vb) * C₀)) =
      Nq m * Kb ^ 2 * Phi t₁ a b h (m + 1) (t, x) ^ 2 + Nq m * (L * C₀ + vb * (C₀ + An t₁ a b h α β m t)) *
        ((L + vb) * C₀) * (∑ n ∈ range m, Phi t₁ a b h n (t, x) ^ 2) := by ring
  linarith

/-- **Step 6** (l.86–105): `Y′ + D ≤ A(t) Y + B(t)`. -/
theorem step6 (C : RCtx t₁ a b Sg Kb E h) (hSg : 0 ≤ Sg) {α β M₁ M₂ : ℝ} {η η₁ η₂ : ℝ → ℝ} (hα : a ≤ α)
    (hαβ : α < β) (hβ : β ≤ b) (hc : Cut α β M₁ M₂ η η₁ η₂) {m : ℕ} (hm : 2 ≤ m) {C₀ : ℝ} (hC0 : 0 ≤ C₀)
    (hC : ∀ t ∈ Icc 0 t₁, ∀ n, n ≤ m - 1 → An t₁ a b h α β n t ≤ C₀) :
    ∀ t ∈ Ioo 0 t₁, ∫ x in α..β, EIint t₁ a b h η M₁ M₂ Sg Kb m t x ≤
      -Yc t₁ a b h η α β (m + 2) t +
        cA6 Sg Kb E (Nq m) (dq m) α β * (1 + An t₁ a b h α β 2 t + An t₁ a b h α β 3 t) * Yc t₁ a b h η α β m t +
        cB6 Sg Kb M₁ M₂ (Nq m) C₀ α β m * (1 + An t₁ a b h α β m t + An t₁ a b h α β (m + 1) t) := by
  intro t ht
  have htI : t ∈ Icc 0 t₁ := ⟨ht.1.le, ht.2.le⟩
  have cF := fun i => slice_cont (sm_Phi C.ht C.hab C.hh i) htI hα hβ
  have c0 := hc.cont0.continuousOn (s := Icc α β)
  have hKb : 0 ≤ Kb := (abs_nonneg _).trans (C.hK (0, a) ⟨⟨le_rfl, C.ht.le⟩, le_rfl, C.hab.le⟩)
  have g0 := cF m; have g1 := cF (m + 1); have g2 := cF (m + 2)
  have gs : ContinuousOn (fun x => ∑ n ∈ range m, Phi t₁ a b h n (t, x) ^ 2) (Icc α β) :=
    continuousOn_finset_sum _ fun n _ => (cF n).pow 2
  have hint := intervalIntegral.integral_mono_on hαβ.le
    ((continuousOn_EIint C.ht C.hab C.hh C.heq hα hαβ.le hβ hc Sg Kb m htI).intervalIntegrable_of_Icc hαβ.le)
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hαβ.le (by fun_prop))
    (fun x hx => step6_ptw C hSg hα hαβ hβ hc hm hC0 htI (hC t htI) hx)
  rw [int_lin5 (f₀ := fun x => η x ^ 4 * Phi t₁ a b h (m + 2) (t, x) ^ 2)
    (f₁ := fun x => η x ^ 4 * Phi t₁ a b h m (t, x) ^ 2) (f₂ := fun x => Phi t₁ a b h (m + 1) (t, x) ^ 2)
    (f₃ := fun x => Phi t₁ a b h m (t, x) ^ 2) (f₄ := fun x => ∑ n ∈ range m, Phi t₁ a b h n (t, x) ^ 2) hαβ.le
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) gs] at hint
  have hsum : ∫ x in α..β, ∑ n ∈ range m, Phi t₁ a b h n (t, x) ^ 2 = ∑ n ∈ range m, An t₁ a b h α β n t := by
    rw [intervalIntegral.integral_finset_sum fun n _ => (((cF n).pow 2).intervalIntegrable_of_Icc hαβ.le :
      IntervalIntegrable (fun x => Phi t₁ a b h n (t, x) ^ 2) volume α β)]; rfl
  rw [hsum] at hint
  have nA : ∀ n, 0 ≤ An t₁ a b h α β n t := fun n => An_nonneg hαβ.le n t
  have hSs : ∑ n ∈ range m, An t₁ a b h α β n t ≤ m * C₀ := by
    calc ∑ n ∈ range m, An t₁ a b h α β n t ≤ ∑ _n ∈ range m, C₀ :=
          sum_le_sum fun n hn => hC t htI n (by have := mem_range.1 hn; omega)
      _ = m * C₀ := by simp
  have nY : 0 ≤ Yc t₁ a b h η α β m t := intervalIntegral.integral_nonneg hαβ.le fun x _ =>
    mul_nonneg (pow_nonneg (hc.nonneg x) 4) (sq_nonneg _)
  have hA := step6_algA (Kb := Kb) (N := Nq m) (δ := dq m) hαβ hSg (Nq_nonneg m) (dq_pos m)
    (C.An1_le hα hαβ.le hβ htI) (nA 1) (nA 2) (nA 3)
  have hB := step6_algB (M₁ := M₁) (M₂ := M₂) (Kb := Kb) (m := m) hαβ hSg (Nq_nonneg m) hC0 (nA m) (nA (m + 1)) hSs
  have hY := mul_le_mul_of_nonneg_right hA nY
  simp only [Yc, An] at hY hB hint ⊢
  linarith only [hint, hY, hB]

end CWFlow.Hairclip.P3
