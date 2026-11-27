import CWFlow.Hairclip.P3.StepsPt

/-!
# WP-27: the constant bookkeeping of Steps 5 and 6 (pure real arithmetic)

`step5_alg`: from the integrated pointwise bound and `sob_cpt`'s `G, Z` to `∫EIint_1 ≤ −D_1 + c_B(1 + An_1 + An_2)`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.P3

/-- `v̄ = √(1 + Σ²)`. -/
def vbar (Sg : ℝ) : ℝ := √(1 + Sg ^ 2)

/-- `L = (β − α)⁻¹ + v̄`. -/
def Lw (α β Sg : ℝ) : ℝ := (β - α)⁻¹ + vbar Sg

theorem vbar_nonneg (Sg : ℝ) : 0 ≤ vbar Sg := Real.sqrt_nonneg _

/-- `θ` and `κ` of Step 5's `φ_2²φ_1` term. -/
def th5 (Sg : ℝ) : ℝ := 1 / (16 * (vbar Sg ^ 2 + 1))
def ka5 (Sg E α β : ℝ) : ℝ := Sg * ((β - α) + E)

theorem th5_pos (Sg : ℝ) : 0 < th5 Sg := by unfold th5; positivity

/-- `c_B` of Step 5. -/
def cB5 (Sg Kb E M₁ M₂ α β : ℝ) : ℝ :=
  4 * (12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2) ^ 2 * E + 8 * Kb ^ 4 * E +
    (8 * Sg ^ 2 + 3 * Kb) * Lw α β Sg * E ^ 2 + 16 * (4 * M₁ + Sg * Kb) ^ 2 + 3 * Kb +
    8 * th5 Sg * M₁ ^ 2 + ka5 Sg E α β ^ 2 / (4 * th5 Sg) + (8 * Sg ^ 2 + 3 * Kb) * vbar Sg * E

/-- Step 5, the arithmetic after integration. -/
theorem step5_alg {I Y3 A1 A2 G Z E Sg Kb M₁ M₂ α β : ℝ} (hαβ : α < β) (hSg : 0 ≤ Sg) (hKb : 0 ≤ Kb)
    (hM1 : 0 ≤ M₁) (hG0 : 0 ≤ G) (hZ0 : 0 ≤ Z) (hG : G ^ 2 ≤ A2)
    (hZ : Z ^ 2 ≤ 2 * (4 * M₁ ^ 2 * A2 + vbar Sg ^ 2 * Y3)) (hA1 : A1 ≤ E) (n1 : 0 ≤ A1) (n2 : 0 ≤ A2)
    (nY3 : 0 ≤ Y3)
    (hint : I ≤ -Y3 + (-1 / 4) * Y3 + (16 * (4 * M₁ + Sg * Kb) ^ 2 + 3 * Kb) * A2 +
      (Sg * (G * Z) + (4 * (12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2) ^ 2 +
        8 * Sg ^ 2 * (Lw α β Sg * A1 + vbar Sg * A2) + 3 * Kb * (Lw α β Sg * A1 + vbar Sg * A2) + 8 * Kb ^ 4)) * A1 +
      0 * A1 + Sg * (G * Z) * (β - α)) :
    I ≤ -Y3 + cB5 Sg Kb E M₁ M₂ α β * (1 + A1 + A2) := by
  have hE0 : 0 ≤ E := n1.trans hA1
  have hvb0 := vbar_nonneg Sg
  have hL0 : 0 ≤ Lw α β Sg := by
    unfold Lw; have : 0 < β - α := by linarith
    positivity
  have hθ := th5_pos Sg
  set vb := vbar Sg
  set L := Lw α β Sg
  set θ := th5 Sg
  set κ := ka5 Sg E α β
  set c1 := 4 * M₁ + Sg * Kb
  set c2 := 12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2
  have hκ : Sg * ((β - α) + A1) ≤ κ := by
    simp only [κ, ka5]; exact mul_le_mul_of_nonneg_left (by linarith) hSg
  have hκ0 : 0 ≤ κ := by
    simp only [κ, ka5]; have : 0 ≤ β - α := by linarith
    positivity
  have hGZ0 : 0 ≤ G * Z := mul_nonneg hG0 hZ0
  have y := young_w (κ / 2) Z G hθ
  have hθv : θ * (2 * (vb ^ 2 * Y3)) ≤ Y3 / 8 := by
    have hv : 0 ≤ vb ^ 2 := sq_nonneg _
    have h1 : θ * (2 * vb ^ 2) ≤ 1 / 8 := by
      simp only [θ, th5]; rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; nlinarith
    have := mul_le_mul_of_nonneg_right h1 nY3
    nlinarith
  have hgz : Sg * (G * Z) * ((β - α) + A1) ≤ θ * (2 * (4 * M₁ ^ 2 * A2)) + Y3 / 8 + κ ^ 2 / (4 * θ) * A2 := by
    have q1 : Sg * (G * Z) * ((β - α) + A1) ≤ κ * (G * Z) := by
      have := mul_le_mul_of_nonneg_right hκ hGZ0
      calc Sg * (G * Z) * ((β - α) + A1) = Sg * ((β - α) + A1) * (G * Z) := by ring
        _ ≤ κ * (G * Z) := this
    have q2 : κ * (G * Z) ≤ θ * Z ^ 2 + (κ / 2) ^ 2 / θ * G ^ 2 := by
      have : κ * (G * Z) = 2 * (κ / 2) * Z * G := by ring
      linarith
    have q3 : (κ / 2) ^ 2 / θ * G ^ 2 ≤ κ ^ 2 / (4 * θ) * A2 := by
      rw [show (κ / 2) ^ 2 / θ = κ ^ 2 / (4 * θ) by field_simp; ring]
      exact mul_le_mul_of_nonneg_left hG (by positivity)
    have q4 : θ * Z ^ 2 ≤ θ * (2 * (4 * M₁ ^ 2 * A2)) + θ * (2 * (vb ^ 2 * Y3)) := by
      have := mul_le_mul_of_nonneg_left hZ hθ.le; linarith
    linarith
  have h83 : 0 ≤ 8 * Sg ^ 2 + 3 * Kb := by positivity
  have hs1E : L * A1 + vb * A2 ≤ L * E + vb * A2 := by
    have := mul_le_mul_of_nonneg_left hA1 hL0; linarith
  have hk1 : (4 * c2 ^ 2 + 8 * Sg ^ 2 * (L * A1 + vb * A2) + 3 * Kb * (L * A1 + vb * A2) + 8 * Kb ^ 4) * A1 ≤
      (4 * c2 ^ 2 + 8 * Kb ^ 4) * E + (8 * Sg ^ 2 + 3 * Kb) * (L * E + vb * A2) * E := by
    have e1 : (4 * c2 ^ 2 + 8 * Sg ^ 2 * (L * A1 + vb * A2) + 3 * Kb * (L * A1 + vb * A2) + 8 * Kb ^ 4) * A1 =
        (4 * c2 ^ 2 + 8 * Kb ^ 4) * A1 + (8 * Sg ^ 2 + 3 * Kb) * ((L * A1 + vb * A2) * A1) := by ring
    rw [e1]
    have q1 : (4 * c2 ^ 2 + 8 * Kb ^ 4) * A1 ≤ (4 * c2 ^ 2 + 8 * Kb ^ 4) * E :=
      mul_le_mul_of_nonneg_left hA1 (by positivity)
    have q2 : (L * A1 + vb * A2) * A1 ≤ (L * E + vb * A2) * E := mul_le_mul hs1E hA1 n1 (by positivity)
    have q3 := mul_le_mul_of_nonneg_left q2 h83
    linarith
  have hcB : (4 * c2 ^ 2 + 8 * Kb ^ 4) * E + (8 * Sg ^ 2 + 3 * Kb) * L * E ^ 2 +
      (16 * c1 ^ 2 + 3 * Kb + θ * 8 * M₁ ^ 2 + κ ^ 2 / (4 * θ) + (8 * Sg ^ 2 + 3 * Kb) * vb * E) * A2 ≤
      cB5 Sg Kb E M₁ M₂ α β * (1 + A1 + A2) := by
    have e : cB5 Sg Kb E M₁ M₂ α β = (4 * c2 ^ 2 + 8 * Kb ^ 4) * E + (8 * Sg ^ 2 + 3 * Kb) * L * E ^ 2 +
        (16 * c1 ^ 2 + 3 * Kb + θ * 8 * M₁ ^ 2 + κ ^ 2 / (4 * θ) + (8 * Sg ^ 2 + 3 * Kb) * vb * E) := by
      simp only [cB5, c1, c2, θ, κ, L, vb]; ring
    rw [e]
    have p1 : 0 ≤ (4 * c2 ^ 2 + 8 * Kb ^ 4) * E + (8 * Sg ^ 2 + 3 * Kb) * L * E ^ 2 := by positivity
    have p2 : 0 ≤ 16 * c1 ^ 2 + 3 * Kb + θ * 8 * M₁ ^ 2 + κ ^ 2 / (4 * θ) + (8 * Sg ^ 2 + 3 * Kb) * vb * E := by
      positivity
    have r1 := mul_nonneg p1 (add_nonneg n1 n2)
    have r2 := mul_nonneg p2 (add_nonneg zero_le_one n1)
    linarith
  have hGZA : Sg * (G * Z) * A1 + Sg * (G * Z) * (β - α) = Sg * (G * Z) * ((β - α) + A1) := by ring
  linarith

/-- `Λ` of Step 6. -/
def La6 (Sg Kb E δ α β : ℝ) : ℝ := Kb ^ 4 / δ + Kb ^ 2 + 1 + Lw α β Sg * E + Lw α β Sg + vbar Sg

/-- `c_A` of Step 6. -/
def cA6 (Sg Kb E N δ α β : ℝ) : ℝ := (4 * N + 8 * Sg ^ 2 + Sg) * La6 Sg Kb E δ α β

/-- `c_B` of Step 6. -/
def cB6 (Sg Kb M₁ M₂ N C₀ α β : ℝ) (m : ℕ) : ℝ :=
  (16 * (4 * M₁ + Sg * Kb) ^ 2 + N * Kb ^ 2 + Sg) + 4 * (12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2) ^ 2 +
    N * (Lw α β Sg + vbar Sg) * C₀ * (m * C₀) * (Lw α β Sg * C₀ + vbar Sg * C₀ + vbar Sg)

theorem Lw_nonneg {α β : ℝ} (hαβ : α < β) (Sg : ℝ) : 0 ≤ Lw α β Sg := by
  unfold Lw; have : 0 < β - α := by linarith
  have := vbar_nonneg Sg
  positivity

/-- Step 6, the coefficient of `Y`. -/
theorem step6_algA {A1 A2 A3 E Sg Kb N δ α β : ℝ} (hαβ : α < β) (hSg : 0 ≤ Sg) (hN : 0 ≤ N) (hδ : 0 < δ)
    (hA1 : A1 ≤ E) (n1 : 0 ≤ A1) (n2 : 0 ≤ A2) (n3 : 0 ≤ A3) :
    N * (Kb ^ 4 / δ + 2 * (Lw α β Sg * A1 + vbar Sg * A2) + (Lw α β Sg * A2 + vbar Sg * A3) + Kb ^ 2 + 1) +
      8 * Sg ^ 2 * (Lw α β Sg * A1 + vbar Sg * A2) + Sg * (Lw α β Sg * A2 + vbar Sg * A3) ≤
      cA6 Sg Kb E N δ α β * (1 + A2 + A3) := by
  have hE0 : 0 ≤ E := n1.trans hA1
  have hvb := vbar_nonneg Sg
  have hL0 := Lw_nonneg hαβ Sg
  set L := Lw α β Sg
  set vb := vbar Sg
  set Λ := La6 Sg Kb E δ α β
  have hk4 : 0 ≤ Kb ^ 4 / δ := by positivity
  have hΛ : Λ = Kb ^ 4 / δ + Kb ^ 2 + 1 + L * E + L + vb := rfl
  have hLE0 : 0 ≤ L * E := mul_nonneg hL0 hE0
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have hΛvb : vb ≤ Λ := by rw [hΛ]; nlinarith [sq_nonneg Kb]
  have hΛL : L ≤ Λ := by rw [hΛ]; nlinarith [sq_nonneg Kb]
  have hΛLE : L * E ≤ Λ := by rw [hΛ]; nlinarith [sq_nonneg Kb]
  have hΛk : Kb ^ 4 / δ + Kb ^ 2 + 1 ≤ Λ := by rw [hΛ]; linarith
  have hLE : L * A1 ≤ L * E := mul_le_mul_of_nonneg_left hA1 hL0
  have a2 : vb * A2 ≤ Λ * A2 := mul_le_mul_of_nonneg_right hΛvb n2
  have a2' : L * A2 ≤ Λ * A2 := mul_le_mul_of_nonneg_right hΛL n2
  have a3 : vb * A3 ≤ Λ * A3 := mul_le_mul_of_nonneg_right hΛvb n3
  have p2 : 0 ≤ Λ * A2 := mul_nonneg hΛ0 n2
  have p3 : 0 ≤ Λ * A3 := mul_nonneg hΛ0 n3
  have hs1 : L * A1 + vb * A2 ≤ Λ * (1 + A2 + A3) := by linarith
  have hs2 : L * A2 + vb * A3 ≤ Λ * (1 + A2 + A3) := by linarith
  have hmono : Kb ^ 4 / δ + 2 * (L * A1 + vb * A2) + (L * A2 + vb * A3) + Kb ^ 2 + 1 ≤ 4 * (Λ * (1 + A2 + A3)) := by
    linarith
  have q1 := mul_le_mul_of_nonneg_left hmono hN
  have q2 := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ 8 * Sg ^ 2)
  have q3 := mul_le_mul_of_nonneg_left hs2 hSg
  have e : cA6 Sg Kb E N δ α β * (1 + A2 + A3) = N * (4 * (Λ * (1 + A2 + A3))) + 8 * Sg ^ 2 * (Λ * (1 + A2 + A3)) +
      Sg * (Λ * (1 + A2 + A3)) := by simp only [cA6, Λ]; ring
  rw [e]; linarith

/-- Step 6, the source term. -/
theorem step6_algB {Am Am1 Ss Sg Kb M₁ M₂ N C₀ α β : ℝ} {m : ℕ} (hαβ : α < β) (hSg : 0 ≤ Sg) (hN : 0 ≤ N)
    (hC0 : 0 ≤ C₀) (nm : 0 ≤ Am) (nm1 : 0 ≤ Am1) (hSs : Ss ≤ m * C₀) :
    (16 * (4 * M₁ + Sg * Kb) ^ 2 + N * Kb ^ 2 + Sg) * Am1 +
      4 * (12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2) ^ 2 * Am +
      N * (Lw α β Sg * C₀ + vbar Sg * (C₀ + Am)) * ((Lw α β Sg + vbar Sg) * C₀) * Ss ≤
      cB6 Sg Kb M₁ M₂ N C₀ α β m * (1 + Am + Am1) := by
  have hvb := vbar_nonneg Sg
  have hL0 := Lw_nonneg hαβ Sg
  set L := Lw α β Sg
  set vb := vbar Sg
  have hSm : L * C₀ + vb * (C₀ + Am) ≤ (L * C₀ + vb * C₀ + vb) * (1 + Am) := by
    have : 0 ≤ (L * C₀ + vb * C₀) * Am := mul_nonneg (by positivity) nm
    nlinarith
  have hmC : 0 ≤ (m : ℝ) * C₀ := by positivity
  have p1 : 0 ≤ N * (L * C₀ + vb * (C₀ + Am)) * ((L + vb) * C₀) := by positivity
  have p1' : 0 ≤ N * ((L + vb) * C₀) * (m * C₀) := by positivity
  have q1 := mul_le_mul_of_nonneg_left hSs p1
  have q2 := mul_le_mul_of_nonneg_left hSm p1'
  have e1 : N * (L * C₀ + vb * (C₀ + Am)) * ((L + vb) * C₀) * (m * C₀) =
      N * ((L + vb) * C₀) * (m * C₀) * (L * C₀ + vb * (C₀ + Am)) := by ring
  have e : cB6 Sg Kb M₁ M₂ N C₀ α β m = (16 * (4 * M₁ + Sg * Kb) ^ 2 + N * Kb ^ 2 + Sg) +
      4 * (12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2) ^ 2 +
      N * ((L + vb) * C₀) * (m * C₀) * (L * C₀ + vb * C₀ + vb) := by simp only [cB6, L, vb]; ring
  rw [e]
  have hKb2 : 0 ≤ N * Kb ^ 2 := by positivity
  have r1 : 0 ≤ (16 * (4 * M₁ + Sg * Kb) ^ 2 + N * Kb ^ 2 + Sg) * (1 + Am) :=
    mul_nonneg (by positivity) (by linarith)
  have r2 : 0 ≤ 4 * (12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2) ^ 2 * (1 + Am1) :=
    mul_nonneg (by positivity) (by linarith)
  have r3 : 0 ≤ N * ((L + vb) * C₀) * (m * C₀) * (L * C₀ + vb * C₀ + vb) * Am1 :=
    mul_nonneg (mul_nonneg p1' (by positivity)) nm1
  have e2 : N * ((L + vb) * C₀) * (m * C₀) * ((L * C₀ + vb * C₀ + vb) * (1 + Am)) =
      N * ((L + vb) * C₀) * (m * C₀) * (L * C₀ + vb * C₀ + vb) * (1 + Am) := by ring
  nlinarith

end CWFlow.Hairclip.P3
