import CWFlow.Hairclip.SAD1.Asm1Time

/-!
# D1_L2 fork D2: time integration at `k = 3` (and the `β`-free `w`-parts at `k = 2, 3`)

Records `writeup/lean_wp/D1_L2/LOG_D2.md`. New file. `SAHypT` gives the time bounds (`hjw`) of `V_m² = VSq w m` for
`m ∈ {0, 1, 2, 4}` only; `V₃²` enters through `interp` (`V₃² ≤ √(V₂²V₄²) + c₁V₂²`) as the majorant
`J₃(σ) := √V₂²·√V₄² + c₁V₂²`, whose triple is `(J₃ᵉ, J₃ᵉ, ρJ₃ᵉ)`, `J₃ᵉ = √(J₂ᵉJ₄ᵉ) + c₁J₂ᵉ` (Cauchy–Schwarz in time; the
chain's `Je[3]`, `assembly_rep.py:143`).

* `convK_two_eq`, `convK_three_eq`, `convWg_three_eq`: explicit forms;
* `Vf`, `Jx`: the majorant jet vectors (pointwise, time-integrated);
* `tr_comb4`: the triple of `(q₃√X₃ + q₂√X₂ + q₁√X₁ + q₀√X₀)²` (Minkowski in time, four terms);
* `ramp_tr3`: the chain's `cv(3, tab)` for `rampG F 3` (true reading).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm2.S

open Time (TrBound)
open Conv TR
open Asm0 (trB_mono trB_smul trB_d_nonneg tr_sq2 ii_sqrt_mul hjw_tr_e VSqFun_ii Je Je_nonneg rampG ramp_tr Glit_nonneg
  rhoT_one_nonneg convDg_nonneg rampG_continuousOn)
open Asm1 (tr_sq3)

/-! ### Explicit forms -/

theorem Icc13 : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide

theorem convBase_three (a J : ℕ → ℝ) : convBase a J 3 = 5 * (a 1 * J 1 + 3 * a 2 * J 2 + a 3 * J 3) := by
  unfold convBase; rw [Icc13]; simp [bell, stir, Finset.sum_insert]; ring

theorem convK_two_eq (a J G : ℕ → ℝ) : convK a J G 2 =
    ((1 + G 0) * √(2 * (a 1 * J 1 + a 2 * J 2)) + 2 * G 1 * √(a 1 * J 1) + G 2 * √(a 0 * J 0)) ^ 2 := by
  have e0 : convBase a J 0 = a 0 * J 0 := by unfold convBase; simp
  have e1 : convBase a J 1 = a 1 * J 1 := Asm0.convBase_one a J
  unfold convK
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, show (2 : ℕ) - 1 = 1 from rfl,
    Nat.sub_self, e0, e1, Asm1.convBase_two, show ((Nat.choose 2 1 : ℕ) : ℝ) = 2 by norm_num [Nat.choose],
    Nat.choose_self]
  ring

theorem convK_three_eq (a J G : ℕ → ℝ) : convK a J G 3 =
    ((1 + G 0) * √(5 * (a 1 * J 1 + 3 * a 2 * J 2 + a 3 * J 3)) + 3 * G 1 * √(2 * (a 1 * J 1 + a 2 * J 2))
      + 3 * G 2 * √(a 1 * J 1) + G 3 * √(a 0 * J 0)) ^ 2 := by
  have e0 : convBase a J 0 = a 0 * J 0 := by unfold convBase; simp
  have e1 : convBase a J 1 = a 1 * J 1 := Asm0.convBase_one a J
  unfold convK
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, show (3 : ℕ) - 1 = 2 from rfl,
    show (3 : ℕ) - 2 = 1 from rfl, Nat.sub_self, e0, e1, Asm1.convBase_two, convBase_three,
    show ((Nat.choose 3 1 : ℕ) : ℝ) = 3 by norm_num [Nat.choose],
    show ((Nat.choose 3 2 : ℕ) : ℝ) = 3 by norm_num [Nat.choose], Nat.choose_self]
  ring

theorem sqrt_convK_two {a J G : ℕ → ℝ} (hG : ∀ i, 0 ≤ G i) :
    √(convK a J G 2) = (1 + G 0) * √(2 * (a 1 * J 1 + a 2 * J 2)) + 2 * G 1 * √(a 1 * J 1) + G 2 * √(a 0 * J 0) := by
  rw [convK_two_eq]; exact Real.sqrt_sq (by have := hG 0; have := hG 1; have := hG 2; positivity)

theorem sqrt_convK_three {a J G : ℕ → ℝ} (hG : ∀ i, 0 ≤ G i) :
    √(convK a J G 3) = (1 + G 0) * √(5 * (a 1 * J 1 + 3 * a 2 * J 2 + a 3 * J 3))
      + 3 * G 1 * √(2 * (a 1 * J 1 + a 2 * J 2)) + 3 * G 2 * √(a 1 * J 1) + G 3 * √(a 0 * J 0) := by
  rw [convK_three_eq]; exact Real.sqrt_sq (by have := hG 0; have := hG 1; have := hG 2; have := hG 3; positivity)

theorem betaKg_three (b22 b32 b33 : ℝ) (i : ℕ) :
    betaKg b22 b32 b33 3 i = if i = 2 then b32 else if i = 3 then b33 else 0 := by
  rcases i with _ | _ | _ | _ | i <;> rfl

/-- `convWg_3 = (1+ρ)((1+β₃₃)√convK₃ + β₃₂√convK₂)²`. -/
theorem convWg_three_eq (ρ b22 b32 b33 : ℝ) (a J G : ℕ → ℝ) :
    convWg ρ b22 b32 b33 a J G 3 = (1 + ρ) * ((1 + b33) * √(convK a J G 3) + b32 * √(convK a J G 2)) ^ 2 := by
  have hs : ∑ i ∈ Finset.range (3 + 1), betaKg b22 b32 b33 3 i * √(convK a J G i)
      = b32 * √(convK a J G 2) + b33 * √(convK a J G 3) := by
    simp [Finset.sum_range_succ, betaKg_three]
  unfold convWg; rw [hs]; ring

/-! ### The majorant jet vectors -/

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- `J₃(σ) = √V₂²√V₄² + c₁V₂²` (majorant of `V₃²` by `interp`). -/
def J3f (B : BSData) (D : SlowData) (σ : ℝ) : ℝ :=
  √(VSq (B.w D σ) 2) * √(VSq (B.w D σ) 4) + c1W * VSq (B.w D σ) 2

/-- The pointwise majorant jet vector: `V_m²` for `m ≠ 3`, `J₃(σ)` at `m = 3`. -/
def Vf (B : BSData) (D : SlowData) (σ : ℝ) (m : ℕ) : ℝ := if m = 3 then J3f B D σ else VSq (B.w D σ) m

/-- The time-integrated jet vector: `J^e_m` for `m ≠ 3`, `√(J^e_2 J^e_4) + c₁J^e_2` at `m = 3`. -/
def Jx (γ : ℝ) (m : ℕ) : ℝ := if m = 3 then √(Je γ 2 * Je γ 4) + c1W * Je γ 2 else Je γ m

theorem c1W_nonneg : (0 : ℝ) ≤ c1W := by unfold c1W; norm_num

theorem VSq3_le (h : SAHypT S D B τ' N2) {σ : ℝ} (hσ : σ ∈ Icc B.τ₁ τ') : VSq (B.w D σ) 3 ≤ J3f B D σ := by
  have := h.interp σ hσ 3 (by simp)
  unfold J3f; rw [← Real.sqrt_mul (VSq_nonneg _ _)]; simpa using this

/-! ### Cauchy–Schwarz in time for `√X√Y` -/

theorem int_sqrt_mul_le {F G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b) :
    (∫ x in a..b, √(F x) * √(G x)) ≤ √(∫ x in a..b, F x) * √(∫ x in a..b, G x) := by
  have hFG := ii_sqrt_mul hab hF0 hG0 hF hG
  have h1 : IntervalIntegrable (fun x => (1 : ℝ) * √(F x) ^ 2) volume a b := by
    simpa [Real.sq_sqrt (hF0 _)] using hF
  have h2 : IntervalIntegrable (fun x => (1 : ℝ) * √(G x) ^ 2) volume a b := by
    simpa [Real.sq_sqrt (hG0 _)] using hG
  have h3 : IntervalIntegrable (fun x => (1 : ℝ) * |√(F x) * √(G x)|) volume a b := by
    simpa [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] using hFG
  have CS := Toolkit.integral_W_abs_mul_le_of_ii hab (fun _ _ => zero_le_one) h1 h2 h3
  simp only [one_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at CS
  have eF : K6.wl2 (fun _ => (1 : ℝ)) a b (fun x => √(F x)) = √(∫ x in a..b, F x) := by
    unfold K6.wl2; simp only [one_mul, Real.sq_sqrt (hF0 _)]
  have eG : K6.wl2 (fun _ => (1 : ℝ)) a b (fun x => √(G x)) = √(∫ x in a..b, G x) := by
    unfold K6.wl2; simp only [one_mul, Real.sq_sqrt (hG0 _)]
  rwa [eF, eG] at CS

/-- **Triple of `√X√Y`** from the triples `(X_d, X_d, ρX_d)`, `(Y_d, Y_d, ρY_d)`. -/
theorem tr_sqrt_mul {X Y : ℝ → ℝ} {γ τ₁ τ' Xd Yd ρ : ℝ} (hle : τ₁ ≤ τ') (hρ : 0 ≤ ρ)
    (hX0 : ∀ σ, 0 ≤ X σ) (hY0 : ∀ σ, 0 ≤ Y σ)
    (hXi : IntervalIntegrable X volume τ₁ τ') (hYi : IntervalIntegrable Y volume τ₁ τ')
    (hX : TrBound γ X τ₁ τ' Xd Xd (ρ * Xd)) (hY : TrBound γ Y τ₁ τ' Yd Yd (ρ * Yd)) :
    TrBound γ (fun σ => √(X σ) * √(Y σ)) τ₁ τ' (√Xd * √Yd) (√Xd * √Yd) (ρ * (√Xd * √Yd)) := by
  have hXd := trB_d_nonneg hle hX
  have hYd := trB_d_nonneg hle hY
  refine ⟨fun τ hτ => ?_, fun τa T hW => ?_⟩
  · have hsub : Icc τ₁ τ ⊆ Icc τ₁ τ' := Icc_subset_Icc le_rfl hτ.2
    have hec : ContinuousOn (fun σ => Real.exp (-(γ * (τ - σ)))) (uIcc τ₁ τ) := by fun_prop
    have iX := (Time.ii_mono hXi hle hτ.1 hsub).continuousOn_mul hec
    have iY := (Time.ii_mono hYi hle hτ.1 hsub).continuousOn_mul hec
    have e : damped γ (fun σ => √(X σ) * √(Y σ)) τ₁ τ
        = ∫ σ in τ₁..τ, √(Real.exp (-(γ * (τ - σ))) * X σ) * √(Real.exp (-(γ * (τ - σ))) * Y σ) := by
      unfold damped; congr 1; funext σ
      have he := (Real.exp_pos (-(γ * (τ - σ)))).le
      rw [Real.sqrt_mul he, Real.sqrt_mul he]
      have := Real.mul_self_sqrt he
      calc Real.exp (-(γ * (τ - σ))) * (√(X σ) * √(Y σ))
          = (√(Real.exp (-(γ * (τ - σ)))) * √(Real.exp (-(γ * (τ - σ))))) * (√(X σ) * √(Y σ)) := by rw [this]
        _ = _ := by ring
    rw [e]
    refine (int_sqrt_mul_le hτ.1 (fun σ => mul_nonneg (Real.exp_pos _).le (hX0 σ))
      (fun σ => mul_nonneg (Real.exp_pos _).le (hY0 σ)) iX iY).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt (hX.1 τ hτ)) (Real.sqrt_le_sqrt (hY.1 τ hτ)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  · have hsub := Time.window_sub hW
    have hT : τa ≤ τa + T := by linarith [hW.2.1]
    have hc := int_sqrt_mul_le hT hX0 hY0 (Time.ii_mono hXi hle hT hsub) (Time.ii_mono hYi hle hT hsub)
    have wX : (∫ σ in τa..τa + T, X σ) ≤ Xd * (1 + ρ * T) := by have := hX.2 τa T hW; nlinarith
    have wY : (∫ σ in τa..τa + T, Y σ) ≤ Yd * (1 + ρ * T) := by have := hY.2 τa T hW; nlinarith
    have h1T : 0 ≤ 1 + ρ * T := by have := mul_nonneg hρ hW.2.1; linarith
    have a1 : √(∫ σ in τa..τa + T, X σ) ≤ √Xd * √(1 + ρ * T) := by
      rw [← Real.sqrt_mul hXd]; exact Real.sqrt_le_sqrt wX
    have a2 : √(∫ σ in τa..τa + T, Y σ) ≤ √Yd * √(1 + ρ * T) := by
      rw [← Real.sqrt_mul hYd]; exact Real.sqrt_le_sqrt wY
    have := mul_le_mul a1 a2 (Real.sqrt_nonneg _) (by positivity)
    have hs : √(1 + ρ * T) * √(1 + ρ * T) = 1 + ρ * T := Real.mul_self_sqrt h1T
    calc _ ≤ _ := hc
      _ ≤ √Xd * √(1 + ρ * T) * (√Yd * √(1 + ρ * T)) := this
      _ = √Xd * √Yd * (√(1 + ρ * T) * √(1 + ρ * T)) := by ring
      _ = √Xd * √Yd + ρ * (√Xd * √Yd) * T := by rw [hs]; ring

/-- **The triple of `J₃(σ)`**: `(J₃ᵉ, J₃ᵉ, ρJ₃ᵉ)`. -/
theorem J3f_tr (h : SAHypT S D B τ' N2) {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hs2 : sm 2 ≤ ρ * (Jm 2 * (1 + kappaJ))) (hs4 : sm 4 ≤ ρ * (Jm 4 * (1 + kappaJ))) :
    IntervalIntegrable (J3f B D) volume B.τ₁ τ' ∧
    TrBound γ (J3f B D) B.τ₁ τ' (Jx γ 3) (Jx γ 3) (ρ * Jx γ 3) := by
  have hm2 : (2 : ℕ) ∈ ({0, 1, 2, 4} : Finset ℕ) := by simp
  have hm4 : (4 : ℕ) ∈ ({0, 1, 2, 4} : Finset ℕ) := by simp
  have t2 := hjw_tr_e h hm2 hγ hρ hs2
  have t4 := hjw_tr_e h hm4 hγ hρ hs4
  have tP := tr_sqrt_mul h.le hρ (fun σ => VSq_nonneg (B.w D σ) 2) (fun σ => VSq_nonneg (B.w D σ) 4)
    (VSqFun_ii h hm2) (VSqFun_ii h hm4) t2 t4
  have iP := ii_sqrt_mul h.le (fun σ => VSq_nonneg (B.w D σ) 2) (fun σ => VSq_nonneg (B.w D σ) 4)
    (VSqFun_ii h hm2) (VSqFun_ii h hm4)
  have tC := trB_smul c1W_nonneg t2
  have tS := Time.tr_add h.le iP ((VSqFun_ii h hm2).const_mul c1W) tP tC
  refine ⟨iP.add ((VSqFun_ii h hm2).const_mul c1W), ?_⟩
  have e : Jx γ 3 = √(Je γ 2 * Je γ 4) + c1W * Je γ 2 := by simp [Jx]
  rw [e, Real.sqrt_mul (Je_nonneg hγ hm2)]
  refine trB_mono tS le_rfl le_rfl (le_of_eq ?_)
  unfold Je; ring

/-! ### Minkowski in time, four terms -/

theorem tr_sq4 {X Y Z U : ℝ → ℝ} {γ τ₁ τ' Xd Yd Zd Ud P Q R T ρ : ℝ} (hle : τ₁ ≤ τ') (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hρ : 0 ≤ ρ) (hX0 : ∀ σ, 0 ≤ X σ) (hY0 : ∀ σ, 0 ≤ Y σ) (hZ0 : ∀ σ, 0 ≤ Z σ)
    (hU0 : ∀ σ, 0 ≤ U σ)
    (hXi : IntervalIntegrable X volume τ₁ τ') (hYi : IntervalIntegrable Y volume τ₁ τ')
    (hZi : IntervalIntegrable Z volume τ₁ τ') (hUi : IntervalIntegrable U volume τ₁ τ')
    (hX : TrBound γ X τ₁ τ' Xd Xd (ρ * Xd)) (hY : TrBound γ Y τ₁ τ' Yd Yd (ρ * Yd))
    (hZ : TrBound γ Z τ₁ τ' Zd Zd (ρ * Zd)) (hU : TrBound γ U τ₁ τ' Ud Ud (ρ * Ud)) :
    IntervalIntegrable (fun σ => (P * √(X σ) + Q * √(Y σ) + R * √(Z σ) + T * √(U σ)) ^ 2) volume τ₁ τ' ∧
    TrBound γ (fun σ => (P * √(X σ) + Q * √(Y σ) + R * √(Z σ) + T * √(U σ)) ^ 2) τ₁ τ'
      ((P * √Xd + Q * √Yd + R * √Zd + T * √Ud) ^ 2) ((P * √Xd + Q * √Yd + R * √Zd + T * √Ud) ^ 2)
      (ρ * (P * √Xd + Q * √Yd + R * √Zd + T * √Ud) ^ 2) := by
  obtain ⟨hWi, hWt⟩ := tr_sq3 hle hP hQ hR hρ hX0 hY0 hZ0 hXi hYi hZi hX hY hZ
  set W : ℝ → ℝ := fun σ => (P * √(X σ) + Q * √(Y σ) + R * √(Z σ)) ^ 2
  have hW0 : ∀ σ, 0 ≤ W σ := fun σ => sq_nonneg _
  have hsW : ∀ σ, √(W σ) = P * √(X σ) + Q * √(Y σ) + R * √(Z σ) := fun σ => Real.sqrt_sq (by positivity)
  have hWd0 : 0 ≤ P * √Xd + Q * √Yd + R * √Zd := by positivity
  have hT2 := tr_sq2 (p := 1) (q := T) hle zero_le_one hT hρ hW0 hU0 hWi hUi hWt hU
  rw [Real.sqrt_sq hWd0] at hT2
  have ef : (fun σ => (1 * √(W σ) + T * √(U σ)) ^ 2)
      = fun σ => (P * √(X σ) + Q * √(Y σ) + R * √(Z σ) + T * √(U σ)) ^ 2 := by
    funext σ; rw [hsW]; ring
  rw [ef, show (1 * (P * √Xd + Q * √Yd + R * √Zd) + T * √Ud) = P * √Xd + Q * √Yd + R * √Zd + T * √Ud by ring]
    at hT2
  refine ⟨?_, hT2⟩
  have eF : (fun σ => (P * √(X σ) + Q * √(Y σ) + R * √(Z σ) + T * √(U σ)) ^ 2)
      = fun σ => W σ + (2 * T) * (√(W σ) * √(U σ)) + T ^ 2 * U σ := by
    funext σ; rw [hsW]
    have hu := Real.sq_sqrt (hU0 σ)
    simp only [W]; linear_combination T ^ 2 * hu
  rw [eF]
  exact (hWi.add ((ii_sqrt_mul hle hW0 hU0 hWi hUi).const_mul _)).add (hUi.const_mul _)

/-! ### The general four-term `k = 3` combination -/

/-- `X₃, X₂, X₁, X₀` of the table `a` at a jet vector `J`. -/
def X3 (a J : ℕ → ℝ) : ℝ := 5 * (a 1 * J 1 + 3 * a 2 * J 2 + a 3 * J 3)
def X2 (a J : ℕ → ℝ) : ℝ := 2 * (a 1 * J 1 + a 2 * J 2)
def X1 (a J : ℕ → ℝ) : ℝ := a 1 * J 1
def X0 (a J : ℕ → ℝ) : ℝ := a 0 * J 0

/-- **Triple of `(q₃√X₃ + q₂√X₂ + q₁√X₁ + q₀√X₀)²`** along the majorant jets `Vf`, at the jets `Jx γ`. -/
theorem tr_comb4 (h : SAHypT S D B τ' N2) {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ))) (hs1 : sm 1 ≤ ρ * (Jm 1 * (1 + kappaJ)))
    (hs2 : sm 2 ≤ ρ * (Jm 2 * (1 + kappaJ))) (hs4 : sm 4 ≤ ρ * (Jm 4 * (1 + kappaJ)))
    {a : ℕ → ℝ} (ha0 : 0 ≤ a 0) (ha1 : 0 ≤ a 1) (ha2 : 0 ≤ a 2) (ha3 : 0 ≤ a 3) {q3 q2 q1 q0 : ℝ}
    (h3 : 0 ≤ q3) (h2 : 0 ≤ q2) (h1 : 0 ≤ q1) (h0 : 0 ≤ q0) :
    IntervalIntegrable (fun σ => (q3 * √(X3 a (Vf B D σ)) + q2 * √(X2 a (Vf B D σ)) + q1 * √(X1 a (Vf B D σ))
      + q0 * √(X0 a (Vf B D σ))) ^ 2) volume B.τ₁ τ' ∧
    TrBound γ (fun σ => (q3 * √(X3 a (Vf B D σ)) + q2 * √(X2 a (Vf B D σ)) + q1 * √(X1 a (Vf B D σ))
      + q0 * √(X0 a (Vf B D σ))) ^ 2) B.τ₁ τ'
      ((q3 * √(X3 a (Jx γ)) + q2 * √(X2 a (Jx γ)) + q1 * √(X1 a (Jx γ)) + q0 * √(X0 a (Jx γ))) ^ 2)
      ((q3 * √(X3 a (Jx γ)) + q2 * √(X2 a (Jx γ)) + q1 * √(X1 a (Jx γ)) + q0 * √(X0 a (Jx γ))) ^ 2)
      (ρ * (q3 * √(X3 a (Jx γ)) + q2 * √(X2 a (Jx γ)) + q1 * √(X1 a (Jx γ)) + q0 * √(X0 a (Jx γ))) ^ 2) := by
  have hm0 : (0 : ℕ) ∈ ({0, 1, 2, 4} : Finset ℕ) := by simp
  have hm1 : (1 : ℕ) ∈ ({0, 1, 2, 4} : Finset ℕ) := by simp
  have hm2 : (2 : ℕ) ∈ ({0, 1, 2, 4} : Finset ℕ) := by simp
  have v0 : ∀ σ, Vf B D σ 0 = VSq (B.w D σ) 0 := fun σ => by simp [Vf]
  have v1 : ∀ σ, Vf B D σ 1 = VSq (B.w D σ) 1 := fun σ => by simp [Vf]
  have v2 : ∀ σ, Vf B D σ 2 = VSq (B.w D σ) 2 := fun σ => by simp [Vf]
  have v3 : ∀ σ, Vf B D σ 3 = J3f B D σ := fun σ => by simp [Vf]
  have j0 : Jx γ 0 = Je γ 0 := by simp [Jx]
  have j1 : Jx γ 1 = Je γ 1 := by simp [Jx]
  have j2 : Jx γ 2 = Je γ 2 := by simp [Jx]
  have i0 := VSqFun_ii h hm0; have i1 := VSqFun_ii h hm1; have i2 := VSqFun_ii h hm2
  have t0 := hjw_tr_e h hm0 hγ hρ hs0; have t1 := hjw_tr_e h hm1 hγ hρ hs1; have t2 := hjw_tr_e h hm2 hγ hρ hs2
  obtain ⟨i3, t3⟩ := J3f_tr h hγ hρ hs2 hs4
  have J3n : ∀ σ, 0 ≤ J3f B D σ := fun σ => by
    unfold J3f; have := VSq_nonneg (B.w D σ) 2; have := c1W_nonneg; positivity
  -- the four inputs
  have iX3 : IntervalIntegrable (fun σ => X3 a (Vf B D σ)) volume B.τ₁ τ' := by
    simp only [X3, v1, v2, v3]
    exact (((i1.const_mul (a 1)).add (i2.const_mul (3 * a 2))).add (i3.const_mul (a 3))).const_mul 5
  have tX3 : TrBound γ (fun σ => X3 a (Vf B D σ)) B.τ₁ τ' (X3 a (Jx γ)) (X3 a (Jx γ)) (ρ * X3 a (Jx γ)) := by
    simp only [X3, v1, v2, v3, j1, j2]
    have h32 : 0 ≤ 3 * a 2 := by positivity
    have s1 := Time.tr_add h.le (i1.const_mul (a 1)) (i2.const_mul (3 * a 2)) (trB_smul ha1 t1) (trB_smul h32 t2)
    have s2 := Time.tr_add h.le ((i1.const_mul (a 1)).add (i2.const_mul (3 * a 2))) (i3.const_mul (a 3)) s1
      (trB_smul ha3 t3)
    have s3 := trB_smul (by norm_num : (0 : ℝ) ≤ 5) s2
    refine trB_mono s3 (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_) <;> (unfold Je; ring)
  have iX2 : IntervalIntegrable (fun σ => X2 a (Vf B D σ)) volume B.τ₁ τ' := by
    simp only [X2, v1, v2]; exact ((i1.const_mul _).add (i2.const_mul _)).const_mul 2
  have tX2 : TrBound γ (fun σ => X2 a (Vf B D σ)) B.τ₁ τ' (X2 a (Jx γ)) (X2 a (Jx γ)) (ρ * X2 a (Jx γ)) := by
    simp only [X2, v1, v2, j1, j2]
    have s1 := Time.tr_add h.le (i1.const_mul _) (i2.const_mul _) (trB_smul ha1 t1) (trB_smul ha2 t2)
    refine trB_mono (trB_smul (by norm_num : (0 : ℝ) ≤ 2) s1) (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_) <;>
      (unfold Je; ring)
  have iX1 : IntervalIntegrable (fun σ => X1 a (Vf B D σ)) volume B.τ₁ τ' := by
    simp only [X1, v1]; exact i1.const_mul _
  have tX1 : TrBound γ (fun σ => X1 a (Vf B D σ)) B.τ₁ τ' (X1 a (Jx γ)) (X1 a (Jx γ)) (ρ * X1 a (Jx γ)) := by
    simp only [X1, v1, j1]
    refine trB_mono (trB_smul ha1 t1) le_rfl le_rfl (le_of_eq ?_); unfold Je; ring
  have iX0 : IntervalIntegrable (fun σ => X0 a (Vf B D σ)) volume B.τ₁ τ' := by
    simp only [X0, v0]; exact i0.const_mul _
  have tX0 : TrBound γ (fun σ => X0 a (Vf B D σ)) B.τ₁ τ' (X0 a (Jx γ)) (X0 a (Jx γ)) (ρ * X0 a (Jx γ)) := by
    simp only [X0, v0, j0]
    refine trB_mono (trB_smul ha0 t0) le_rfl le_rfl (le_of_eq ?_); unfold Je; ring
  have n3 : ∀ σ, 0 ≤ X3 a (Vf B D σ) := fun σ => by
    simp only [X3, v1, v2, v3]; have := VSq_nonneg (B.w D σ) 1; have := VSq_nonneg (B.w D σ) 2
    have := J3n σ; positivity
  have n2 : ∀ σ, 0 ≤ X2 a (Vf B D σ) := fun σ => by
    simp only [X2, v1, v2]; have := VSq_nonneg (B.w D σ) 1; have := VSq_nonneg (B.w D σ) 2; positivity
  have n1 : ∀ σ, 0 ≤ X1 a (Vf B D σ) := fun σ => by simp only [X1, v1]; exact mul_nonneg ha1 (VSq_nonneg _ _)
  have n0 : ∀ σ, 0 ≤ X0 a (Vf B D σ) := fun σ => by simp only [X0, v0]; exact mul_nonneg ha0 (VSq_nonneg _ _)
  exact tr_sq4 h.le h3 h2 h1 h0 hρ n3 n2 n1 n0 iX3 iX2 iX1 iX0 tX3 tX2 tX1 tX0

/-! ### `convK` and `convWg` in the four-term form -/

theorem convK2_comb {a J G : ℕ → ℝ} :
    convK a J G 2 = (0 * √(X3 a J) + (1 + G 0) * √(X2 a J) + 2 * G 1 * √(X1 a J) + G 2 * √(X0 a J)) ^ 2 := by
  rw [convK_two_eq]; simp only [X2, X1, X0]; ring

theorem convK3_comb {a J G : ℕ → ℝ} :
    convK a J G 3 = ((1 + G 0) * √(X3 a J) + 3 * G 1 * √(X2 a J) + 3 * G 2 * √(X1 a J) + G 3 * √(X0 a J)) ^ 2 := by
  rw [convK_three_eq]; simp only [X3, X2, X1, X0]

theorem convWg3_comb {ρ b22 b32 b33 : ℝ} {a J G : ℕ → ℝ} (hG : ∀ i, 0 ≤ G i) :
    convWg ρ b22 b32 b33 a J G 3 = (1 + ρ) *
      (((1 + b33) * (1 + G 0)) * √(X3 a J) + ((1 + b33) * (3 * G 1) + b32 * (1 + G 0)) * √(X2 a J)
        + ((1 + b33) * (3 * G 2) + b32 * (2 * G 1)) * √(X1 a J) + ((1 + b33) * G 3 + b32 * G 2) * √(X0 a J)) ^ 2 := by
  rw [convWg_three_eq, sqrt_convK_three hG, sqrt_convK_two hG]
  simp only [X3, X2, X1, X0]
  ring

/-! ### Monotonicity in `J₃` -/

theorem X3_mono {a J J' : ℕ → ℝ} (ha3 : 0 ≤ a 3) (h1 : J 1 = J' 1) (h2 : J 2 = J' 2) (h3 : J 3 ≤ J' 3) :
    √(X3 a J) ≤ √(X3 a J') := by
  apply Real.sqrt_le_sqrt; unfold X3; rw [h1, h2]; nlinarith [mul_le_mul_of_nonneg_left h3 ha3]

/-- **The `k = 3` ramp triple** (`cv(3, tab)`, true reading): `rampG F 3` has the triple
`((1+η)tw + (1+η⁻¹)td/γ, (1+η)tw, (1+η)ρtw + (1+η⁻¹)td)` with `tw = convWg(tab; Jx γ)₃`. -/
theorem ramp_tr3 (h : SAHypT S D B τ' N2) (hNS : NumD1.NumSliver) {F : ℝ → ℝ} {tab : ℕ → ℝ}
    (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) (hFc : ContinuousOn F (Icc (14 : ℝ) 28))
    (htab : ∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ 3 → F y * y ^ (2 * (m : ℤ) - 1) / wW (y + yShift) ≤ tab m)
    (ht0 : 0 ≤ tab 0) (ht1 : 0 ≤ tab 1) (ht2 : 0 ≤ tab 2) (ht3 : 0 ≤ tab 3) {η γ ρ : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hρ : 0 ≤ ρ) (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ))) (hs1 : sm 1 ≤ ρ * (Jm 1 * (1 + kappaJ)))
    (hs2 : sm 2 ≤ ρ * (Jm 2 * (1 + kappaJ))) (hs4 : sm 4 ≤ ρ * (Jm 4 * (1 + kappaJ))) :
    TrBound γ (rampG B F 3) B.τ₁ τ'
      ((1 + η) * convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (Jx γ) NumD1.Glit 3
        + (1 + η⁻¹) * convDg (rhoT (-S.sigmaTip)) dW XRamp tab 3 / γ)
      ((1 + η) * convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (Jx γ) NumD1.Glit 3)
      ((1 + η) * ρ * convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (Jx γ) NumD1.Glit 3
        + (1 + η⁻¹) * convDg (rhoT (-S.sigmaTip)) dW XRamp tab 3) := by
  have hρc := rhoT_one_nonneg (-S.sigmaTip)
  have hG : ∀ i, 0 ≤ NumD1.Glit i := Glit_nonneg
  have hb32 : (0 : ℝ) ≤ b32R := by unfold b32R; norm_num
  have hb33 : (0 : ℝ) ≤ b33R := by unfold b33R; norm_num
  have := hG 0; have := hG 1; have := hG 2; have := hG 3
  set Q3 := (1 + b33R) * (1 + NumD1.Glit 0)
  set Q2 := (1 + b33R) * (3 * NumD1.Glit 1) + b32R * (1 + NumD1.Glit 0)
  set Q1 := (1 + b33R) * (3 * NumD1.Glit 2) + b32R * (2 * NumD1.Glit 1)
  set Q0 := (1 + b33R) * NumD1.Glit 3 + b32R * NumD1.Glit 2
  obtain ⟨hwi0, hw0⟩ := tr_comb4 h hγ hρ hs0 hs1 hs2 hs4 ht0 ht1 ht2 ht3 (a := tab) (q3 := Q3) (q2 := Q2) (q1 := Q1)
    (q0 := Q0) (by positivity) (by positivity) (by positivity) (by positivity)
  have hw1 := trB_smul hρc hw0
  have hwi1 := hwi0.const_mul (1 + rhoT (-S.sigmaTip))
  have ew : (fun σ => (1 + rhoT (-S.sigmaTip)) * (Q3 * √(X3 tab (Vf B D σ)) + Q2 * √(X2 tab (Vf B D σ))
      + Q1 * √(X1 tab (Vf B D σ)) + Q0 * √(X0 tab (Vf B D σ))) ^ 2)
      = fun σ => convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (Vf B D σ) NumD1.Glit 3 :=
    funext fun σ => (convWg3_comb hG).symm
  have ed : (1 + rhoT (-S.sigmaTip)) * (Q3 * √(X3 tab (Jx γ)) + Q2 * √(X2 tab (Jx γ)) + Q1 * √(X1 tab (Jx γ))
      + Q0 * √(X0 tab (Jx γ))) ^ 2 = convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (Jx γ) NumD1.Glit 3 :=
    (convWg3_comb hG).symm
  rw [ew] at hw1 hwi1
  rw [ed, show (1 + rhoT (-S.sigmaTip)) * (ρ * (Q3 * √(X3 tab (Jx γ)) + Q2 * √(X2 tab (Jx γ))
      + Q1 * √(X1 tab (Jx γ)) + Q0 * √(X0 tab (Jx γ))) ^ 2)
      = ρ * ((1 + rhoT (-S.sigmaTip)) * (Q3 * √(X3 tab (Jx γ)) + Q2 * √(X2 tab (Jx γ)) + Q1 * √(X1 tab (Jx γ))
      + Q0 * √(X0 tab (Jx γ))) ^ 2) by ring, ed] at hw1
  refine Time.tr_quad h.le hγ hη (convDg_nonneg _ _ _) hwi1
    ((rampG_continuousOn h hFc 3).intervalIntegrable_of_Icc h.le) (fun σ hσ => ?_) hw1
  have hG3 : ∀ i : ℕ, i ≤ (3 : Fin 4) → ∀ σ ∈ Icc (14 - eR) (28 + ws19),
      |sDer i (fun σ' => (Step3.zeta (σ' + -S.sigmaTip))⁻¹) (Real.log σ) - (if i = 0 then 1 else 0)|
        ≤ NumD1.Glit i :=
    fun i hi => NumD1.sliver_link_tip hNS h.tip i (hi.trans (by decide))
  have hc := conv_true_of_SAHypT h hσ 3 F tab NumD1.Glit η hF0 hFc htab hG3 hη
  have hη1 : 0 ≤ 1 + η := by linarith
  suffices hW : convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (fun m => VSq (B.w D σ) m) NumD1.Glit 3
      ≤ convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (Vf B D σ) NumD1.Glit 3 from
    hc.trans (add_le_add (mul_le_mul_of_nonneg_left hW hη1) le_rfl)
  rw [convWg3_comb hG, convWg3_comb hG]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) hρc
  have e1 : (fun m => VSq (B.w D σ) m) 1 = Vf B D σ 1 := by simp [Vf]
  have e2 : (fun m => VSq (B.w D σ) m) 2 = Vf B D σ 2 := by simp [Vf]
  have e3 : (fun m => VSq (B.w D σ) m) 3 ≤ Vf B D σ 3 := by simp only [Vf]; simpa using VSq3_le h hσ
  have hx3 := X3_mono ht3 e1 e2 e3
  have hx2 : X2 tab (fun m => VSq (B.w D σ) m) = X2 tab (Vf B D σ) := by simp [X2, Vf]
  have hx1 : X1 tab (fun m => VSq (B.w D σ) m) = X1 tab (Vf B D σ) := by simp [X1, Vf]
  have hx0 : X0 tab (fun m => VSq (B.w D σ) m) = X0 tab (Vf B D σ) := by simp [X0, Vf]
  rw [hx2, hx1, hx0]
  have hQ3 : 0 ≤ Q3 := by positivity
  have := mul_le_mul_of_nonneg_left hx3 hQ3
  linarith

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.S.tr_sq4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tr_sq4
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.S.tr_comb4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tr_comb4
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.S.ramp_tr3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ramp_tr3

end CWFlow.Hairclip.Step3.SA.D1.Asm2.S
