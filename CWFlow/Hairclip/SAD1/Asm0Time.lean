import CWFlow.Hairclip.SAD1.Asm0Main
import CWFlow.Hairclip.SAD1.TimeInt
import CWFlow.Hairclip.SAD1.ConvTrue
import CWFlow.Hairclip.Toolkit2.LayerCake

/-!
# D1_ASM: time integration of the ramp data terms (unit U11, levels 0 and 1, quadratic terms `k ≤ 1`)

Records `writeup/lean_wp/D1_ASM/`. New file; nothing existing is edited.

The chain (`assembly_rep.py:100–116, 133–152`) turns every quadratic ramp density `∫_ramp F z_k²` into a source triple
`Tr(d, c, s)` (damped value at rate `γ′`, window constant, window slope) by

`cv(k, tab) = trq(convW_k(tab; J^e), convD_k(tab), γ′, ρ)`, `J^e_m = J_m(1+κ_J) + s_m/γ′`, `ρ ≥ s_m/(J_m(1+κ_J))`.

Here, in Lean (generic in the table `tab`, the rate `γ`, `η`, `ρ`):

* `trB_mono`, `trB_smul`: monotonicity and scaling of `Time.TrBound`;
* `hjw_tr`: H-J-W (`SAHypT.hjw`) + Corollary A:cor:exp (`Toolkit2.exp_window_le`): `V_m²` has the triple
  `(J_m(1+κ_J) + s_m/γ, J_m(1+κ_J), s_m)`, `m ∈ {0,1,2,4}`; `hjw_tr_e`: the chain's form `(J^e, J^e, ρJ^e)`;
* `int_sq_comb`, `tr_sq2`: Minkowski in time for `(p√X + q√Y)²` (Cauchy–Schwarz in `σ`);
* `convWg_zero`, `convWg_one`: the conversion `convWg` at `k = 0, 1` in closed form (no `β` terms at `k ≤ 1`);
* `convW_tr0`, `convW_tr1`: the `w`-part triple `(tw, tw, ρ tw)`, `tw = convWg(J^e)`, at `k = 0, 1`;
* `rampG_continuousOn`: continuity in `τ` of `∫_ramp F(e^s) z_k²` (jets on the closed rectangle);
* `ramp_tr`: **the chain's `cv(k, tab)`**: under `SAHypT` and `NumSliver`, the density `∫_ramp F z_k²` has the triple
  `((1+η)tw + (1+η⁻¹)td/γ, (1+η)tw, (1+η)ρ tw + (1+η⁻¹)td)`, `td = convDg(tab)` (Lemma A:lem:conv,
  `conv_true_of_SAHypT`, + `Time.tr_quad`); `ramp_tr0`, `ramp_tr1`: with the `w`-part discharged at `k = 0, 1`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm0

open Time (TrBound)
open CWFlow.Hairclip.K6 (wl2)
open Conv TR

/-! ### Generic `TrBound` calculus -/

theorem trB_mono {γ : ℝ} {g : ℝ → ℝ} {τ₁ τ' d c s d' c' s' : ℝ} (h : TrBound γ g τ₁ τ' d c s)
    (hd : d ≤ d') (hc : c ≤ c') (hs : s ≤ s') : TrBound γ g τ₁ τ' d' c' s' :=
  ⟨fun τ hτ => (h.1 τ hτ).trans hd, fun τa T hW =>
    (h.2 τa T hW).trans (add_le_add hc (mul_le_mul_of_nonneg_right hs hW.2.1))⟩

theorem trB_smul {γ A : ℝ} {g : ℝ → ℝ} {τ₁ τ' d c s : ℝ} (hA : 0 ≤ A) (h : TrBound γ g τ₁ τ' d c s) :
    TrBound γ (fun σ => A * g σ) τ₁ τ' (A * d) (A * c) (A * s) := by
  refine ⟨fun τ hτ => ?_, fun τa T hW => ?_⟩
  · have e : damped γ (fun σ => A * g σ) τ₁ τ = A * damped γ g τ₁ τ := by
      unfold damped; rw [← intervalIntegral.integral_const_mul]; congr 1; funext σ; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (h.1 τ hτ) hA
  · rw [intervalIntegral.integral_const_mul]
    have := mul_le_mul_of_nonneg_left (h.2 τa T hW) hA
    linarith

theorem trB_d_nonneg {γ : ℝ} {g : ℝ → ℝ} {τ₁ τ' d c s : ℝ} (hle : τ₁ ≤ τ') (h : TrBound γ g τ₁ τ' d c s) :
    0 ≤ d := by
  have := h.1 τ₁ (left_mem_Icc.2 hle)
  simpa [damped] using this

/-! ### H-J-W as a source triple -/

theorem sm_nonneg {m : ℕ} (hm : m ∈ ({0, 1, 2, 4} : Finset ℕ)) : 0 ≤ sm m := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> norm_num [sm, s0, s1, s2, s4]

theorem Jm_nonneg {m : ℕ} (hm : m ∈ ({0, 1, 2, 4} : Finset ℕ)) : 0 ≤ Jm m := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> norm_num [Jm, J0, J1, J2, J4]

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- **H-J-W + Corollary A:cor:exp**: `V_m²` has the triple `(J_m(1+κ_J) + s_m/γ, J_m(1+κ_J), s_m)`. -/
theorem hjw_tr (h : SAHypT S D B τ' N2) {m : ℕ} (hm : m ∈ ({0, 1, 2, 4} : Finset ℕ)) {γ : ℝ} (hγ : 0 < γ) :
    TrBound γ (fun σ => VSq (B.w D σ) m) B.τ₁ τ' (Jm m * (1 + kappaJ) + sm m / γ) (Jm m * (1 + kappaJ)) (sm m) := by
  refine ⟨fun τ hτ => ?_, fun τa T hW => h.hjw m hm τa T hW⟩
  have hV : IntervalIntegrable (fun σ => VSq (B.w D σ) m) volume B.τ₁ τ :=
    Time.ii_mono (h.hjw_int m hm) h.le hτ.1 (Icc_subset_Icc le_rfl hτ.2)
  exact Toolkit2.exp_window_le hτ.1 hγ (sm_nonneg hm) hV fun τa T h1 h2 h3 =>
    h.hjw m hm τa T ⟨h1, h2, h3.trans hτ.2⟩

/-- The chain's `(J^e, J^e, ρJ^e)` form, `J^e = J_m(1+κ_J) + s_m/γ`, for any `ρ` with `s_m ≤ ρ J_m(1+κ_J)`. -/
theorem hjw_tr_e (h : SAHypT S D B τ' N2) {m : ℕ} (hm : m ∈ ({0, 1, 2, 4} : Finset ℕ)) {γ ρ : ℝ} (hγ : 0 < γ)
    (hρ : 0 ≤ ρ) (hs : sm m ≤ ρ * (Jm m * (1 + kappaJ))) :
    TrBound γ (fun σ => VSq (B.w D σ) m) B.τ₁ τ' (Jm m * (1 + kappaJ) + sm m / γ)
      (Jm m * (1 + kappaJ) + sm m / γ) (ρ * (Jm m * (1 + kappaJ) + sm m / γ)) := by
  have h0 : 0 ≤ sm m / γ := div_nonneg (sm_nonneg hm) hγ.le
  refine trB_mono (hjw_tr h hm hγ) le_rfl (by linarith) ?_
  have := mul_le_mul_of_nonneg_left h0 hρ
  nlinarith

/-! ### Minkowski in time -/

theorem ii_sqrt_mul {F G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b) :
    IntervalIntegrable (fun x => √(F x) * √(G x)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hF hG ⊢
  refine Integrable.mono' ((hF.add hG).div_const 2) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (Real.continuous_sqrt.comp_aestronglyMeasurable hF.aestronglyMeasurable).mul
      (Real.continuous_sqrt.comp_aestronglyMeasurable hG.aestronglyMeasurable)
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have h1 := Real.sq_sqrt (hF0 x); have h2 := Real.sq_sqrt (hG0 x)
    show √(F x) * √(G x) ≤ (F x + G x) / 2
    nlinarith [sq_nonneg (√(F x) - √(G x))]

/-- `∫(p√F + q√G)² ≤ (p√∫F + q√∫G)²` for `F, G ≥ 0` integrable, `p, q ≥ 0`. -/
theorem int_sq_comb {F G : ℝ → ℝ} {a b p q : ℝ} (hab : a ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b) :
    (∫ x in a..b, (p * √(F x) + q * √(G x)) ^ 2) ≤ (p * √(∫ x in a..b, F x) + q * √(∫ x in a..b, G x)) ^ 2 := by
  have hFG := ii_sqrt_mul hab hF0 hG0 hF hG
  have e : (fun x => (p * √(F x) + q * √(G x)) ^ 2)
      = fun x => p ^ 2 * F x + (2 * p * q) * (√(F x) * √(G x)) + q ^ 2 * G x := by
    funext x; rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (hF0 x), Real.sq_sqrt (hG0 x)]; ring
  rw [e, intervalIntegral.integral_add ((hF.const_mul _).add (hFG.const_mul _)) (hG.const_mul _),
    intervalIntegral.integral_add (hF.const_mul _) (hFG.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- Cauchy–Schwarz
  have h1 : IntervalIntegrable (fun x => (1 : ℝ) * √(F x) ^ 2) volume a b := by
    simpa [Real.sq_sqrt (hF0 _)] using hF
  have h2 : IntervalIntegrable (fun x => (1 : ℝ) * √(G x) ^ 2) volume a b := by
    simpa [Real.sq_sqrt (hG0 _)] using hG
  have h3 : IntervalIntegrable (fun x => (1 : ℝ) * |√(F x) * √(G x)|) volume a b := by
    simpa [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] using hFG
  have CS := Toolkit.integral_W_abs_mul_le_of_ii hab (fun _ _ => zero_le_one) h1 h2 h3
  simp only [one_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at CS
  have eF : wl2 (fun _ => (1 : ℝ)) a b (fun x => √(F x)) = √(∫ x in a..b, F x) := by
    unfold wl2; simp only [one_mul, Real.sq_sqrt (hF0 _)]
  have eG : wl2 (fun _ => (1 : ℝ)) a b (fun x => √(G x)) = √(∫ x in a..b, G x) := by
    unfold wl2; simp only [one_mul, Real.sq_sqrt (hG0 _)]
  rw [eF, eG] at CS
  have iF0 : 0 ≤ ∫ x in a..b, F x := intervalIntegral.integral_nonneg hab fun x _ => hF0 x
  have iG0 : 0 ≤ ∫ x in a..b, G x := intervalIntegral.integral_nonneg hab fun x _ => hG0 x
  have sF := Real.sq_sqrt iF0; have sG := Real.sq_sqrt iG0
  have hpq : 0 ≤ 2 * p * q := by positivity
  have := mul_le_mul_of_nonneg_left CS hpq
  nlinarith

/-- **Minkowski in time**: `(p√X + q√Y)²` from the triples `(X_d, X_d, ρX_d)`, `(Y_d, Y_d, ρY_d)`. -/
theorem tr_sq2 {X Y : ℝ → ℝ} {γ τ₁ τ' Xd Yd p q ρ : ℝ} (hle : τ₁ ≤ τ') (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hρ : 0 ≤ ρ) (hX0 : ∀ σ, 0 ≤ X σ) (hY0 : ∀ σ, 0 ≤ Y σ)
    (hXi : IntervalIntegrable X volume τ₁ τ') (hYi : IntervalIntegrable Y volume τ₁ τ')
    (hX : TrBound γ X τ₁ τ' Xd Xd (ρ * Xd)) (hY : TrBound γ Y τ₁ τ' Yd Yd (ρ * Yd)) :
    TrBound γ (fun σ => (p * √(X σ) + q * √(Y σ)) ^ 2) τ₁ τ' ((p * √Xd + q * √Yd) ^ 2)
      ((p * √Xd + q * √Yd) ^ 2) (ρ * (p * √Xd + q * √Yd) ^ 2) := by
  have hXd := trB_d_nonneg hle hX
  have hYd := trB_d_nonneg hle hY
  refine ⟨fun τ hτ => ?_, fun τa T hW => ?_⟩
  · have hsub : Icc τ₁ τ ⊆ Icc τ₁ τ' := Icc_subset_Icc le_rfl hτ.2
    have hec : ContinuousOn (fun σ => Real.exp (-(γ * (τ - σ)))) (uIcc τ₁ τ) := by fun_prop
    have iX := (Time.ii_mono hXi hle hτ.1 hsub).continuousOn_mul hec
    have iY := (Time.ii_mono hYi hle hτ.1 hsub).continuousOn_mul hec
    have e : damped γ (fun σ => (p * √(X σ) + q * √(Y σ)) ^ 2) τ₁ τ
        = ∫ σ in τ₁..τ, (p * √(Real.exp (-(γ * (τ - σ))) * X σ) + q * √(Real.exp (-(γ * (τ - σ))) * Y σ)) ^ 2 := by
      unfold damped; congr 1; funext σ
      have he := (Real.exp_pos (-(γ * (τ - σ)))).le
      rw [Real.sqrt_mul he, Real.sqrt_mul he]
      have := Real.sq_sqrt he
      calc Real.exp (-(γ * (τ - σ))) * (p * √(X σ) + q * √(Y σ)) ^ 2
          = √(Real.exp (-(γ * (τ - σ)))) ^ 2 * (p * √(X σ) + q * √(Y σ)) ^ 2 := by rw [this]
        _ = _ := by ring
    rw [e]
    have hc := int_sq_comb (F := fun σ => Real.exp (-(γ * (τ - σ))) * X σ)
      (G := fun σ => Real.exp (-(γ * (τ - σ))) * Y σ) hτ.1 hp hq
      (fun σ => mul_nonneg (Real.exp_pos _).le (hX0 σ)) (fun σ => mul_nonneg (Real.exp_pos _).le (hY0 σ)) iX iY
    refine hc.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have dX : (∫ σ in τ₁..τ, Real.exp (-(γ * (τ - σ))) * X σ) ≤ Xd := hX.1 τ hτ
    have dY : (∫ σ in τ₁..τ, Real.exp (-(γ * (τ - σ))) * Y σ) ≤ Yd := hY.1 τ hτ
    gcongr
  · have hsub := Time.window_sub hW
    have hT : τa ≤ τa + T := by linarith [hW.2.1]
    have hc := int_sq_comb hT hp hq hX0 hY0 (Time.ii_mono hXi hle hT hsub) (Time.ii_mono hYi hle hT hsub)
    have wX : (∫ σ in τa..τa + T, X σ) ≤ Xd * (1 + ρ * T) := by have := hX.2 τa T hW; nlinarith
    have wY : (∫ σ in τa..τa + T, Y σ) ≤ Yd * (1 + ρ * T) := by have := hY.2 τa T hW; nlinarith
    have h1T : 0 ≤ 1 + ρ * T := by have := mul_nonneg hρ hW.2.1; linarith
    have key : (p * √(∫ σ in τa..τa + T, X σ) + q * √(∫ σ in τa..τa + T, Y σ))
        ≤ √(1 + ρ * T) * (p * √Xd + q * √Yd) := by
      have a1 : √(∫ σ in τa..τa + T, X σ) ≤ √Xd * √(1 + ρ * T) := by
        rw [← Real.sqrt_mul hXd]; exact Real.sqrt_le_sqrt wX
      have a2 : √(∫ σ in τa..τa + T, Y σ) ≤ √Yd * √(1 + ρ * T) := by
        rw [← Real.sqrt_mul hYd]; exact Real.sqrt_le_sqrt wY
      have := mul_le_mul_of_nonneg_left a1 hp
      have := mul_le_mul_of_nonneg_left a2 hq
      nlinarith
    have hsq := pow_le_pow_left₀ (by positivity) key 2
    rw [mul_pow, Real.sq_sqrt h1T] at hsq
    calc _ ≤ _ := hc
      _ ≤ (1 + ρ * T) * (p * √Xd + q * √Yd) ^ 2 := hsq
      _ = (p * √Xd + q * √Yd) ^ 2 + ρ * (p * √Xd + q * √Yd) ^ 2 * T := by ring

/-! ### `convWg` at `k = 0, 1` -/

theorem betaKg_zero_left (b22 b32 b33 : ℝ) (i : ℕ) : betaKg b22 b32 b33 0 i = 0 := by
  rcases i with _ | _ | _ | _ | i <;> rfl

theorem betaKg_one_left (b22 b32 b33 : ℝ) (i : ℕ) : betaKg b22 b32 b33 1 i = 0 := by
  rcases i with _ | _ | _ | _ | i <;> rfl

theorem convWg_zero (ρ b22 b32 b33 : ℝ) (a J G : ℕ → ℝ) (hG : 0 ≤ G 0) (h0 : 0 ≤ a 0 * J 0) :
    convWg ρ b22 b32 b33 a J G 0 = (1 + ρ) * ((1 + G 0) ^ 2 * (a 0 * J 0)) := by
  have e0 : convK a J G 0 = ((1 + G 0) * √(a 0 * J 0)) ^ 2 := by
    unfold convK; simp [convBase]; ring
  unfold convWg
  rw [e0]
  simp only [betaKg_zero_left, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Real.sqrt_sq (mul_nonneg (by linarith) (Real.sqrt_nonneg _)), mul_pow, Real.sq_sqrt h0]

theorem convBase_one (a J : ℕ → ℝ) : convBase a J 1 = a 1 * J 1 := by
  unfold convBase; simp [bell, stir]

theorem convWg_one (ρ b22 b32 b33 : ℝ) (a J G : ℕ → ℝ) (hG0 : 0 ≤ G 0) (hG1 : 0 ≤ G 1)
    (_h0 : 0 ≤ a 0 * J 0) (_h1 : 0 ≤ a 1 * J 1) :
    convWg ρ b22 b32 b33 a J G 1 = (1 + ρ) * ((1 + G 0) * √(a 1 * J 1) + G 1 * √(a 0 * J 0)) ^ 2 := by
  have e1 : convK a J G 1 = ((1 + G 0) * √(a 1 * J 1) + G 1 * √(a 0 * J 0)) ^ 2 := by
    unfold convK
    rw [Finset.sum_range_succ, Finset.sum_range_one, convBase_one]
    have e0 : convBase a J 0 = a 0 * J 0 := by unfold convBase; simp
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, e0]
    ring
  unfold convWg
  rw [e1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, betaKg_one_left, zero_mul, add_zero]
  rw [Real.sqrt_sq (by positivity)]

/-! ### The `w`-part triples at `k = 0, 1` -/

/-- `J^e_m = J_m(1+κ_J) + s_m/γ` (chain `Je`). -/
def Je (γ : ℝ) (m : ℕ) : ℝ := Jm m * (1 + kappaJ) + sm m / γ

theorem kappaJ_nonneg : 0 ≤ kappaJ := by unfold kappaJ; norm_num

theorem Je_nonneg {γ : ℝ} (hγ : 0 < γ) {m : ℕ} (hm : m ∈ ({0, 1, 2, 4} : Finset ℕ)) : 0 ≤ Je γ m :=
  add_nonneg (mul_nonneg (Jm_nonneg hm) (by linarith [kappaJ_nonneg])) (div_nonneg (sm_nonneg hm) hγ.le)

theorem VSqFun_ii (h : SAHypT S D B τ' N2) {m : ℕ} (hm : m ∈ ({0, 1, 2, 4} : Finset ℕ)) :
    IntervalIntegrable (fun σ => VSq (B.w D σ) m) volume B.τ₁ τ' := h.hjw_int m hm

/-- **`w`-part at `k = 0`**: `σ ↦ convWg(tab; V²(σ))` has the triple `(tw, tw, ρ tw)`, `tw = convWg(tab; J^e)`. -/
theorem convW_tr0 (h : SAHypT S D B τ' N2) {ρc γ ρ : ℝ} {tab G : ℕ → ℝ} (hρc : 0 ≤ 1 + ρc) (hγ : 0 < γ)
    (hρ : 0 ≤ ρ) (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ))) (ht0 : 0 ≤ tab 0) (hG0 : 0 ≤ G 0) :
    TrBound γ (fun σ => convWg ρc b22R b32R b33R tab (fun m => VSq (B.w D σ) m) G 0) B.τ₁ τ'
      (convWg ρc b22R b32R b33R tab (Je γ) G 0) (convWg ρc b22R b32R b33R tab (Je γ) G 0)
      (ρ * convWg ρc b22R b32R b33R tab (Je γ) G 0) := by
  have hm : (0 : ℕ) ∈ ({0, 1, 2, 4} : Finset ℕ) := by simp
  have eW : (fun σ => convWg ρc b22R b32R b33R tab (fun m => VSq (B.w D σ) m) G 0)
      = fun σ => ((1 + ρc) * ((1 + G 0) ^ 2 * tab 0)) * VSq (B.w D σ) 0 := by
    funext σ; rw [convWg_zero _ _ _ _ _ _ _ hG0 (mul_nonneg ht0 (VSq_nonneg _ _))]; ring
  have eT : convWg ρc b22R b32R b33R tab (Je γ) G 0 = ((1 + ρc) * ((1 + G 0) ^ 2 * tab 0)) * Je γ 0 := by
    rw [convWg_zero _ _ _ _ _ _ _ hG0 (mul_nonneg ht0 (Je_nonneg hγ hm))]; ring
  rw [eW, eT]
  have := trB_smul (A := (1 + ρc) * ((1 + G 0) ^ 2 * tab 0)) (by positivity) (hjw_tr_e h hm hγ hρ hs0)
  simpa only [Je, mul_left_comm] using this

/-- **`w`-part at `k = 1`**. -/
theorem convW_tr1 (h : SAHypT S D B τ' N2) {ρc γ ρ : ℝ} {tab G : ℕ → ℝ} (hρc : 0 ≤ 1 + ρc) (hγ : 0 < γ)
    (hρ : 0 ≤ ρ) (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ))) (hs1 : sm 1 ≤ ρ * (Jm 1 * (1 + kappaJ)))
    (ht0 : 0 ≤ tab 0) (ht1 : 0 ≤ tab 1) (hG0 : 0 ≤ G 0) (hG1 : 0 ≤ G 1) :
    TrBound γ (fun σ => convWg ρc b22R b32R b33R tab (fun m => VSq (B.w D σ) m) G 1) B.τ₁ τ'
      (convWg ρc b22R b32R b33R tab (Je γ) G 1) (convWg ρc b22R b32R b33R tab (Je γ) G 1)
      (ρ * convWg ρc b22R b32R b33R tab (Je γ) G 1) := by
  have hm0 : (0 : ℕ) ∈ ({0, 1, 2, 4} : Finset ℕ) := by simp
  have hm1 : (1 : ℕ) ∈ ({0, 1, 2, 4} : Finset ℕ) := by simp
  set P := √(1 + ρc) * ((1 + G 0) * √(tab 1))
  set Q := √(1 + ρc) * (G 1 * √(tab 0))
  have hsq : √(1 + ρc) ^ 2 = 1 + ρc := Real.sq_sqrt hρc
  have conv_eq : ∀ J : ℕ → ℝ, 0 ≤ J 0 → 0 ≤ J 1 →
      convWg ρc b22R b32R b33R tab J G 1 = (P * √(J 1) + Q * √(J 0)) ^ 2 := by
    intro J hJ0 hJ1
    rw [convWg_one _ _ _ _ _ _ _ hG0 hG1 (mul_nonneg ht0 hJ0) (mul_nonneg ht1 hJ1),
      Real.sqrt_mul ht1, Real.sqrt_mul ht0]
    rw [show P * √(J 1) + Q * √(J 0)
        = √(1 + ρc) * ((1 + G 0) * (√(tab 1) * √(J 1)) + G 1 * (√(tab 0) * √(J 0))) by simp only [P, Q]; ring,
      mul_pow, hsq]
  have eW : (fun σ => convWg ρc b22R b32R b33R tab (fun m => VSq (B.w D σ) m) G 1)
      = fun σ => (P * √(VSq (B.w D σ) 1) + Q * √(VSq (B.w D σ) 0)) ^ 2 := by
    funext σ; exact conv_eq _ (VSq_nonneg _ _) (VSq_nonneg _ _)
  rw [eW, conv_eq _ (Je_nonneg hγ hm0) (Je_nonneg hγ hm1)]
  exact tr_sq2 h.le (by positivity) (by positivity) hρ (fun σ => VSq_nonneg _ _) (fun σ => VSq_nonneg _ _)
    (VSqFun_ii h hm1) (VSqFun_ii h hm0) (hjw_tr_e h hm1 hγ hρ hs1) (hjw_tr_e h hm0 hγ hρ hs0)

/-! ### The ramp density and its triple -/

/-- The ramp density `∫_{ln 14}^{ln 28} F(e^s) z_k(τ, s)² ds`. -/
def rampG (B : BSData) (F : ℝ → ℝ) (k : ℕ) (τ : ℝ) : ℝ :=
  ∫ s in (Real.log 14)..(Real.log 28), F (Real.exp s) * sDer k (B.vA τ) s ^ 2

theorem log14_le_log28 : Real.log 14 ≤ Real.log 28 := Real.log_le_log (by norm_num) (by norm_num)

theorem rampG_continuousOn (h : SAHypT S D B τ' N2) {F : ℝ → ℝ} (hFc : ContinuousOn F (Icc (14 : ℝ) 28))
    (k : ℕ) : ContinuousOn (rampG B F k) (Icc B.τ₁ τ') := by
  rcases h.le.lt_or_eq with hlt | heq
  · have hmap : MapsTo (fun q : ℝ × ℝ => Real.exp q.2) (Icc B.τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 28))
        (Icc (14 : ℝ) 28) := by
      intro q hq
      have h1 := Real.exp_le_exp.2 hq.2.1; have h2 := Real.exp_le_exp.2 hq.2.2
      rw [Real.exp_log (by norm_num)] at h1 h2; exact ⟨h1, h2⟩
    have hsub : Icc B.τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 28) ⊆ RA B τ' :=
      prod_mono le_rfl (Icc_subset_Icc le_rfl (Real.log_le_log (by norm_num) (by norm_num)))
    have hc : ContinuousOn (fun τ => ∫ s in Real.log 14..Real.log 28, F (Real.exp s) * zeta B τ' k (τ, s) ^ 2)
        (Icc B.τ₁ τ') :=
      continuousOn_paramIntegral (F := fun q => F (Real.exp q.2) * zeta B τ' k q ^ 2) log14_le_log28
        ((hFc.comp (Real.continuous_exp.comp continuous_snd).continuousOn hmap).mul
          (((zeta_continuousOnR h.toReg hlt k).mono hsub).pow 2))
    refine hc.congr fun τ hτ => ?_
    unfold rampG
    refine intervalIntegral.integral_congr_Ioo_of_le log14_le_log28 fun s hs => ?_
    have hs' : s ∈ Ioo (Real.log 14) (Real.log 700) :=
      ⟨hs.1, hs.2.trans_le (Real.log_le_log (by norm_num) (by norm_num))⟩
    simp only [zeta_eqR h.toReg hlt hτ k hs']
  · rw [← heq, Icc_self]; exact continuousOn_singleton _ _

theorem rhoT_one_nonneg (c : ℝ) : 0 ≤ 1 + rhoT c := by
  unfold rhoT
  have := TR.mixK_nonneg c
  have : (0 : ℝ) ≤ rhoR := by unfold rhoR; norm_num
  nlinarith

theorem convDg_nonneg (c : ℝ) (a : ℕ → ℝ) (k : Fin 4) : 0 ≤ convDg (rhoT c) dW XRamp a k := by
  unfold convDg; exact mul_nonneg (rhoT_one_nonneg c) (sq_nonneg _)

/-- **The chain's `cv(k, tab)`** (`assembly_rep.py:144–147`, Lemma A:lem:conv + `trq`): the ramp density has the
triple `((1+η)tw + (1+η⁻¹)td/γ, (1+η)tw, (1+η)ρ tw + (1+η⁻¹)td)`, `td = convDg(tab)`, given the `w`-part triple. -/
theorem ramp_tr (h : SAHypT S D B τ' N2) (hNS : NumD1.NumSliver) (k : Fin 4) {F : ℝ → ℝ} {tab : ℕ → ℝ}
    (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) (hFc : ContinuousOn F (Icc (14 : ℝ) 28))
    (htab : ∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ k → F y * y ^ (2 * (m : ℤ) - 1) / wW (y + yShift) ≤ tab m)
    {η γ tw ρ : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hwi : IntervalIntegrable
      (fun σ => convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (fun m => VSq (B.w D σ) m) NumD1.Glit k)
      volume B.τ₁ τ')
    (hw : TrBound γ
      (fun σ => convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (fun m => VSq (B.w D σ) m) NumD1.Glit k)
      B.τ₁ τ' tw tw (ρ * tw)) :
    TrBound γ (rampG B F k) B.τ₁ τ'
      ((1 + η) * tw + (1 + η⁻¹) * convDg (rhoT (-S.sigmaTip)) dW XRamp tab k / γ)
      ((1 + η) * tw) ((1 + η) * ρ * tw + (1 + η⁻¹) * convDg (rhoT (-S.sigmaTip)) dW XRamp tab k) := by
  have hG : ∀ i : ℕ, i ≤ k → ∀ σ ∈ Icc (14 - eR) (28 + ws19),
      |sDer i (fun σ' => (Step3.zeta (σ' + -S.sigmaTip))⁻¹) (Real.log σ) - (if i = 0 then 1 else 0)|
        ≤ NumD1.Glit i :=
    fun i hi => NumD1.sliver_link_tip hNS h.tip i (hi.trans (by omega))
  refine Time.tr_quad h.le hγ hη (convDg_nonneg _ _ _) hwi
    ((rampG_continuousOn h hFc k).intervalIntegrable_of_Icc h.le) (fun σ hσ => ?_) hw
  exact conv_true_of_SAHypT h hσ k F tab NumD1.Glit η hF0 hFc htab hG hη

theorem Glit_nonneg (i : ℕ) : 0 ≤ NumD1.Glit i := by
  unfold NumD1.Glit; split <;> norm_num

/-- `cv(0, tab)` in closed form (level 0, `k = 0`). -/
theorem ramp_tr0 (h : SAHypT S D B τ' N2) (hNS : NumD1.NumSliver) {F : ℝ → ℝ} {tab : ℕ → ℝ}
    (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) (hFc : ContinuousOn F (Icc (14 : ℝ) 28))
    (htab : ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * ((0 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ tab 0)
    (ht0 : 0 ≤ tab 0) {η γ ρ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ))) :
    TrBound γ (rampG B F 0) B.τ₁ τ'
      ((1 + η) * convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (Je γ) NumD1.Glit 0
        + (1 + η⁻¹) * convDg (rhoT (-S.sigmaTip)) dW XRamp tab 0 / γ)
      ((1 + η) * convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (Je γ) NumD1.Glit 0)
      ((1 + η) * ρ * convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (Je γ) NumD1.Glit 0
        + (1 + η⁻¹) * convDg (rhoT (-S.sigmaTip)) dW XRamp tab 0) := by
  have hm : (0 : ℕ) ∈ ({0, 1, 2, 4} : Finset ℕ) := by simp
  have hwi : IntervalIntegrable
      (fun σ => convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (fun m => VSq (B.w D σ) m) NumD1.Glit 0)
      volume B.τ₁ τ' := by
    have eW : (fun σ => convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (fun m => VSq (B.w D σ) m) NumD1.Glit 0)
        = fun σ => ((1 + rhoT (-S.sigmaTip)) * ((1 + NumD1.Glit 0) ^ 2 * tab 0)) * VSq (B.w D σ) 0 := by
      funext σ; rw [convWg_zero _ _ _ _ _ _ _ (Glit_nonneg 0) (mul_nonneg ht0 (VSq_nonneg _ _))]; ring
    rw [eW]; exact (VSqFun_ii h hm).const_mul _
  exact ramp_tr h hNS 0 hF0 hFc (fun y hy m hm' => by
      have : m = 0 := by omega
      subst this; exact htab y hy) hη hγ hwi
    (convW_tr0 h (rhoT_one_nonneg _) hγ hρ hs0 ht0 (Glit_nonneg 0))

/-- `cv(1, tab)` in closed form (level 0 top pair, class data `k = 1`). -/
theorem ramp_tr1 (h : SAHypT S D B τ' N2) (hNS : NumD1.NumSliver) {F : ℝ → ℝ} {tab : ℕ → ℝ}
    (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) (hFc : ContinuousOn F (Icc (14 : ℝ) 28))
    (htab : ∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ 1 → F y * y ^ (2 * (m : ℤ) - 1) / wW (y + yShift) ≤ tab m)
    (ht0 : 0 ≤ tab 0) (ht1 : 0 ≤ tab 1) {η γ ρ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ))) (hs1 : sm 1 ≤ ρ * (Jm 1 * (1 + kappaJ))) :
    TrBound γ (rampG B F 1) B.τ₁ τ'
      ((1 + η) * convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (Je γ) NumD1.Glit 1
        + (1 + η⁻¹) * convDg (rhoT (-S.sigmaTip)) dW XRamp tab 1 / γ)
      ((1 + η) * convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (Je γ) NumD1.Glit 1)
      ((1 + η) * ρ * convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (Je γ) NumD1.Glit 1
        + (1 + η⁻¹) * convDg (rhoT (-S.sigmaTip)) dW XRamp tab 1) := by
  have hm0 : (0 : ℕ) ∈ ({0, 1, 2, 4} : Finset ℕ) := by simp
  have hm1 : (1 : ℕ) ∈ ({0, 1, 2, 4} : Finset ℕ) := by simp
  have hwi : IntervalIntegrable
      (fun σ => convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (fun m => VSq (B.w D σ) m) NumD1.Glit 1)
      volume B.τ₁ τ' := by
    have eW : (fun σ => convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (fun m => VSq (B.w D σ) m) NumD1.Glit 1)
        = fun σ => (1 + rhoT (-S.sigmaTip)) * ((1 + NumD1.Glit 0) ^ 2 * tab 1 * VSq (B.w D σ) 1
          + (2 * (1 + NumD1.Glit 0) * NumD1.Glit 1 * √(tab 1) * √(tab 0)) * (√(VSq (B.w D σ) 1) * √(VSq (B.w D σ) 0))
          + NumD1.Glit 1 ^ 2 * tab 0 * VSq (B.w D σ) 0) := by
      funext σ
      rw [convWg_one _ _ _ _ _ _ _ (Glit_nonneg 0) (Glit_nonneg 1) (mul_nonneg ht0 (VSq_nonneg _ _))
        (mul_nonneg ht1 (VSq_nonneg _ _)), Real.sqrt_mul ht1, Real.sqrt_mul ht0, add_sq, mul_pow, mul_pow, mul_pow,
        mul_pow, Real.sq_sqrt ht1, Real.sq_sqrt ht0, Real.sq_sqrt (VSq_nonneg _ _), Real.sq_sqrt (VSq_nonneg _ _)]
      ring
    rw [eW]
    exact ((((VSqFun_ii h hm1).const_mul _).add
      ((ii_sqrt_mul h.le (fun σ => VSq_nonneg _ _) (fun σ => VSq_nonneg _ _) (VSqFun_ii h hm1)
        (VSqFun_ii h hm0)).const_mul _)).add ((VSqFun_ii h hm0).const_mul _)).const_mul _
  exact ramp_tr h hNS 1 hF0 hFc htab hη hγ hwi
    (convW_tr1 h (rhoT_one_nonneg _) hγ hρ hs0 hs1 ht0 ht1 (Glit_nonneg 0) (Glit_nonneg 1))

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.hjw_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hjw_tr
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.int_sq_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms int_sq_comb
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.tr_sq2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tr_sq2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.convW_tr0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms convW_tr0
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.convW_tr1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms convW_tr1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.ramp_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ramp_tr
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.ramp_tr0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ramp_tr0
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.ramp_tr1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ramp_tr1

end CWFlow.Hairclip.Step3.SA.D1.Asm0
