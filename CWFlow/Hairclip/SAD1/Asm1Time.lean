import CWFlow.Hairclip.SAD1.Asm1Stmt

/-!
# D1_L1: time integration of the ramp data terms at `k = 2` (conversion with the chart coefficient `β₂₂`)

Records `writeup/lean_wp/D1_L1/`. New file; nothing existing is edited.

* `convBase_two`: `b₂ = 2(a₁J₁ + a₂J₂)`;
* `convWg_two`: `convWg_2 = (1+ρ)(1+β₂₂)²((1+G₀)√b₂ + 2G₁√b₁ + G₂√b₀)²` (chain `convk(2, ·)` with the sliver sups and the
  N1 factor `(√C₂ + β₂₂√C₂)²(1+ρ)`);
* `tr_sq3`: Minkowski in time for `(P√X + Q√Y + R√Z)²` (two nested `Asm0.tr_sq2`);
* `convW_tr2`: the `w`-part triple `(tw, tw, ρ tw)`, `tw = convWg(tab; J^e)`, at `k = 2`;
* `ramp_tr2`: the chain's `cv(2, tab)` (via `Asm0.ramp_tr`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm1

open Time (TrBound)
open Conv TR
open Asm0 (trB_mono trB_smul trB_d_nonneg tr_sq2 ii_sqrt_mul hjw_tr_e VSqFun_ii Je Je_nonneg rampG ramp_tr Glit_nonneg
  rhoT_one_nonneg)

theorem Icc12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide

theorem convBase_two (a J : ℕ → ℝ) : convBase a J 2 = 2 * (a 1 * J 1 + a 2 * J 2) := by
  unfold convBase; rw [Icc12, Finset.sum_pair (by norm_num)]; simp [bell, stir]

theorem betaKg_two (b22 b32 b33 : ℝ) (i : ℕ) : betaKg b22 b32 b33 2 i = if i = 2 then b22 else 0 := by
  rcases i with _ | _ | _ | _ | i <;> rfl

theorem convWg_two (ρ b22 b32 b33 : ℝ) (a J G : ℕ → ℝ) (hG0 : 0 ≤ G 0) (hG1 : 0 ≤ G 1) (hG2 : 0 ≤ G 2)
    (_hb : 0 ≤ b22) :
    convWg ρ b22 b32 b33 a J G 2 = (1 + ρ) * (1 + b22) ^ 2 *
      ((1 + G 0) * √(2 * (a 1 * J 1 + a 2 * J 2)) + 2 * G 1 * √(a 1 * J 1) + G 2 * √(a 0 * J 0)) ^ 2 := by
  have e0 : convBase a J 0 = a 0 * J 0 := by unfold convBase; simp
  have e1 : convBase a J 1 = a 1 * J 1 := by unfold convBase; simp [bell, stir]
  have eK : convK a J G 2 = ((1 + G 0) * √(2 * (a 1 * J 1 + a 2 * J 2)) + 2 * G 1 * √(a 1 * J 1)
      + G 2 * √(a 0 * J 0)) ^ 2 := by
    unfold convK
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, show (2 : ℕ) - 1 = 1 from rfl,
      Nat.sub_self, e0, e1, convBase_two, show ((Nat.choose 2 1 : ℕ) : ℝ) = 2 by norm_num [Nat.choose],
      Nat.choose_self]
    ring
  have hX : 0 ≤ (1 + G 0) * √(2 * (a 1 * J 1 + a 2 * J 2)) + 2 * G 1 * √(a 1 * J 1) + G 2 * √(a 0 * J 0) := by
    positivity
  unfold convWg
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [betaKg_two, if_neg (by norm_num : (0 : ℕ) ≠ 2), if_neg (by norm_num : (1 : ℕ) ≠ 2), if_true, zero_mul,
    zero_add, eK, Real.sqrt_sq hX]
  ring

/-- **Minkowski in time, three terms.** -/
theorem tr_sq3 {X Y Z : ℝ → ℝ} {γ τ₁ τ' Xd Yd Zd P Q R ρ : ℝ} (hle : τ₁ ≤ τ') (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hρ : 0 ≤ ρ) (hX0 : ∀ σ, 0 ≤ X σ) (hY0 : ∀ σ, 0 ≤ Y σ) (hZ0 : ∀ σ, 0 ≤ Z σ)
    (hXi : IntervalIntegrable X volume τ₁ τ') (hYi : IntervalIntegrable Y volume τ₁ τ')
    (hZi : IntervalIntegrable Z volume τ₁ τ')
    (hX : TrBound γ X τ₁ τ' Xd Xd (ρ * Xd)) (hY : TrBound γ Y τ₁ τ' Yd Yd (ρ * Yd))
    (hZ : TrBound γ Z τ₁ τ' Zd Zd (ρ * Zd)) :
    IntervalIntegrable (fun σ => (P * √(X σ) + Q * √(Y σ) + R * √(Z σ)) ^ 2) volume τ₁ τ' ∧
    TrBound γ (fun σ => (P * √(X σ) + Q * √(Y σ) + R * √(Z σ)) ^ 2) τ₁ τ' ((P * √Xd + Q * √Yd + R * √Zd) ^ 2)
      ((P * √Xd + Q * √Yd + R * √Zd) ^ 2) (ρ * (P * √Xd + Q * √Yd + R * √Zd) ^ 2) := by
  set W : ℝ → ℝ := fun σ => (P * √(X σ) + Q * √(Y σ)) ^ 2
  have hW0 : ∀ σ, 0 ≤ W σ := fun σ => sq_nonneg _
  have hsW : ∀ σ, √(W σ) = P * √(X σ) + Q * √(Y σ) := fun σ => Real.sqrt_sq (by positivity)
  have eW : W = fun σ => P ^ 2 * X σ + (2 * P * Q) * (√(X σ) * √(Y σ)) + Q ^ 2 * Y σ := by
    funext σ; simp only [W]; rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (hX0 σ), Real.sq_sqrt (hY0 σ)]; ring
  have hWi : IntervalIntegrable W volume τ₁ τ' := by
    rw [eW]
    exact ((hXi.const_mul _).add ((ii_sqrt_mul hle hX0 hY0 hXi hYi).const_mul _)).add (hYi.const_mul _)
  have hWt := tr_sq2 hle hP hQ hρ hX0 hY0 hXi hYi hX hY
  have hWd0 : 0 ≤ P * √Xd + Q * √Yd := by positivity
  have hT := tr_sq2 (p := 1) (q := R) hle zero_le_one hR hρ hW0 hZ0 hWi hZi hWt hZ
  rw [Real.sqrt_sq hWd0] at hT
  have ef : (fun σ => (1 * √(W σ) + R * √(Z σ)) ^ 2) = fun σ => (P * √(X σ) + Q * √(Y σ) + R * √(Z σ)) ^ 2 := by
    funext σ; rw [hsW]; ring
  rw [ef] at hT
  have e2 : (1 * (P * √Xd + Q * √Yd) + R * √Zd) = P * √Xd + Q * √Yd + R * √Zd := by ring
  rw [e2] at hT
  refine ⟨?_, hT⟩
  have eF : (fun σ => (P * √(X σ) + Q * √(Y σ) + R * √(Z σ)) ^ 2)
      = fun σ => W σ + (2 * R) * (√(W σ) * √(Z σ)) + R ^ 2 * Z σ := by
    funext σ; rw [hsW]
    have hz := Real.sq_sqrt (hZ0 σ)
    linear_combination R ^ 2 * hz
  rw [eF]
  exact (hWi.add ((ii_sqrt_mul hle hW0 hZ0 hWi hZi).const_mul _)).add (hZi.const_mul _)

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

theorem b22R_nonneg : (0 : ℝ) ≤ b22R := by unfold b22R; norm_num

/-- The `w`-part at `k = 2` as an explicit three-term square, for any `J ≥ 0`. -/
theorem convWg_two_eq {ρc : ℝ} (hρc : 0 ≤ 1 + ρc) {tab G J : ℕ → ℝ} (ht0 : 0 ≤ tab 0) (ht1 : 0 ≤ tab 1)
    (hG0 : 0 ≤ G 0) (hG1 : 0 ≤ G 1) (hG2 : 0 ≤ G 2) :
    convWg ρc b22R b32R b33R tab J G 2 =
      (√(1 + ρc) * (1 + b22R) * (1 + G 0) * √(2 * (tab 1 * J 1 + tab 2 * J 2))
        + √(1 + ρc) * (1 + b22R) * (2 * G 1 * √(tab 1)) * √(J 1)
        + √(1 + ρc) * (1 + b22R) * (G 2 * √(tab 0)) * √(J 0)) ^ 2 := by
  rw [convWg_two _ _ _ _ _ _ _ hG0 hG1 hG2 b22R_nonneg, Real.sqrt_mul ht1, Real.sqrt_mul ht0]
  have hs := Real.sq_sqrt hρc
  have e : ∀ u : ℝ, (√(1 + ρc) * (1 + b22R) * u) ^ 2 = (1 + ρc) * (1 + b22R) ^ 2 * u ^ 2 := by
    intro u; rw [mul_pow, mul_pow, hs]
  rw [show (√(1 + ρc) * (1 + b22R) * (1 + G 0) * √(2 * (tab 1 * J 1 + tab 2 * J 2))
        + √(1 + ρc) * (1 + b22R) * (2 * G 1 * √(tab 1)) * √(J 1)
        + √(1 + ρc) * (1 + b22R) * (G 2 * √(tab 0)) * √(J 0))
      = √(1 + ρc) * (1 + b22R) * ((1 + G 0) * √(2 * (tab 1 * J 1 + tab 2 * J 2))
        + 2 * G 1 * (√(tab 1) * √(J 1)) + G 2 * (√(tab 0) * √(J 0))) by ring, e]

/-- **`w`-part at `k = 2`**: integrable, with the triple `(tw, tw, ρ tw)`, `tw = convWg(tab; J^e)`. -/
theorem convW_tr2 (h : SAHypT S D B τ' N2) {ρc γ ρ : ℝ} {tab G : ℕ → ℝ} (hρc : 0 ≤ 1 + ρc) (hγ : 0 < γ)
    (hρ : 0 ≤ ρ) (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ))) (hs1 : sm 1 ≤ ρ * (Jm 1 * (1 + kappaJ)))
    (hs2 : sm 2 ≤ ρ * (Jm 2 * (1 + kappaJ)))
    (ht0 : 0 ≤ tab 0) (ht1 : 0 ≤ tab 1) (ht2 : 0 ≤ tab 2) (hG0 : 0 ≤ G 0) (hG1 : 0 ≤ G 1) (hG2 : 0 ≤ G 2) :
    IntervalIntegrable (fun σ => convWg ρc b22R b32R b33R tab (fun m => VSq (B.w D σ) m) G 2) volume B.τ₁ τ' ∧
    TrBound γ (fun σ => convWg ρc b22R b32R b33R tab (fun m => VSq (B.w D σ) m) G 2) B.τ₁ τ'
      (convWg ρc b22R b32R b33R tab (Je γ) G 2) (convWg ρc b22R b32R b33R tab (Je γ) G 2)
      (ρ * convWg ρc b22R b32R b33R tab (Je γ) G 2) := by
  have hm0 : (0 : ℕ) ∈ ({0, 1, 2, 4} : Finset ℕ) := by simp
  have hm1 : (1 : ℕ) ∈ ({0, 1, 2, 4} : Finset ℕ) := by simp
  have hm2 : (2 : ℕ) ∈ ({0, 1, 2, 4} : Finset ℕ) := by simp
  have hb := b22R_nonneg
  set P := √(1 + ρc) * (1 + b22R) * (1 + G 0)
  set Q := √(1 + ρc) * (1 + b22R) * (2 * G 1 * √(tab 1))
  set R := √(1 + ρc) * (1 + b22R) * (G 2 * √(tab 0))
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hR : 0 ≤ R := by positivity
  set X : ℝ → ℝ := fun σ => 2 * (tab 1 * VSq (B.w D σ) 1 + tab 2 * VSq (B.w D σ) 2)
  have hX0 : ∀ σ, 0 ≤ X σ := fun σ => by
    simp only [X]; have := VSq_nonneg (B.w D σ) 1; have := VSq_nonneg (B.w D σ) 2; positivity
  have hXi : IntervalIntegrable X volume B.τ₁ τ' :=
    (((VSqFun_ii h hm1).const_mul (tab 1)).add ((VSqFun_ii h hm2).const_mul (tab 2))).const_mul 2
  have t1 := hjw_tr_e h hm1 hγ hρ hs1
  have t2 := hjw_tr_e h hm2 hγ hρ hs2
  have tX0 := Time.tr_add h.le ((VSqFun_ii h hm1).const_mul (tab 1)) ((VSqFun_ii h hm2).const_mul (tab 2))
    (trB_smul ht1 t1) (trB_smul ht2 t2)
  have tX1 := trB_smul (A := 2) (by norm_num) tX0
  have tX : TrBound γ X B.τ₁ τ' (2 * (tab 1 * Je γ 1 + tab 2 * Je γ 2)) (2 * (tab 1 * Je γ 1 + tab 2 * Je γ 2))
      (ρ * (2 * (tab 1 * Je γ 1 + tab 2 * Je γ 2))) := by
    refine trB_mono tX1 le_rfl le_rfl (le_of_eq ?_)
    simp only [Je]; ring
  have key := tr_sq3 h.le hP hQ hR hρ hX0 (fun σ => VSq_nonneg (B.w D σ) 1) (fun σ => VSq_nonneg (B.w D σ) 0)
    hXi (VSqFun_ii h hm1) (VSqFun_ii h hm0) tX (hjw_tr_e h hm1 hγ hρ hs1) (hjw_tr_e h hm0 hγ hρ hs0)
  have eF : (fun σ => convWg ρc b22R b32R b33R tab (fun m => VSq (B.w D σ) m) G 2)
      = fun σ => (P * √(X σ) + Q * √(VSq (B.w D σ) 1) + R * √(VSq (B.w D σ) 0)) ^ 2 := by
    funext σ
    exact convWg_two_eq hρc ht0 ht1 hG0 hG1 hG2
  have eT : convWg ρc b22R b32R b33R tab (Je γ) G 2
      = (P * √(2 * (tab 1 * Je γ 1 + tab 2 * Je γ 2)) + Q * √(Je γ 1) + R * √(Je γ 0)) ^ 2 :=
    convWg_two_eq hρc ht0 ht1 hG0 hG1 hG2
  rw [eF, eT]
  exact key

/-- **The chain's `cv(2, tab)`**. -/
theorem ramp_tr2 (h : SAHypT S D B τ' N2) (hNS : NumD1.NumSliver) {F : ℝ → ℝ} {tab : ℕ → ℝ}
    (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) (hFc : ContinuousOn F (Icc (14 : ℝ) 28))
    (htab : ∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ 2 → F y * y ^ (2 * (m : ℤ) - 1) / wW (y + yShift) ≤ tab m)
    (ht0 : 0 ≤ tab 0) (ht1 : 0 ≤ tab 1) (ht2 : 0 ≤ tab 2) {η γ ρ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ))) (hs1 : sm 1 ≤ ρ * (Jm 1 * (1 + kappaJ)))
    (hs2 : sm 2 ≤ ρ * (Jm 2 * (1 + kappaJ))) :
    TrBound γ (rampG B F 2) B.τ₁ τ'
      ((1 + η) * convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (Je γ) NumD1.Glit 2
        + (1 + η⁻¹) * convDg (rhoT (-S.sigmaTip)) dW XRamp tab 2 / γ)
      ((1 + η) * convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (Je γ) NumD1.Glit 2)
      ((1 + η) * ρ * convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (Je γ) NumD1.Glit 2
        + (1 + η⁻¹) * convDg (rhoT (-S.sigmaTip)) dW XRamp tab 2) := by
  obtain ⟨hwi, hw⟩ := convW_tr2 h (rhoT_one_nonneg _) hγ hρ hs0 hs1 hs2 ht0 ht1 ht2 (tab := tab)
    (Glit_nonneg 0) (Glit_nonneg 1) (Glit_nonneg 2)
  exact ramp_tr h hNS 2 hF0 hFc htab hη hγ hwi hw

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm1.convWg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms convWg_two
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm1.tr_sq3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tr_sq3
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm1.convW_tr2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms convW_tr2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm1.ramp_tr2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ramp_tr2

end CWFlow.Hairclip.Step3.SA.D1.Asm1
