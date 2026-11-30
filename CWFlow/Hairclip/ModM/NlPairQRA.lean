import CWFlow.Hairclip.ModM.NlPairF3

/-!
# Unit M6c, part A: the algebra of `QR` (slot derivatives, the `z₂`-polynomial, the `w″³` cancellation)

Records: `writeup/lean_wp/UNITM_M6/`. At one point `x` (jets `a = aV D α x`):

* `Jinv_sq`: `J⁻² = E⁻¹`, `E = al² + u₁²` (so every coefficient of `F_curv`, which has only even powers of `J⁻¹`,
  is rational);
* `dF4_eq`, `dF3_eq`, `dF2_eq`: the slot derivatives of `F` in `u₄, u₃, u₂` (`c₀₀₁`; `c₀₁₀ + c₁₁₀u₂`;
  `c₁₀₀ + c₁₁₀u₃ + 2c₂₀₀u₂ + 3c₃₀₀u₂²`);
* `FX_shift_cubic`: `F(a + (z₀, z₁, t, 0, 0))` is a cubic polynomial in `t`;
* `Pq_eq`, `Pex_eq`: `P = A t + B t²/2` with `A = Θ|_{t=0}`, `B = Θ|_{t=1} − Θ|_{t=0}` (`AF`, `BF`), and, when
  `A, B` are differentiable in `y`, `z₀`, `z₁`, `P_ex = (A_y + z₁A_{z₀})t + (B_y/2 + z₁B_{z₀}/2 + A_{z₁})t² + B_{z₁}t³/2`;
* `BF_eq`: `B = 6Ψu₁E⁻³` (`c₁₁₀ − ∂_{u₁}c₀₀₁ = 6J⁻⁶u₁`), and `cubic_cancel`: `Ψc₃₀₀ − B_{z₁}/2 = 0` — **the `w″³`
  cancellation** (`c₃₀₀ = ½∂_{u₁}(c₁₁₀ − ∂_{u₁}c₀₀₁)`).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

/-! ### `J⁻¹` is rational in even powers -/

/-- `E = al² + u₁² = J²`. -/
def EJq (k u0 u1 : ℝ) : ℝ := alG k u0 ^ 2 + u1 ^ 2

theorem EJq_pos {k u0 u1 : ℝ} (h : alG k u0 ≠ 0) : 0 < EJq k u0 u1 := by
  unfold EJq
  have : 0 < alG k u0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))
  positivity

theorem Jinv_sq (k u0 u1 : ℝ) : Jinv k u0 u1 ^ 2 = (EJq k u0 u1)⁻¹ := by
  unfold Jinv Jg EJq
  rw [inv_pow, Real.sq_sqrt (by positivity)]

theorem Jinv_pow4 (k u0 u1 : ℝ) : Jinv k u0 u1 ^ 4 = (EJq k u0 u1)⁻¹ ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Jinv_sq]

theorem Jinv_pow6 (k u0 u1 : ℝ) : Jinv k u0 u1 ^ 6 = (EJq k u0 u1)⁻¹ ^ 3 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Jinv_sq]

theorem Jinv_pow8 (k u0 u1 : ℝ) : Jinv k u0 u1 ^ 8 = (EJq k u0 u1)⁻¹ ^ 4 := by
  rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, Jinv_sq]

/-! ### Slot derivatives in `u₂, u₃, u₄` -/

section slots

variable (k m p q : ℝ) (U : Fin 5 → ℝ)

theorem FgrV_upd4 (v : ℝ) : FgrV k m p q (Function.update U 4 v) = Fgr k m p q (U 0) (U 1) (U 2) (U 3) v := by
  simp only [FgrV, Function.update_self, Function.update_of_ne (show (0 : Fin 5) ≠ 4 by decide),
    Function.update_of_ne (show (1 : Fin 5) ≠ 4 by decide), Function.update_of_ne (show (2 : Fin 5) ≠ 4 by decide),
    Function.update_of_ne (show (3 : Fin 5) ≠ 4 by decide)]

theorem FgrV_upd3 (v : ℝ) : FgrV k m p q (Function.update U 3 v) = Fgr k m p q (U 0) (U 1) (U 2) v (U 4) := by
  simp only [FgrV, Function.update_self, Function.update_of_ne (show (0 : Fin 5) ≠ 3 by decide),
    Function.update_of_ne (show (1 : Fin 5) ≠ 3 by decide), Function.update_of_ne (show (2 : Fin 5) ≠ 3 by decide),
    Function.update_of_ne (show (4 : Fin 5) ≠ 3 by decide)]

theorem FgrV_upd2 (v : ℝ) : FgrV k m p q (Function.update U 2 v) = Fgr k m p q (U 0) (U 1) v (U 3) (U 4) := by
  simp only [FgrV, Function.update_self, Function.update_of_ne (show (0 : Fin 5) ≠ 2 by decide),
    Function.update_of_ne (show (1 : Fin 5) ≠ 2 by decide), Function.update_of_ne (show (3 : Fin 5) ≠ 2 by decide),
    Function.update_of_ne (show (4 : Fin 5) ≠ 2 by decide)]

/-- The coefficient of `F` at `(U₀, U₁)`. -/
abbrev cU (c : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ := Cof c k m p q (U 0) (U 1)

theorem hasDerivAt_cubic (c0 c1 c2 c3 v : ℝ) :
    HasDerivAt (fun t : ℝ => c0 + c1 * (v + t) + c2 * (v + t) ^ 2 + c3 * (v + t) ^ 3)
      (c1 + 2 * c2 * v + 3 * c3 * v ^ 2) 0 := by
  have hv : HasDerivAt (fun t : ℝ => v + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add v
  have h := (((hv.const_mul c1).const_add c0).add ((hv.pow 2).const_mul c2)).add ((hv.pow 3).const_mul c3)
  exact h.congr_deriv (by norm_num; ring)

/-- `∂_{u₄}F = c₀₀₁`. -/
theorem dF4_eq : dF 4 k m p q U = cU k m p q U c001 := by
  unfold dF
  have e : (fun t => FgrV k m p q (Function.update U 4 (U 4 + t)))
      = fun t => (Fgr k m p q (U 0) (U 1) (U 2) (U 3) 0) + cU k m p q U c001 * (U 4 + t) + 0 * (U 4 + t) ^ 2
        + 0 * (U 4 + t) ^ 3 := by
    funext t; rw [FgrV_upd4]; simp only [Fgr, Fcurv, Fcore, cU, Cof]; ring
  rw [e, (hasDerivAt_cubic _ _ _ _ _).deriv]
  try ring

/-- `∂_{u₃}F = c₀₁₀ + c₁₁₀u₂`. -/
theorem dF3_eq : dF 3 k m p q U = cU k m p q U c010 + cU k m p q U c110 * U 2 := by
  unfold dF
  have e : (fun t => FgrV k m p q (Function.update U 3 (U 3 + t)))
      = fun t => (Fgr k m p q (U 0) (U 1) (U 2) 0 (U 4)) + (cU k m p q U c010 + cU k m p q U c110 * U 2) * (U 3 + t)
        + 0 * (U 3 + t) ^ 2 + 0 * (U 3 + t) ^ 3 := by
    funext t; rw [FgrV_upd3]; simp only [Fgr, Fcurv, Fcore, cU, Cof]; ring
  rw [e, (hasDerivAt_cubic _ _ _ _ _).deriv]
  try ring

/-- `∂_{u₂}F = c₁₀₀ + c₁₁₀u₃ + 2c₂₀₀u₂ + 3c₃₀₀u₂²`. -/
theorem dF2_eq : dF 2 k m p q U = cU k m p q U c100 + cU k m p q U c110 * U 3 + 2 * cU k m p q U c200 * U 2
    + 3 * cU k m p q U c300 * U 2 ^ 2 := by
  unfold dF
  have e : (fun t => FgrV k m p q (Function.update U 2 (U 2 + t)))
      = fun t => (Fgr k m p q (U 0) (U 1) 0 (U 3) (U 4)) + (cU k m p q U c100 + cU k m p q U c110 * U 3) * (U 2 + t)
        + cU k m p q U c200 * (U 2 + t) ^ 2 + cU k m p q U c300 * (U 2 + t) ^ 3 := by
    funext t; rw [FgrV_upd2]; simp only [Fgr, Fcurv, Fcore, cU, Cof]; ring
  rw [e, (hasDerivAt_cubic _ _ _ _ _).deriv]
  try ring

end slots

/-! ### `F(a + (z₀, z₁, t, 0, 0))` is cubic in `t` -/

/-- `shift3 U z₀ z₁ z₂` in components. -/
theorem shift3_apply (U : Fin 5 → ℝ) (z0 z1 z2 : ℝ) :
    shift3 U z0 z1 z2 0 = U 0 + z0 ∧ shift3 U z0 z1 z2 1 = U 1 + z1 ∧ shift3 U z0 z1 z2 2 = U 2 + z2 ∧
      shift3 U z0 z1 z2 3 = U 3 ∧ shift3 U z0 z1 z2 4 = U 4 := by
  simp [shift3]

theorem shift3_zero (U : Fin 5 → ℝ) : shift3 U 0 0 0 = U := by
  funext i; fin_cases i <;> simp [shift3]

section along

variable (S : Shrinker) (D : SlowData)

/-- The coefficients of `F` at the shifted jet `(a₀ + z₀, a₁ + z₁)`. -/
abbrev cS (c : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (α x z0 z1 : ℝ) : ℝ :=
  Cof c (S.k x) (S.m x) (S.p x) (S.q x) (aV D α x 0 + z0) (aV D α x 1 + z1)

theorem FX_shift (α x z0 z1 t : ℝ) :
    FX S x (shift3 (aV D α x) z0 z1 t)
      = (cS S D c000 α x z0 z1 + cS S D c010 α x z0 z1 * aV D α x 3 + cS S D c001 α x z0 z1 * aV D α x 4
          + Fquar (S.k x) (S.p x) (S.q x) (aV D α x 0 + z0) (aV D α x 1 + z1))
        + (cS S D c100 α x z0 z1 + cS S D c110 α x z0 z1 * aV D α x 3) * (aV D α x 2 + t)
        + cS S D c200 α x z0 z1 * (aV D α x 2 + t) ^ 2 + cS S D c300 α x z0 z1 * (aV D α x 2 + t) ^ 3 := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := shift3_apply (aV D α x) z0 z1 t
  simp only [FX, FgrV, e0, e1, e2, e3, e4, Fgr, Fcurv, Fcore, cS, Cof]; ring

/-- `dF₃` at the shifted jet, difference between `z₂ = 1` and `z₂ = 0`: `c₁₁₀`. -/
theorem D3f_one_sub (α x z0 z1 : ℝ) :
    D3f S D α x z0 z1 1 - D3f S D α x z0 z1 0 = cS S D c110 α x z0 z1 := by
  unfold D3f dFX
  simp only [dF3_eq]
  obtain ⟨a0, a1, a2, -, -⟩ := shift3_apply (aV D α x) z0 z1 1
  obtain ⟨b0, b1, b2, -, -⟩ := shift3_apply (aV D α x) z0 z1 0
  simp only [cU, cS, a0, a1, a2, b0, b1, b2]
  ring

/-! ### `P = A t + B t²/2` -/

/-- `A = Θ|_{z₂=0}` as a function of `(y, z₀, z₁)`. -/
def AF (Ψ : ℝ → ℝ) (α y s r : ℝ) : ℝ := Th S D Ψ α y s r 0
/-- `B = Θ|_{z₂=1} − Θ|_{z₂=0}`. -/
def BF (Ψ : ℝ → ℝ) (α y s r : ℝ) : ℝ := Th S D Ψ α y s r 1 - Th S D Ψ α y s r 0

theorem Pq_eq (Ψ : ℝ → ℝ) (α y s r t : ℝ) :
    Pq S D Ψ α y s r t = AF S D Ψ α y s r * t + BF S D Ψ α y s r * (t ^ 2 / 2) := by
  unfold Pq AF BF; ring

/-- **The expansion of `P_ex`** (`A, B` differentiable in each of `y, z₀, z₁`). -/
theorem Pex_eq {Ψ : ℝ → ℝ} {α x z0 z1 : ℝ}
    (hAy : DifferentiableAt ℝ (fun y => AF S D Ψ α y z0 z1) x)
    (hBy : DifferentiableAt ℝ (fun y => BF S D Ψ α y z0 z1) x)
    (hA0 : DifferentiableAt ℝ (fun s => AF S D Ψ α x s z1) z0)
    (hB0 : DifferentiableAt ℝ (fun s => BF S D Ψ α x s z1) z0)
    (hA1 : DifferentiableAt ℝ (fun r => AF S D Ψ α x z0 r) z1)
    (hB1 : DifferentiableAt ℝ (fun r => BF S D Ψ α x z0 r) z1) (t : ℝ) :
    Pex S D Ψ α x z0 z1 t
      = (deriv (fun y => AF S D Ψ α y z0 z1) x + z1 * deriv (fun s => AF S D Ψ α x s z1) z0) * t
        + (deriv (fun y => BF S D Ψ α y z0 z1) x / 2 + z1 * (deriv (fun s => BF S D Ψ α x s z1) z0 / 2)
          + deriv (fun r => AF S D Ψ α x z0 r) z1) * t ^ 2
        + deriv (fun r => BF S D Ψ α x z0 r) z1 / 2 * t ^ 3 := by
  unfold Pex
  have ey : (fun y => Pq S D Ψ α y z0 z1 t) = fun y => AF S D Ψ α y z0 z1 * t + BF S D Ψ α y z0 z1 * (t ^ 2 / 2) :=
    funext fun y => Pq_eq S D Ψ α y z0 z1 t
  have e0 : (fun s => Pq S D Ψ α x s z1 t) = fun s => AF S D Ψ α x s z1 * t + BF S D Ψ α x s z1 * (t ^ 2 / 2) :=
    funext fun s => Pq_eq S D Ψ α x s z1 t
  have e1 : (fun r => Pq S D Ψ α x z0 r t) = fun r => AF S D Ψ α x z0 r * t + BF S D Ψ α x z0 r * (t ^ 2 / 2) :=
    funext fun r => Pq_eq S D Ψ α x z0 r t
  have dy : deriv (fun y => AF S D Ψ α y z0 z1 * t + BF S D Ψ α y z0 z1 * (t ^ 2 / 2)) x
      = deriv (fun y => AF S D Ψ α y z0 z1) x * t + deriv (fun y => BF S D Ψ α y z0 z1) x * (t ^ 2 / 2) :=
    ((hAy.hasDerivAt.mul_const t).add (hBy.hasDerivAt.mul_const (t ^ 2 / 2))).deriv
  have d0 : deriv (fun s => AF S D Ψ α x s z1 * t + BF S D Ψ α x s z1 * (t ^ 2 / 2)) z0
      = deriv (fun s => AF S D Ψ α x s z1) z0 * t + deriv (fun s => BF S D Ψ α x s z1) z0 * (t ^ 2 / 2) :=
    ((hA0.hasDerivAt.mul_const t).add (hB0.hasDerivAt.mul_const (t ^ 2 / 2))).deriv
  have d1 : deriv (fun r => AF S D Ψ α x z0 r * t + BF S D Ψ α x z0 r * (t ^ 2 / 2)) z1
      = deriv (fun r => AF S D Ψ α x z0 r) z1 * t + deriv (fun r => BF S D Ψ α x z0 r) z1 * (t ^ 2 / 2) :=
    ((hA1.hasDerivAt.mul_const t).add (hB1.hasDerivAt.mul_const (t ^ 2 / 2))).deriv
  rw [ey, e0, e1, dy, d0, d1]
  ring

/-! ### `B = 6Ψu₁E⁻³` and the cancellation -/

/-- `t ↦ E(u₀, u₁ + t)⁻²` has derivative `−4(u₁ + t)E⁻³`. -/
theorem hasDerivAt_Einv2 {k u0 u1 r : ℝ} (hal : alG k u0 ≠ 0) :
    HasDerivAt (fun t => (EJq k u0 (u1 + t))⁻¹ ^ 2) (-(4 * (u1 + r) * (EJq k u0 (u1 + r))⁻¹ ^ 3)) r := by
  have hE : HasDerivAt (fun t => EJq k u0 (u1 + t)) (2 * (u1 + r)) r := by
    unfold EJq
    have := (((hasDerivAt_id r).const_add u1).pow 2).const_add (alG k u0 ^ 2)
    exact this.congr_deriv (by norm_num)
  have hne : EJq k u0 (u1 + r) ≠ 0 := (EJq_pos hal).ne'
  have h := (hE.inv hne).pow 2
  refine h.congr_deriv ?_
  simp only [Pi.inv_apply, Pi.pow_apply, Pi.mul_apply, id]
  norm_num
  field_simp
  ring

/-- `t ↦ (u₁ + t)E(u₀, u₁ + t)⁻³` has derivative `E⁻³ − 6(u₁ + t)²E⁻⁴`. -/
theorem hasDerivAt_uEinv3 {k u0 u1 r : ℝ} (hal : alG k u0 ≠ 0) :
    HasDerivAt (fun t => (u1 + t) * (EJq k u0 (u1 + t))⁻¹ ^ 3)
      ((EJq k u0 (u1 + r))⁻¹ ^ 3 - 6 * (u1 + r) ^ 2 * (EJq k u0 (u1 + r))⁻¹ ^ 4) r := by
  have hE : HasDerivAt (fun t => EJq k u0 (u1 + t)) (2 * (u1 + r)) r := by
    unfold EJq
    have := (((hasDerivAt_id r).const_add u1).pow 2).const_add (alG k u0 ^ 2)
    exact this.congr_deriv (by norm_num)
  have hne : EJq k u0 (u1 + r) ≠ 0 := (EJq_pos hal).ne'
  have h := ((hasDerivAt_id r).const_add u1).mul ((hE.inv hne).pow 3)
  refine h.congr_deriv ?_
  simp only [Pi.inv_apply, Pi.pow_apply, Pi.mul_apply, id]
  norm_num
  field_simp
  ring

/-- **`B = 6Ψu₁E⁻³`** at `y` (where `al(a₀ + z₀) ≠ 0`). -/
theorem BF_eq (Ψ : ℝ → ℝ) (α y s r : ℝ) (hal : alG (S.k y) (aV D α y 0 + s) ≠ 0) :
    BF S D Ψ α y s r = 6 * Ψ y * ((aV D α y 1 + r) * (EJq (S.k y) (aV D α y 0 + s) (aV D α y 1 + r))⁻¹ ^ 3) := by
  have hY : ∀ t, YD4 S D Ψ α y s t = Ψ y * (-(EJq (S.k y) (aV D α y 0 + s) (aV D α y 1 + t))⁻¹ ^ 2
      - dFX S 4 y (aV D α y)) := by
    intro t
    unfold YD4 D4f dFX
    rw [dF4_eq (U := shift3 (aV D α y) s t 0)]
    obtain ⟨b0, b1, -, -, -⟩ := shift3_apply (aV D α y) s t 0
    simp only [cU, Cof, c001, b0, b1, Jinv_pow4]
    try ring
  have hd : deriv (fun t => YD4 S D Ψ α y s t) r
      = Ψ y * (4 * (aV D α y 1 + r) * (EJq (S.k y) (aV D α y 0 + s) (aV D α y 1 + r))⁻¹ ^ 3) := by
    have e : (fun t => YD4 S D Ψ α y s t) = fun t => Ψ y * (-(EJq (S.k y) (aV D α y 0 + s) (aV D α y 1 + t))⁻¹ ^ 2)
        - Ψ y * dFX S 4 y (aV D α y) := funext fun t => by rw [hY]; ring
    rw [e]
    have h := (((hasDerivAt_Einv2 (u1 := aV D α y 1) (r := r) hal).neg).const_mul (Ψ y)).sub_const
      (Ψ y * dFX S 4 y (aV D α y))
    exact h.deriv.trans (by ring)
  unfold BF Th
  have h3 := D3f_one_sub S D α y s r
  have e3 : Ψ y * D3f S D α y s r 1 - Ψ y * D3f S D α y s r 0 = Ψ y * cS S D c110 α y s r := by
    rw [← h3]; ring
  have c110e : cS S D c110 α y s r
      = 10 * ((EJq (S.k y) (aV D α y 0 + s) (aV D α y 1 + r))⁻¹ ^ 3 * (aV D α y 1 + r)) := by
    simp only [cS, Cof, c110, Jinv_pow6]; ring
  have : Ψ y * D3f S D α y s r 1 - (deriv (fun y => YD4 S D Ψ α y s r) y
        + deriv (fun t => YD4 S D Ψ α y t r) s * r + deriv (fun t => YD4 S D Ψ α y s t) r * 1)
      - (Ψ y * D3f S D α y s r 0 - (deriv (fun y => YD4 S D Ψ α y s r) y
        + deriv (fun t => YD4 S D Ψ α y t r) s * r + deriv (fun t => YD4 S D Ψ α y s t) r * 0))
      = (Ψ y * D3f S D α y s r 1 - Ψ y * D3f S D α y s r 0) - deriv (fun t => YD4 S D Ψ α y s t) r := by ring
  rw [this, e3, hd, c110e]; ring

/-- `c₃₀₀ = 3E⁻³ − 18u₁²E⁻⁴` at the shifted jet. -/
theorem c300_eq (α x z0 z1 : ℝ) :
    cS S D c300 α x z0 z1 = 3 * (EJq (S.k x) (aV D α x 0 + z0) (aV D α x 1 + z1))⁻¹ ^ 3
      - 18 * (aV D α x 1 + z1) ^ 2 * (EJq (S.k x) (aV D α x 0 + z0) (aV D α x 1 + z1))⁻¹ ^ 4 := by
  simp only [cS, Cof, c300]
  have e : Jinv (S.k x) (aV D α x 0 + z0) (aV D α x 1 + z1) ^ 6 * (6 * Jinv (S.k x) (aV D α x 0 + z0)
      (aV D α x 1 + z1) ^ 2 * (aV D α x 1 + z1) ^ 2 - 1)
      = 6 * Jinv (S.k x) (aV D α x 0 + z0) (aV D α x 1 + z1) ^ 8 * (aV D α x 1 + z1) ^ 2
        - Jinv (S.k x) (aV D α x 0 + z0) (aV D α x 1 + z1) ^ 6 := by ring
  rw [show -3 * Jinv (S.k x) (aV D α x 0 + z0) (aV D α x 1 + z1) ^ 6 * (6 * Jinv (S.k x) (aV D α x 0 + z0)
      (aV D α x 1 + z1) ^ 2 * (aV D α x 1 + z1) ^ 2 - 1)
      = -3 * (Jinv (S.k x) (aV D α x 0 + z0) (aV D α x 1 + z1) ^ 6 * (6 * Jinv (S.k x) (aV D α x 0 + z0)
      (aV D α x 1 + z1) ^ 2 * (aV D α x 1 + z1) ^ 2 - 1)) by ring, e, Jinv_pow8, Jinv_pow6]
  ring

/-- **The `w″³` cancellation**: `Ψ(x)c₃₀₀ − ½∂_{z₁}B = 0` (`al(a₀ + z₀) ≠ 0`). -/
theorem cubic_cancel (Ψ : ℝ → ℝ) (α x z0 z1 : ℝ) (hal : alG (S.k x) (aV D α x 0 + z0) ≠ 0) :
    Ψ x * cS S D c300 α x z0 z1 - deriv (fun r => BF S D Ψ α x z0 r) z1 / 2 = 0 := by
  have e : (fun r => BF S D Ψ α x z0 r)
      = fun r => 6 * Ψ x * ((aV D α x 1 + r) * (EJq (S.k x) (aV D α x 0 + z0) (aV D α x 1 + r))⁻¹ ^ 3) :=
    funext fun r => BF_eq S D Ψ α x z0 r hal
  rw [e, ((hasDerivAt_uEinv3 (u1 := aV D α x 1) (r := z1) hal).const_mul (6 * Ψ x)).deriv, c300_eq]
  ring

/-- `B` is differentiable in `z₁` (from `BF_eq` on all `r`). -/
theorem BF_diff1 (Ψ : ℝ → ℝ) (α x z0 z1 : ℝ) (hal : alG (S.k x) (aV D α x 0 + z0) ≠ 0) :
    DifferentiableAt ℝ (fun r => BF S D Ψ α x z0 r) z1 := by
  have e : (fun r => BF S D Ψ α x z0 r)
      = fun r => 6 * Ψ x * ((aV D α x 1 + r) * (EJq (S.k x) (aV D α x 0 + z0) (aV D α x 1 + r))⁻¹ ^ 3) :=
    funext fun r => BF_eq S D Ψ α x z0 r hal
  rw [e]
  exact (((hasDerivAt_uEinv3 (u1 := aV D α x 1) (r := z1) hal).const_mul (6 * Ψ x))).differentiableAt

end along

/-- info: 'CWFlow.Hairclip.ModM.cubic_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cubic_cancel

/-- info: 'CWFlow.Hairclip.ModM.Pex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pex_eq

/-- info: 'CWFlow.Hairclip.ModM.dF2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dF2_eq

end CWFlow.Hairclip.ModM
