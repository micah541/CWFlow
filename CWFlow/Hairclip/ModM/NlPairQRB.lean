import CWFlow.Hairclip.ModM.NlPairQRA

/-!
# Unit M6c, part B: `QRAt` from the analytic side conditions `QRHyp` (shape and vanishing proved)

Records: `writeup/lean_wp/UNITM_M6/`. With part A (`NlPairQRA`):

* `Rr_exp`: `R_rest(t) = R_rest(0) + R₁t + R₂t² + c₃₀₀t³`;
* `QR_quad`: where `A, B` are differentiable, `QR(z₀, z₁, t) = qc₀ + qc₁t + qc₂t²` for every `t`
  (the `t³` coefficient is `Ψc₃₀₀ − B_{z₁}/2 = 0`, `cubic_cancel`);
* `Q0_eq` (everywhere), `Q1_eq`, `Q2_eq` (on the box): `Q_j = qc_j`;
* vanishing: `Q₀(0) = 0` (no hypothesis), `∂_{z₀}Q₀(0) = ∂_{z₁}Q₀(0) = 0` (`F` differentiable in the slots `u₀, u₁`
  at `a`), `Q₁(0) = 0` (`A(·, 0, 0) ≡ 0`, `R₁(0, 0) = 0`);
* **`qrAt_of : QRHyp → QRAt`** and **`qrAlg_of`**. `QRHyp` collects what is left (all analytic, no algebra):
  `al ≠ 0` on the slice ball (`qrHyp_al`: from `NumE0T` via `al_pos_of`), the differentiability of `A` (in
  `y, z₀, z₁`) and of `B` (in `y, z₀`) on the open box, of `F` in the slots `u₀, u₁` at `a`, and the smoothness
  of the slices of the explicit `qc₀, qc₁, qc₂`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

section B

variable (S : Shrinker) (D : SlowData)

/-- `R₁` (the `t`-coefficient of `R_rest`). -/
def R1c (α x z0 z1 : ℝ) : ℝ :=
  (cS S D c100 α x z0 z1 + cS S D c110 α x z0 z1 * aV D α x 3) + 2 * cS S D c200 α x z0 z1 * aV D α x 2
    + 3 * cS S D c300 α x z0 z1 * aV D α x 2 ^ 2 - dFX S 2 x (aV D α x)
/-- `R₂` (the `t²`-coefficient of `R_rest`). -/
def R2c (α x z0 z1 : ℝ) : ℝ := cS S D c200 α x z0 z1 + 3 * cS S D c300 α x z0 z1 * aV D α x 2

/-- `qc₀ = ΨR_rest(z₀, z₁, 0)`. -/
def qc0 (Ψ : ℝ → ℝ) (α x z0 z1 : ℝ) : ℝ := Ψ x * Rr S D α x z0 z1 0
/-- `qc₁ = ΨR₁ − A_y − z₁A_{z₀}`. -/
def qc1 (Ψ : ℝ → ℝ) (α x z0 z1 : ℝ) : ℝ :=
  Ψ x * R1c S D α x z0 z1
    - (deriv (fun y => AF S D Ψ α y z0 z1) x + z1 * deriv (fun s => AF S D Ψ α x s z1) z0)
/-- `qc₂ = ΨR₂ − B_y/2 − z₁B_{z₀}/2 − A_{z₁}`. -/
def qc2 (Ψ : ℝ → ℝ) (α x z0 z1 : ℝ) : ℝ :=
  Ψ x * R2c S D α x z0 z1
    - (deriv (fun y => BF S D Ψ α y z0 z1) x / 2 + z1 * (deriv (fun s => BF S D Ψ α x s z1) z0 / 2)
      + deriv (fun r => AF S D Ψ α x z0 r) z1)

theorem Rr_exp (α x z0 z1 t : ℝ) :
    Rr S D α x z0 z1 t = Rr S D α x z0 z1 0 + R1c S D α x z0 z1 * t + R2c S D α x z0 z1 * t ^ 2
      + cS S D c300 α x z0 z1 * t ^ 3 := by
  unfold Rr
  rw [FX_shift S D α x z0 z1 t, FX_shift S D α x z0 z1 0]
  unfold R1c R2c
  ring

theorem Pex_zero (Ψ : ℝ → ℝ) (α x z0 z1 : ℝ) : Pex S D Ψ α x z0 z1 0 = 0 := by
  unfold Pex
  have e1 : (fun y => Pq S D Ψ α y z0 z1 0) = fun _ => 0 := funext fun y => by simp [Pq]
  have e2 : (fun t => Pq S D Ψ α x t z1 0) = fun _ => 0 := funext fun y => by simp [Pq]
  rw [e1, e2]; simp

/-- `Q₀ = qc₀` everywhere. -/
theorem Q0_eq (Ψ : ℝ → ℝ) (α x z0 z1 : ℝ) : Q0 S D Ψ α x z0 z1 = qc0 S D Ψ α x z0 z1 := by
  unfold Q0 QR qc0; rw [Pex_zero]; ring

/-- The differentiability of `A` and `B` used by the expansion (at one `(z₀, z₁)`). -/
structure ABDiff (Ψ : ℝ → ℝ) (α x z0 z1 : ℝ) : Prop where
  Ay : DifferentiableAt ℝ (fun y => AF S D Ψ α y z0 z1) x
  By : DifferentiableAt ℝ (fun y => BF S D Ψ α y z0 z1) x
  A0 : DifferentiableAt ℝ (fun s => AF S D Ψ α x s z1) z0
  B0 : DifferentiableAt ℝ (fun s => BF S D Ψ α x s z1) z0
  A1 : DifferentiableAt ℝ (fun r => AF S D Ψ α x z0 r) z1

/-- **`QR` is quadratic in `z₂`** (the `w″³` cancellation). -/
theorem QR_quad {Ψ : ℝ → ℝ} {α x z0 z1 : ℝ} (hal : alG (S.k x) (aV D α x 0 + z0) ≠ 0)
    (hd : ABDiff S D Ψ α x z0 z1) (t : ℝ) :
    QR S D Ψ α x z0 z1 t = qc0 S D Ψ α x z0 z1 + qc1 S D Ψ α x z0 z1 * t + qc2 S D Ψ α x z0 z1 * t ^ 2 := by
  have hc := cubic_cancel S D Ψ α x z0 z1 hal
  unfold QR
  rw [Rr_exp S D α x z0 z1 t, Pex_eq S D hd.Ay hd.By hd.A0 hd.B0 hd.A1 (BF_diff1 S D Ψ α x z0 z1 hal) t]
  unfold qc0 qc1 qc2
  linear_combination t ^ 3 * hc

theorem hasDerivAt_quad (c0 c1 c2 y : ℝ) :
    HasDerivAt (fun t : ℝ => c0 + c1 * t + c2 * t ^ 2) (c1 + 2 * c2 * y) y := by
  have h := (((hasDerivAt_id y).const_mul c1).const_add c0).add (((hasDerivAt_id y).pow 2).const_mul c2)
  exact h.congr_deriv (by simp; ring)

theorem deriv_quad (c0 c1 c2 : ℝ) : deriv (fun t : ℝ => c0 + c1 * t + c2 * t ^ 2) 0 = c1 := by
  rw [(hasDerivAt_quad c0 c1 c2 0).deriv]; ring

theorem iteratedDeriv2_quad (c0 c1 c2 : ℝ) : iteratedDeriv 2 (fun t : ℝ => c0 + c1 * t + c2 * t ^ 2) 0 = 2 * c2 := by
  have e : deriv (fun t : ℝ => c0 + c1 * t + c2 * t ^ 2) = fun y => c1 + 2 * c2 * y :=
    funext fun y => (hasDerivAt_quad c0 c1 c2 y).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, e]
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c2)).const_add c1
  exact h.deriv.trans (by ring)

theorem Q1_eq {Ψ : ℝ → ℝ} {α x z0 z1 : ℝ} (hal : alG (S.k x) (aV D α x 0 + z0) ≠ 0)
    (hd : ABDiff S D Ψ α x z0 z1) : Q1 S D Ψ α x z0 z1 = qc1 S D Ψ α x z0 z1 := by
  unfold Q1
  rw [show (fun t => QR S D Ψ α x z0 z1 t) = fun t => qc0 S D Ψ α x z0 z1 + qc1 S D Ψ α x z0 z1 * t
      + qc2 S D Ψ α x z0 z1 * t ^ 2 from funext (QR_quad S D hal hd), deriv_quad]

theorem Q2_eq {Ψ : ℝ → ℝ} {α x z0 z1 : ℝ} (hal : alG (S.k x) (aV D α x 0 + z0) ≠ 0)
    (hd : ABDiff S D Ψ α x z0 z1) : Q2 S D Ψ α x z0 z1 = qc2 S D Ψ α x z0 z1 := by
  unfold Q2
  rw [show (fun t => QR S D Ψ α x z0 z1 t) = fun t => qc0 S D Ψ α x z0 z1 + qc1 S D Ψ α x z0 z1 * t
      + qc2 S D Ψ α x z0 z1 * t ^ 2 from funext (QR_quad S D hal hd), iteratedDeriv2_quad]
  ring

/-! ### Vanishing at `z = 0` -/

theorem shift3_s00 (U : Fin 5 → ℝ) (s : ℝ) : shift3 U s 0 0 = Function.update U 0 (U 0 + s) := by
  funext i; fin_cases i <;> simp [shift3, Function.update]

theorem shift3_0r0 (U : Fin 5 → ℝ) (r : ℝ) : shift3 U 0 r 0 = Function.update U 1 (U 1 + r) := by
  funext i; fin_cases i <;> simp [shift3, Function.update]

theorem AF_zero (Ψ : ℝ → ℝ) (α y : ℝ) : AF S D Ψ α y 0 0 = 0 := by
  have hY : (fun y' => YD4 S D Ψ α y' 0 0) = fun _ => 0 := funext fun y' => by
    simp [YD4, D4f, shift3_zero]
  unfold AF Th
  rw [hY]
  simp [D3f, shift3_zero]

theorem R1c_zero (α x : ℝ) : R1c S D α x 0 0 = 0 := by
  unfold R1c dFX
  rw [dF2_eq]
  simp only [cS, cU, add_zero]
  ring

/-- **The analytic side conditions of `QRAt` at one point** (everything that is not algebra). -/
structure QRHyp (Ψ : ℝ → ℝ) (α x : ℝ) : Prop where
  al : ∀ z0 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), alG (S.k x) (aV D α x 0 + z0) ≠ 0
  ab : ∀ z0 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), ∀ z1 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), ABDiff S D Ψ α x z0 z1
  f0 : DifferentiableAt ℝ (fun s => FX S x (shift3 (aV D α x) s 0 0)) 0
  f1 : DifferentiableAt ℝ (fun r => FX S x (shift3 (aV D α x) 0 r 0)) 0
  s0 : ∀ z0 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), ContDiffOn ℝ 3 (fun t => qc0 S D Ψ α x z0 t) (Ioo (-(1 / 40)) (1 / 40))
  s0j : ∀ j ≤ 3, ContDiffOn ℝ (3 - j : ℕ) (fun s => iteratedDeriv j (fun t => qc0 S D Ψ α x s t) 0)
    (Ioo (-(1 / 40)) (1 / 40))
  s1 : ∀ z0 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), ContDiffOn ℝ 2 (fun t => qc1 S D Ψ α x z0 t) (Ioo (-(1 / 40)) (1 / 40))
  s1j : ∀ j ≤ 2, ContDiffOn ℝ (2 - j : ℕ) (fun s => iteratedDeriv j (fun t => qc1 S D Ψ α x s t) 0)
    (Ioo (-(1 / 40)) (1 / 40))
  s2 : ∀ z0 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), ContDiffOn ℝ 1 (fun t => qc2 S D Ψ α x z0 t) (Ioo (-(1 / 40)) (1 / 40))
  s2j : ∀ j ≤ 1, ContDiffOn ℝ (1 - j : ℕ) (fun s => iteratedDeriv j (fun t => qc2 S D Ψ α x s t) 0)
    (Ioo (-(1 / 40)) (1 / 40))

theorem mem_box {z : ℝ} (h : |z| ≤ 0.02) : z ∈ Ioo (-(1 / 40) : ℝ) (1 / 40) := by
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]

theorem zero_mem_box : (0 : ℝ) ∈ Ioo (-(1 / 40) : ℝ) (1 / 40) := by constructor <;> norm_num

/-- `iteratedDeriv j` at `0` of two functions that agree on the box. -/
theorem iteratedDeriv_eq_of_box {f g : ℝ → ℝ} (h : ∀ t ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), f t = g t) (j : ℕ) :
    iteratedDeriv j f 0 = iteratedDeriv j g 0 := by
  refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
  filter_upwards [isOpen_Ioo.mem_nhds zero_mem_box] with t ht using h t ht

/-- **M6c reduction: `QRHyp → QRAt`** (shape, vanishing and the transfer of smoothness proved). -/
theorem qrAt_of {Ψ : ℝ → ℝ} {α x : ℝ} (h : QRHyp S D Ψ α x) : QRAt S D Ψ α x := by
  have e1 : ∀ s ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), ∀ t ∈ Ioo (-(1 / 40) : ℝ) (1 / 40),
      Q1 S D Ψ α x s t = qc1 S D Ψ α x s t := fun s hs t ht => Q1_eq S D (h.al s hs) (h.ab s hs t ht)
  have e2 : ∀ s ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), ∀ t ∈ Ioo (-(1 / 40) : ℝ) (1 / 40),
      Q2 S D Ψ α x s t = qc2 S D Ψ α x s t := fun s hs t ht => Q2_eq S D (h.al s hs) (h.ab s hs t ht)
  have e0 : Q0 S D Ψ α x = qc0 S D Ψ α x := funext fun s => funext fun t => Q0_eq S D Ψ α x s t
  refine ⟨?shape, ?v0, ?v1, ?v2, ?v3, ?s0, ?s0j, ?s1, ?s1j, ?s2, ?s2j⟩
  · intro z0 z1 z2 h0 h1
    have b0 := mem_box h0
    have b1 := mem_box h1
    rw [QR_quad S D (h.al z0 b0) (h.ab z0 b0 z1 b1) z2, Q0_eq, Q1_eq S D (h.al z0 b0) (h.ab z0 b0 z1 b1),
      Q2_eq S D (h.al z0 b0) (h.ab z0 b0 z1 b1)]
  · rw [Q0_eq]; unfold qc0 Rr; rw [shift3_zero]; ring
  · -- `∂_{z₀}Q₀(0) = Ψ(∂₀F(a) − ∂₀F(a))`
    rw [e0]
    unfold pd2
    simp only [iteratedDeriv_zero, iteratedDeriv_one]
    have ef : (fun s => qc0 S D Ψ α x s 0) = fun s => Ψ x * (FX S x (shift3 (aV D α x) s 0 0)
        - FX S x (aV D α x) - (s * dFX S 0 x (aV D α x) + 0 * dFX S 1 x (aV D α x)
          + 0 * dFX S 2 x (aV D α x))) := rfl
    rw [ef]
    have hF : HasDerivAt (fun s => FX S x (shift3 (aV D α x) s 0 0)) (dFX S 0 x (aV D α x)) 0 := by
      have := h.f0.hasDerivAt
      have e : deriv (fun s => FX S x (shift3 (aV D α x) s 0 0)) 0 = dFX S 0 x (aV D α x) := by
        unfold dFX dF FX
        congr 1; funext s; rw [shift3_s00]
      rwa [e] at this
    have hl : HasDerivAt (fun s : ℝ => s * dFX S 0 x (aV D α x) + 0 * dFX S 1 x (aV D α x)
        + 0 * dFX S 2 x (aV D α x)) (dFX S 0 x (aV D α x)) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (dFX S 0 x (aV D α x))).add_const
        (0 * dFX S 1 x (aV D α x))).add_const (0 * dFX S 2 x (aV D α x))
      exact this.congr_deriv (by simp)
    have := ((hF.sub_const (FX S x (aV D α x))).sub hl).const_mul (Ψ x)
    exact this.deriv.trans (by ring)
  · rw [e0]
    unfold pd2
    simp only [iteratedDeriv_zero, iteratedDeriv_one]
    have ef : (fun t => qc0 S D Ψ α x 0 t) = fun t => Ψ x * (FX S x (shift3 (aV D α x) 0 t 0)
        - FX S x (aV D α x) - (0 * dFX S 0 x (aV D α x) + t * dFX S 1 x (aV D α x)
          + 0 * dFX S 2 x (aV D α x))) := rfl
    rw [ef]
    have hF : HasDerivAt (fun r => FX S x (shift3 (aV D α x) 0 r 0)) (dFX S 1 x (aV D α x)) 0 := by
      have := h.f1.hasDerivAt
      have e : deriv (fun r => FX S x (shift3 (aV D α x) 0 r 0)) 0 = dFX S 1 x (aV D α x) := by
        unfold dFX dF FX
        congr 1; funext r; rw [shift3_0r0]
      rwa [e] at this
    have hl : HasDerivAt (fun t : ℝ => 0 * dFX S 0 x (aV D α x) + t * dFX S 1 x (aV D α x)
        + 0 * dFX S 2 x (aV D α x)) (dFX S 1 x (aV D α x)) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (dFX S 1 x (aV D α x))).const_add
        (0 * dFX S 0 x (aV D α x))).add_const (0 * dFX S 2 x (aV D α x))
      exact this.congr_deriv (by simp)
    have := ((hF.sub_const (FX S x (aV D α x))).sub hl).const_mul (Ψ x)
    exact this.deriv.trans (by ring)
  · rw [Q1_eq S D (h.al 0 zero_mem_box) (h.ab 0 zero_mem_box 0 zero_mem_box)]
    unfold qc1
    rw [R1c_zero, show (fun y => AF S D Ψ α y 0 0) = fun _ => 0 from funext fun y => AF_zero S D Ψ α y]
    simp
  · intro z0 hz0
    rw [e0]; exact h.s0 z0 hz0
  · intro j hj
    rw [e0]; exact h.s0j j hj
  · intro z0 hz0
    exact (h.s1 z0 hz0).congr fun t ht => e1 z0 hz0 t ht
  · intro j hj
    exact (h.s1j j hj).congr fun s hs => iteratedDeriv_eq_of_box (fun t ht => e1 s hs t ht) j
  · intro z0 hz0
    exact (h.s2 z0 hz0).congr fun t ht => e2 z0 hz0 t ht
  · intro j hj
    exact (h.s2j j hj).congr fun s hs => iteratedDeriv_eq_of_box (fun t ht => e2 s hs t ht) j

/-- **`QRAlg` from `QRHyp`** at every point of `[0, x_χ₁]`, `|α| ≤ 5·10⁻⁴`, `Ψ = Ψ_i`. -/
theorem qrAlg_of (h : ∀ (i : Fin 3) (α : ℝ), |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi1, QRHyp S D (PsiI S D i) α x) :
    QRAlg S D := fun i α hα x hx => qrAt_of S D (h i α hα x hx)

/-- `QRHyp.al` from `NumE0T` (review RM2 R-2(c)). -/
theorem qrHyp_al {C : E02C} (hT : NumE0T S D C) (hag : 6 * (1 - C.AG_MIN) < 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) S.xChi1) {α : ℝ} (hα : |α| ≤ 5e-4) :
    ∀ z0 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), alG (S.k x) (aV D α x 0 + z0) ≠ 0 := by
  intro z0 hz0
  have hz : |z0| < 1 / 40 := abs_lt.2 ⟨hz0.1, hz0.2⟩
  have h := al_pos_of hT hx hα hz
  have e : aV D α x 0 = u0 D α x := by simp [aV]
  rw [e]
  exact (lt_of_lt_of_le (by linarith) h).ne'

end B

/-- info: 'CWFlow.Hairclip.ModM.qrAt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qrAt_of

/-- info: 'CWFlow.Hairclip.ModM.QR_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms QR_quad

/-- info: 'CWFlow.Hairclip.ModM.qrHyp_al' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qrHyp_al

end CWFlow.Hairclip.ModM
