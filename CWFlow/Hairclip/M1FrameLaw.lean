import CWFlow.Hairclip.EndgameCore

/-!
# WP-11 (a), (e): the frame law of M1 from the modulation ODE

`writeup/lean_plan/PLAN.md`, WP-11 (a) and (e); `writeup/lean_m1/M1_REPORT_v2.md`, "Hypotheses that remain"
(`Tf_le`, `frame_end`, the frame law). Texts (paths relative to `/home/claude/s1spec/writeup/`, `v44/` =
`lemmaU/bulk/fix27_texts_v44/`):

* `v44/U1_regularity_v44.tex:137–139` (eq. `U:eq:ode`): the modulation ODE `t′ = λ⁴`, `λ′ = −(¼ − a)λ`, `ξ′ = −λb`
  in rescaled time `τ`;
* `v44/continuation_v44.tex:101` (§5.1): `λ(τ) ∈ λ₁e^{−(¼±ā)(τ−τ₁)}`, `T − t ∈ [λ⁴/(1+4ā), λ⁴/(1−4ā)]`;
  `:104` (§5.2): `|p_τ| ≤ C b̄ λ`, `|p⋆ − p(t₁)| ≤ C b̄ λ₁/(¼ − ā)`;
* `v44/continuation_v44.tex:86` and `bootstrap_v44.tex:88, 106` ((P2′)(c)): the modulation continues until
  `t → t₁ + T_max` or the box fails; `T_max = ∫ λ⁴ dτ` if `τ_mod < ∞`.

**Lean form.** The path `τ ↦ (t, λ, ξ)(τ)` lives on `J = [τ₁, τ₁ + D_m)` (`modDom`, `D_m ∈ (0, ∞]` the length of
the modulation interval) and solves the ODE as derivatives *within* `J` (weaker than two-sided derivatives, so the
statements are stronger). The physical-time functions `λ(t)`, `p(t) = ξ(t) e₁` of M1 are `lamP`, `pP` (through the
inverse of the strictly increasing `t`), and the frame end is `T_f = sup_J t` (`physEnd`). Proved:

* `frameDom t₁ T_f = t(J)` (`mem_frameDom`, `exists_of_mem_frameDom`);
* the frame law of `TrappedL` in integrated form (`FrameOut`): `λ > 0`, `(1 ∓ 4ā)(t − s) ≶ λ(s)⁴ − λ(t)⁴`,
  `‖p(t) − p(s)‖ ≤ C_p (λ(s) − λ(t))` for every `C_p ≥ b̄/(¼ − ā)`, `p` on the axis, `t₁ < T_f`;
  no derivative of the inverse function is needed (monotone combinations in `τ`);
* `Tf_le` from `t(J) ⊆ [0, T_max)`;
* `frame_end` (M1 v2): if `D_m = ∞`, then `λ(τ) ≤ λ₁ e^{−(¼ − ā)(τ − τ₁)}` and `λ` is not bounded below (proved);
  if `D_m < ∞`, `T_f = T_max` is the hypothesis `P2cEnd` ((P2′)(c) together with the closure of BS on
  `[τ₁, τ_mod)`, i.e. the box never fails).
-/

open Set Function Filter
open scoped Topology ENNReal NNReal

noncomputable section

namespace CWFlow.Hairclip.M1

open CWFlow.Curve

/-! ### The modulation interval -/

/-- The modulation interval `J = [τ₁, τ₁ + D_m)` (`D_m ∈ [0, ∞]`, `ofReal (τ − τ₁) < D_m`). -/
def modDom (τ₁ : ℝ) (Dm : ℝ≥0∞) : Set ℝ := {τ | τ₁ ≤ τ ∧ ENNReal.ofReal (τ - τ₁) < Dm}

theorem modDom_ordConnected (τ₁ : ℝ) (Dm : ℝ≥0∞) : (modDom τ₁ Dm).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => ⟨hx.1.trans hz.1,
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith [hz.2])) hy.2⟩⟩

theorem self_mem_modDom {τ₁ : ℝ} {Dm : ℝ≥0∞} (h : 0 < Dm) : τ₁ ∈ modDom τ₁ Dm :=
  ⟨le_rfl, by simpa using h⟩

/-- `J` is open on the right. -/
theorem exists_gt_mem_modDom {τ₁ τ : ℝ} {Dm : ℝ≥0∞} (hτ : τ ∈ modDom τ₁ Dm) :
    ∃ τ' ∈ modDom τ₁ Dm, τ < τ' := by
  obtain ⟨r, hr, hrD⟩ := exists_real_btwn_ofReal hτ.2
  exact ⟨τ₁ + r, ⟨by linarith [hτ.1], by simpa using hrD⟩, by linarith⟩

/-! ### Monotonicity from one-sided derivatives on an order-connected set -/

section mono

variable {D : Set ℝ} {f f' : ℝ → ℝ}

theorem hasDerivAt_of_mem_interior (hf : ∀ x ∈ D, HasDerivWithinAt f (f' x) D x) {x : ℝ}
    (hx : x ∈ interior D) : HasDerivAt f (f' x) x :=
  (hf x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.1 hx)

theorem continuousOn_of_hasDerivWithinAt (hf : ∀ x ∈ D, HasDerivWithinAt f (f' x) D x) :
    ContinuousOn f D := fun x hx => (hf x hx).continuousWithinAt

theorem antitoneOn_of_hasDerivWithinAt (hD : D.OrdConnected)
    (hf : ∀ x ∈ D, HasDerivWithinAt f (f' x) D x) (h : ∀ x ∈ D, f' x ≤ 0) : AntitoneOn f D :=
  antitoneOn_of_deriv_nonpos hD.convex (continuousOn_of_hasDerivWithinAt hf)
    (fun x hx => (hasDerivAt_of_mem_interior hf hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hasDerivAt_of_mem_interior hf hx).deriv]; exact h x (interior_subset hx))

theorem monotoneOn_of_hasDerivWithinAt (hD : D.OrdConnected)
    (hf : ∀ x ∈ D, HasDerivWithinAt f (f' x) D x) (h : ∀ x ∈ D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_deriv_nonneg hD.convex (continuousOn_of_hasDerivWithinAt hf)
    (fun x hx => (hasDerivAt_of_mem_interior hf hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hasDerivAt_of_mem_interior hf hx).deriv]; exact h x (interior_subset hx))

theorem strictMonoOn_of_hasDerivWithinAt (hD : D.OrdConnected)
    (hf : ∀ x ∈ D, HasDerivWithinAt f (f' x) D x) (h : ∀ x ∈ D, 0 < f' x) : StrictMonoOn f D :=
  strictMonoOn_of_deriv_pos hD.convex (continuousOn_of_hasDerivWithinAt hf)
    (fun x hx => by rw [(hasDerivAt_of_mem_interior hf hx).deriv]; exact h x (interior_subset hx))

end mono

/-! ### The modulation ODE -/

/-- **The modulation ODE** (`U1_regularity_v44.tex:137–139`, without the `α`-component) on `J = [τ₁, τ₁ + D_m)`,
with `|a| ≤ ā`, `|b| ≤ b̄` (member (F2), `bootstrap_v44.tex:38`: `ā_F = 10⁻⁶`). -/
structure ModLaw (τ₁ : ℝ) (Dm : ℝ≥0∞) (t lam xi a b : ℝ → ℝ) (abar bbar : ℝ) : Prop where
  Dm_pos : 0 < Dm
  lam_pos : ∀ τ ∈ modDom τ₁ Dm, 0 < lam τ
  t_deriv : ∀ τ ∈ modDom τ₁ Dm, HasDerivWithinAt t (lam τ ^ 4) (modDom τ₁ Dm) τ
  lam_deriv : ∀ τ ∈ modDom τ₁ Dm, HasDerivWithinAt lam (-(1 / 4 - a τ) * lam τ) (modDom τ₁ Dm) τ
  xi_deriv : ∀ τ ∈ modDom τ₁ Dm, HasDerivWithinAt xi (-(lam τ * b τ)) (modDom τ₁ Dm) τ
  a_le : ∀ τ ∈ modDom τ₁ Dm, |a τ| ≤ abar
  b_le : ∀ τ ∈ modDom τ₁ Dm, |b τ| ≤ bbar

namespace ModLaw

variable {τ₁ : ℝ} {Dm : ℝ≥0∞} {t lam xi a b : ℝ → ℝ} {abar bbar : ℝ}
  (hM : ModLaw τ₁ Dm t lam xi a b abar bbar)
include hM

theorem abar_nonneg : 0 ≤ abar := (abs_nonneg _).trans (hM.a_le τ₁ (self_mem_modDom hM.Dm_pos))

theorem bbar_nonneg : 0 ≤ bbar := (abs_nonneg _).trans (hM.b_le τ₁ (self_mem_modDom hM.Dm_pos))

/-- `t` is strictly increasing on `J` (`t′ = λ⁴ > 0`). -/
theorem t_strictMonoOn : StrictMonoOn t (modDom τ₁ Dm) :=
  strictMonoOn_of_hasDerivWithinAt (modDom_ordConnected τ₁ Dm) hM.t_deriv
    fun τ hτ => pow_pos (hM.lam_pos τ hτ) 4

theorem t_continuousOn : ContinuousOn t (modDom τ₁ Dm) := continuousOn_of_hasDerivWithinAt hM.t_deriv

/-- `λ` is non-increasing on `J` (`λ′ = −(¼ − a)λ ≤ 0` for `4ā < 1`). -/
theorem lam_antitoneOn (ha4 : 4 * abar < 1) : AntitoneOn lam (modDom τ₁ Dm) :=
  antitoneOn_of_hasDerivWithinAt (modDom_ordConnected τ₁ Dm) hM.lam_deriv fun τ hτ => by
    have h1 := (le_abs_self (a τ)).trans (hM.a_le τ hτ)
    have h2 := hM.lam_pos τ hτ
    nlinarith

/-- **Scale law in integrated form** (`continuation_v44.tex:101`): for `σ ≤ τ` in `J`,
`(1 − 4ā)(t(τ) − t(σ)) ≤ λ(σ)⁴ − λ(τ)⁴ ≤ (1 + 4ā)(t(τ) − t(σ))`. -/
theorem scale_tau {σ τ : ℝ} (hσ : σ ∈ modDom τ₁ Dm) (hτ : τ ∈ modDom τ₁ Dm) (hστ : σ ≤ τ) :
    (1 - 4 * abar) * (t τ - t σ) ≤ lam σ ^ 4 - lam τ ^ 4 ∧
      lam σ ^ 4 - lam τ ^ 4 ≤ (1 + 4 * abar) * (t τ - t σ) := by
  have hd : ∀ (c : ℝ), ∀ x ∈ modDom τ₁ Dm, HasDerivWithinAt (fun y => lam y ^ 4 + c * t y)
      (4 * lam x ^ 3 * (-(1 / 4 - a x) * lam x) + c * lam x ^ 4) (modDom τ₁ Dm) x :=
    fun c x hx => (((hM.lam_deriv x hx).pow 4).add ((hM.t_deriv x hx).const_mul c)).congr_deriv
      (by rw [show (4 : ℕ) - 1 = 3 from rfl]; push_cast; ring)
  have hA := antitoneOn_of_hasDerivWithinAt (modDom_ordConnected τ₁ Dm) (hd (1 - 4 * abar)) fun x hx => by
    have h1 := (le_abs_self (a x)).trans (hM.a_le x hx)
    have h2 := pow_pos (hM.lam_pos x hx) 4
    have e : 4 * lam x ^ 3 * (-(1 / 4 - a x) * lam x) + (1 - 4 * abar) * lam x ^ 4 =
        4 * lam x ^ 4 * (a x - abar) := by ring
    rw [e]; nlinarith
  have hB := monotoneOn_of_hasDerivWithinAt (modDom_ordConnected τ₁ Dm) (hd (1 + 4 * abar)) fun x hx => by
    have h1 := (neg_abs_le (a x)).trans' (neg_le_neg (hM.a_le x hx))
    have h2 := pow_pos (hM.lam_pos x hx) 4
    have e : 4 * lam x ^ 3 * (-(1 / 4 - a x) * lam x) + (1 + 4 * abar) * lam x ^ 4 =
        4 * lam x ^ 4 * (a x + abar) := by ring
    rw [e]; nlinarith
  have e1 := hA hσ hτ hστ
  have e2 := hB hσ hτ hστ
  simp only at e1 e2
  constructor <;> nlinarith

/-- **Centre law in integrated form** (`continuation_v44.tex:104`): for `σ ≤ τ` in `J`,
`|ξ(τ) − ξ(σ)| ≤ b̄/(¼ − ā) · (λ(σ) − λ(τ))`. -/
theorem centre_tau (ha4 : 4 * abar < 1) {σ τ : ℝ} (hσ : σ ∈ modDom τ₁ Dm) (hτ : τ ∈ modDom τ₁ Dm)
    (hστ : σ ≤ τ) : |xi τ - xi σ| ≤ bbar / (1 / 4 - abar) * (lam σ - lam τ) := by
  set C := bbar / (1 / 4 - abar) with hC
  have hc0 : 0 < 1 / 4 - abar := by linarith
  have hCe : C * (1 / 4 - abar) = bbar := by rw [hC]; exact div_mul_cancel₀ _ hc0.ne'
  have hC0 : 0 ≤ C := div_nonneg hM.bbar_nonneg hc0.le
  have hd : ∀ (c : ℝ), ∀ x ∈ modDom τ₁ Dm, HasDerivWithinAt (fun y => xi y + c * lam y)
      (-(lam x * b x) + c * (-(1 / 4 - a x) * lam x)) (modDom τ₁ Dm) x :=
    fun c x hx => (hM.xi_deriv x hx).add ((hM.lam_deriv x hx).const_mul c)
  have hA := antitoneOn_of_hasDerivWithinAt (modDom_ordConnected τ₁ Dm) (hd C) fun x hx => by
    have h1 := (neg_abs_le (b x)).trans' (neg_le_neg (hM.b_le x hx))
    have h1' := (le_abs_self (a x)).trans (hM.a_le x hx)
    have h2 := hM.lam_pos x hx
    have : C * (1 / 4 - abar) * lam x ≤ C * (1 / 4 - a x) * lam x := by
      apply mul_le_mul_of_nonneg_right _ h2.le
      exact mul_le_mul_of_nonneg_left (by linarith) hC0
    have hb := abs_le.1 (hM.b_le x hx)
    have hb1 : lam x * b x ≤ lam x * bbar := mul_le_mul_of_nonneg_left hb.2 h2.le
    have hb2 : lam x * (-bbar) ≤ lam x * b x := mul_le_mul_of_nonneg_left hb.1 h2.le
    have hCe' : C * (1 / 4 - abar) * lam x = bbar * lam x := by rw [hCe]
    nlinarith
  have hB := monotoneOn_of_hasDerivWithinAt (modDom_ordConnected τ₁ Dm) (hd (-C)) fun x hx => by
    have h1 := (le_abs_self (b x)).trans (hM.b_le x hx)
    have h1' := (le_abs_self (a x)).trans (hM.a_le x hx)
    have h2 := hM.lam_pos x hx
    have : C * (1 / 4 - abar) * lam x ≤ C * (1 / 4 - a x) * lam x := by
      apply mul_le_mul_of_nonneg_right _ h2.le
      exact mul_le_mul_of_nonneg_left (by linarith) hC0
    have hb := abs_le.1 (hM.b_le x hx)
    have hb1 : lam x * b x ≤ lam x * bbar := mul_le_mul_of_nonneg_left hb.2 h2.le
    have hb2 : lam x * (-bbar) ≤ lam x * b x := mul_le_mul_of_nonneg_left hb.1 h2.le
    have hCe' : C * (1 / 4 - abar) * lam x = bbar * lam x := by rw [hCe]
    nlinarith
  have e1 := hA hσ hτ hστ
  have e2 := hB hσ hτ hστ
  simp only at e1 e2
  rw [abs_le]
  constructor <;> nlinarith

/-- **Decay of the scale** (`continuation_v44.tex:101`): `λ(τ) e^{(¼ − ā)(τ − τ₁)} ≤ λ(τ₁)` on `J`. -/
theorem lam_decay {τ : ℝ} (hτ : τ ∈ modDom τ₁ Dm) :
    lam τ * Real.exp ((1 / 4 - abar) * (τ - τ₁)) ≤ lam τ₁ := by
  set c := 1 / 4 - abar with hc
  have hd : ∀ x ∈ modDom τ₁ Dm, HasDerivWithinAt (fun y => lam y * Real.exp (c * (y - τ₁)))
      (-(1 / 4 - a x) * lam x * Real.exp (c * (x - τ₁)) + lam x * (Real.exp (c * (x - τ₁)) * (c * 1)))
      (modDom τ₁ Dm) x := fun x hx =>
    (hM.lam_deriv x hx).mul ((((hasDerivAt_id' x).sub_const τ₁).const_mul c).exp.hasDerivWithinAt)
  have hA := antitoneOn_of_hasDerivWithinAt (modDom_ordConnected τ₁ Dm) hd fun x hx => by
    have h1 := (le_abs_self (a x)).trans (hM.a_le x hx)
    have h2 := mul_pos (hM.lam_pos x hx) (Real.exp_pos (c * (x - τ₁)))
    have e : -(1 / 4 - a x) * lam x * Real.exp (c * (x - τ₁)) + lam x * (Real.exp (c * (x - τ₁)) * (c * 1)) =
        (lam x * Real.exp (c * (x - τ₁))) * (a x - abar) := by rw [hc]; ring
    rw [e]; nlinarith
  have := hA (self_mem_modDom hM.Dm_pos) hτ hτ.1
  simpa using this

/-- If `D_m = ∞`, `λ` is not bounded below on `J` (`λ(τ) ≤ λ₁e^{−(¼−ā)(τ−τ₁)} → 0`). -/
theorem lam_small_of_top (hD : Dm = ⊤) (ha4 : 4 * abar < 1) :
    ∀ ε > 0, ∃ τ ∈ modDom τ₁ Dm, lam τ ≤ ε := by
  intro ε hε
  set c := 1 / 4 - abar with hc
  have hc0 : 0 < c := by linarith
  have hl1 := hM.lam_pos τ₁ (self_mem_modDom hM.Dm_pos)
  have hτ : τ₁ + lam τ₁ / (c * ε) ∈ modDom τ₁ Dm :=
    ⟨by have := div_pos hl1 (mul_pos hc0 hε); linarith, by rw [hD]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨_, hτ, ?_⟩
  have hdec := hM.lam_decay hτ
  have hE : 1 + lam τ₁ / ε ≤ Real.exp (c * (τ₁ + lam τ₁ / (c * ε) - τ₁)) := by
    have : c * (τ₁ + lam τ₁ / (c * ε) - τ₁) = lam τ₁ / ε := by
      rw [add_sub_cancel_left, mul_div_assoc', mul_div_mul_left _ _ hc0.ne']
    rw [this]; linarith [Real.add_one_le_exp (lam τ₁ / ε)]
  have hlτ := hM.lam_pos _ hτ
  have h3 := (mul_le_mul_of_nonneg_left hE hlτ.le).trans hdec
  have e : lam (τ₁ + lam τ₁ / (c * ε)) * (1 + lam τ₁ / ε) =
      lam (τ₁ + lam τ₁ / (c * ε)) + lam (τ₁ + lam τ₁ / (c * ε)) * lam τ₁ / ε := by ring
  rw [e] at h3
  have h4 : lam (τ₁ + lam τ₁ / (c * ε)) * lam τ₁ ≤ ε * lam τ₁ := by
    have h5 : lam (τ₁ + lam τ₁ / (c * ε)) * lam τ₁ / ε ≤ lam τ₁ := by linarith
    rw [div_le_iff₀ hε] at h5; linarith
  exact le_of_mul_le_mul_right h4 hl1

end ModLaw

/-! ### Physical time -/

section phys

variable (τ₁ : ℝ) (Dm : ℝ≥0∞) (t lam xi : ℝ → ℝ)

/-- The rescaled time of the physical time `s` (inverse of `t` on `J`). -/
def tauOf (s : ℝ) : ℝ := invFunOn t (modDom τ₁ Dm) s

/-- `λ` as a function of physical time (`λ(t)` of M1). -/
def lamP (s : ℝ) : ℝ := lam (tauOf τ₁ Dm t s)

/-- The centre `p = ξ e₁` as a function of physical time (`p(t)` of M1). -/
def pP (s : ℝ) : ℂ := (xi (tauOf τ₁ Dm t s) : ℂ)

/-- The end of the frame, `T_f = sup_{τ ∈ J} t(τ)` (`t₁ + ∫_J λ⁴ dτ`). -/
def physEnd : ℝ≥0∞ := ⨆ τ ∈ modDom τ₁ Dm, ENNReal.ofReal (t τ)

/-- **(P2′)(c) at the end of the modulation interval**, together with the closure of BS on `[τ₁, τ_mod)`
(`bootstrap_v44.tex:88, 106`; `continuation_v44.tex:86`): if `τ_mod < ∞`, the box does not fail (BS holds with a
uniform gap), so the modulation reaches the maximal time, `T_f = T_max`. Open hypothesis (WP-11 (e)). -/
def P2cEnd (Tmax : ℝ≥0∞) : Prop := Dm ≠ ⊤ → physEnd τ₁ Dm t = Tmax

end phys

variable {τ₁ : ℝ} {Dm : ℝ≥0∞} {t lam xi a b : ℝ → ℝ} {abar bbar : ℝ}

namespace ModLaw

variable (hM : ModLaw τ₁ Dm t lam xi a b abar bbar)
include hM

theorem tauOf_t {τ : ℝ} (hτ : τ ∈ modDom τ₁ Dm) : tauOf τ₁ Dm t (t τ) = τ :=
  hM.t_strictMonoOn.injOn (invFunOn_mem ⟨τ, hτ, rfl⟩) hτ (invFunOn_eq ⟨τ, hτ, rfl⟩)

theorem lamP_t {τ : ℝ} (hτ : τ ∈ modDom τ₁ Dm) : lamP τ₁ Dm t lam (t τ) = lam τ := by
  simp only [lamP, hM.tauOf_t hτ]

theorem pP_t {τ : ℝ} (hτ : τ ∈ modDom τ₁ Dm) : pP τ₁ Dm t xi (t τ) = (xi τ : ℂ) := by
  simp only [pP, hM.tauOf_t hτ]

omit hM in
theorem le_physEnd {τ : ℝ} (hτ : τ ∈ modDom τ₁ Dm) : ENNReal.ofReal (t τ) ≤ physEnd τ₁ Dm t :=
  le_iSup₂ (f := fun τ (_ : τ ∈ modDom τ₁ Dm) => ENNReal.ofReal (t τ)) τ hτ

/-- `t(J) ⊆ frameDom t₁ T_f`. -/
theorem mem_frameDom (ht1 : 0 < t τ₁) {τ : ℝ} (hτ : τ ∈ modDom τ₁ Dm) :
    t τ ∈ frameDom (t τ₁) (physEnd τ₁ Dm t) := by
  have h0 := self_mem_modDom hM.Dm_pos (τ₁ := τ₁)
  obtain ⟨τ', hτ', hlt⟩ := exists_gt_mem_modDom hτ
  have hle : t τ₁ ≤ t τ := hM.t_strictMonoOn.monotoneOn h0 hτ hτ.1
  have hlt' : t τ < t τ' := hM.t_strictMonoOn hτ hτ' hlt
  refine ⟨hle, lt_of_lt_of_le ?_ (le_physEnd hτ')⟩
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hlt'

/-- `frameDom t₁ T_f ⊆ t(J)` (intermediate value theorem). -/
theorem exists_of_mem_frameDom {s : ℝ} (hs : s ∈ frameDom (t τ₁) (physEnd τ₁ Dm t)) :
    ∃ τ ∈ modDom τ₁ Dm, t τ = s := by
  have h0 := self_mem_modDom hM.Dm_pos (τ₁ := τ₁)
  obtain ⟨τ', hτ'⟩ := lt_iSup_iff.1 hs.2
  obtain ⟨hτ'J, hlt⟩ := lt_iSup_iff.1 hτ'
  have hst : s < t τ' := (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1
  have hτ₁τ' : τ₁ ≤ τ' := hτ'J.1
  have hsub : Icc τ₁ τ' ⊆ modDom τ₁ Dm := (modDom_ordConnected τ₁ Dm).out h0 hτ'J
  obtain ⟨τ, hτ, hτs⟩ := intermediate_value_Icc hτ₁τ' (hM.t_continuousOn.mono hsub) ⟨hs.1, hst.le⟩
  exact ⟨τ, hsub hτ, hτs⟩

/-- `t₁ < T_f`. -/
theorem t1_lt_physEnd (ht1 : 0 < t τ₁) : ENNReal.ofReal (t τ₁) < physEnd τ₁ Dm t :=
  (hM.mem_frameDom ht1 (self_mem_modDom hM.Dm_pos)).2

omit hM in
/-- **`Tf_le`** (M1 v2): if the path stays in the flow's interval, `T_f ≤ T_max`. -/
theorem physEnd_le {Tmax : ℝ≥0∞} (hT : ∀ τ ∈ modDom τ₁ Dm, ENNReal.ofReal (t τ) < Tmax) :
    physEnd τ₁ Dm t ≤ Tmax :=
  iSup₂_le fun τ hτ => (hT τ hτ).le

end ModLaw

/-- **The frame law of M1 in physical time**: the fields `lam_pos`, `scale`, `centre`, `axis`, `t₁_lt` of
`TrappedL`/`TrappedCoreL` for `λ(t) = lamP`, `p(t) = pP`, on `D = frameDom t₁ T_f`. -/
structure FrameOut (Tf : ℝ≥0∞) (t₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ) (abar Cp : ℝ) : Prop where
  t₁_lt : ENNReal.ofReal t₁ < Tf
  lam_pos : ∀ s ∈ frameDom t₁ Tf, 0 < lam s
  scale : ∀ s ∈ frameDom t₁ Tf, ∀ s' ∈ frameDom t₁ Tf, s ≤ s' →
    (1 - 4 * abar) * (s' - s) ≤ lam s ^ 4 - lam s' ^ 4 ∧ lam s ^ 4 - lam s' ^ 4 ≤ (1 + 4 * abar) * (s' - s)
  centre : ∀ s ∈ frameDom t₁ Tf, ∀ s' ∈ frameDom t₁ Tf, s ≤ s' → ‖p s' - p s‖ ≤ Cp * (lam s - lam s')
  axis : ∀ s ∈ frameDom t₁ Tf, (p s).im = 0

/-- **WP-11 (a): the frame law from the modulation ODE.** For every `C_p ≥ b̄/(¼ − ā)`. -/
theorem frameOut_of_modLaw (hM : ModLaw τ₁ Dm t lam xi a b abar bbar) (ht1 : 0 < t τ₁)
    (ha4 : 4 * abar < 1) {Cp : ℝ} (hCp : bbar / (1 / 4 - abar) ≤ Cp) :
    FrameOut (physEnd τ₁ Dm t) (t τ₁) (lamP τ₁ Dm t lam) (pP τ₁ Dm t xi) abar Cp where
  t₁_lt := hM.t1_lt_physEnd ht1
  lam_pos s hs := by
    obtain ⟨τ, hτ, rfl⟩ := hM.exists_of_mem_frameDom hs
    rw [hM.lamP_t hτ]; exact hM.lam_pos τ hτ
  scale s hs s' hs' hss' := by
    obtain ⟨τ, hτ, rfl⟩ := hM.exists_of_mem_frameDom hs
    obtain ⟨τ', hτ', rfl⟩ := hM.exists_of_mem_frameDom hs'
    rw [hM.lamP_t hτ, hM.lamP_t hτ']
    exact hM.scale_tau hτ hτ' ((hM.t_strictMonoOn.le_iff_le hτ hτ').1 hss')
  centre s hs s' hs' hss' := by
    obtain ⟨τ, hτ, rfl⟩ := hM.exists_of_mem_frameDom hs
    obtain ⟨τ', hτ', rfl⟩ := hM.exists_of_mem_frameDom hs'
    have hle := (hM.t_strictMonoOn.le_iff_le hτ hτ').1 hss'
    rw [hM.lamP_t hτ, hM.lamP_t hτ', hM.pP_t hτ, hM.pP_t hτ', ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    refine (hM.centre_tau ha4 hτ hτ' hle).trans ?_
    exact mul_le_mul_of_nonneg_right hCp (sub_nonneg.2 (hM.lam_antitoneOn ha4 hτ hτ' hle))
  axis s _ := by simp [pP]

/-- **WP-11 (e): `frame_end`** of `TrappedCoreL` (M1 v2, F-1). If `D_m = ∞` the second alternative is proved; if
`D_m < ∞` the first is the hypothesis `P2cEnd`. -/
theorem frame_end_of_modLaw (hM : ModLaw τ₁ Dm t lam xi a b abar bbar) (ht1 : 0 < t τ₁) (ha4 : 4 * abar < 1)
    {Tmax : ℝ≥0∞} (hP2c : P2cEnd τ₁ Dm t Tmax) :
    physEnd τ₁ Dm t = Tmax ∨
      ∀ ε > 0, ∃ s ∈ frameDom (t τ₁) (physEnd τ₁ Dm t), lamP τ₁ Dm t lam s ≤ ε := by
  by_cases hD : Dm = ⊤
  · refine Or.inr fun ε hε => ?_
    obtain ⟨τ, hτ, hl⟩ := hM.lam_small_of_top hD ha4 ε hε
    exact ⟨t τ, hM.mem_frameDom ht1 hτ, by rw [hM.lamP_t hτ]; exact hl⟩
  · exact Or.inl (hP2c hD)

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.M1.frameOut_of_modLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frameOut_of_modLaw
/-- info: 'CWFlow.Hairclip.M1.frame_end_of_modLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_end_of_modLaw
/-- info: 'CWFlow.Hairclip.M1.ModLaw.physEnd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ModLaw.physEnd_le

end CWFlow.Hairclip.M1
