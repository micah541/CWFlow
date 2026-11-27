import CWFlow.Hairclip.K6.EIStatement
import CWFlow.Hairclip.DefsEnergy
import CWFlow.Hairclip.LemmaO.Smoothstep

/-!
# K6: the weight `W = e^{−ψ}` of `E_I` is a `WJet4` on `[10.25, 60]`

`ei_lemma_v4c_v44.tex:40`: `W = e^{−ψ}`, `ψ′ = (1 − s)·4x/(1 + x²) + s φ′`, `s = S₇((x − 30.25)/8)` (WP-8:
`Step3.dpsi`, `Step3.wW`). `S₇` is `C³` (its first three derivatives vanish at `0` and `1`), so `ψ′ ∈ C³` and
`P_j := ψ^{(j)}`, `j ≤ 4`, exist and are continuous. Here `P₂ = (ψ′)′`, `P₃ = (ψ′)″`, `P₄ = (ψ′)‴` are Lean `deriv`s
of the explicit `dpsi`; the certified numbers of `NumericsK6` are bounds on expressions in these.
Also: `ψ′ ≥ 0` for `x ≥ 0` (so the certified `PSI1 = sup ψ′` bounds `|ψ′|`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.K6

open CWFlow.Hairclip.Step3

/-! ### `S₇ ∈ C³` -/

/-- `S₇′ = 140t³ − 420t⁴ + 420t⁵ − 140t⁶` on `[0, 1]` (`= 140 t³(1 − t)³`). -/
def s7p1 (t : ℝ) : ℝ := 140 * t ^ 3 - 420 * t ^ 4 + 420 * t ^ 5 - 140 * t ^ 6
/-- `S₇″`. -/
def s7p2 (t : ℝ) : ℝ := 420 * t ^ 2 - 1680 * t ^ 3 + 2100 * t ^ 4 - 840 * t ^ 5
/-- `S₇‴`. -/
def s7p3 (t : ℝ) : ℝ := 840 * t - 5040 * t ^ 2 + 8400 * t ^ 3 - 4200 * t ^ 4
/-- `S₇⁗` (does not vanish at `0`: `S₇` is exactly `C³`). -/
def s7p4 (t : ℝ) : ℝ := 840 - 10080 * t + 25200 * t ^ 2 - 16800 * t ^ 3

theorem hasDerivAt_s7p0 (t : ℝ) : HasDerivAt smooth7Poly (s7p1 t) t :=
  (hasDerivAt_smooth7Poly t).congr_deriv (by unfold s7p1; ring)

theorem hasDerivAt_s7p1 (t : ℝ) : HasDerivAt s7p1 (s7p2 t) t := by
  have h := ((((hasDerivAt_pow 3 t).const_mul (140 : ℝ)).sub ((hasDerivAt_pow 4 t).const_mul (420 : ℝ))).add
    ((hasDerivAt_pow 5 t).const_mul (420 : ℝ))).sub ((hasDerivAt_pow 6 t).const_mul (140 : ℝ))
  exact h.congr_deriv (by unfold s7p2; push_cast; ring)

theorem hasDerivAt_s7p2 (t : ℝ) : HasDerivAt s7p2 (s7p3 t) t := by
  have h := ((((hasDerivAt_pow 2 t).const_mul (420 : ℝ)).sub ((hasDerivAt_pow 3 t).const_mul (1680 : ℝ))).add
    ((hasDerivAt_pow 4 t).const_mul (2100 : ℝ))).sub ((hasDerivAt_pow 5 t).const_mul (840 : ℝ))
  exact h.congr_deriv (by unfold s7p3; push_cast; ring)

theorem hasDerivAt_s7p3 (t : ℝ) : HasDerivAt s7p3 (s7p4 t) t := by
  have h := ((((hasDerivAt_id t).const_mul (840 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul (5040 : ℝ))).add
    ((hasDerivAt_pow 3 t).const_mul (8400 : ℝ))).sub ((hasDerivAt_pow 4 t).const_mul (4200 : ℝ))
  exact h.congr_deriv (by unfold s7p4; push_cast; ring)

theorem smooth7_eq_clamp : smooth7 = fun t => smooth7Poly (LemmaO.clamp01 t) := rfl

/-- `S₇′`, `S₇″`, `S₇‴` on `ℝ` (constant extension outside `[0, 1]`). -/
def sm1 (t : ℝ) : ℝ := s7p1 (LemmaO.clamp01 t)
def sm2 (t : ℝ) : ℝ := s7p2 (LemmaO.clamp01 t)
def sm3 (t : ℝ) : ℝ := s7p3 (LemmaO.clamp01 t)

theorem hasDerivAt_smooth7 (t : ℝ) : HasDerivAt smooth7 (sm1 t) t := by
  rw [smooth7_eq_clamp]
  exact LemmaO.hasDerivAt_comp_clamp01 hasDerivAt_s7p0 (by simp [s7p1]) (by norm_num [s7p1]) t

theorem hasDerivAt_sm1 (t : ℝ) : HasDerivAt sm1 (sm2 t) t :=
  LemmaO.hasDerivAt_comp_clamp01 hasDerivAt_s7p1 (by simp [s7p2]) (by norm_num [s7p2]) t

theorem hasDerivAt_sm2 (t : ℝ) : HasDerivAt sm2 (sm3 t) t :=
  LemmaO.hasDerivAt_comp_clamp01 hasDerivAt_s7p2 (by simp [s7p3]) (by norm_num [s7p3]) t

theorem continuous_sm3 : Continuous sm3 := by
  unfold sm3 s7p3; exact (by fun_prop : Continuous fun u : ℝ => 840 * u - 5040 * u ^ 2 + 8400 * u ^ 3 - 4200 * u ^ 4).comp
    (continuous_const.max (continuous_id.min continuous_const))

theorem contDiff_smooth7 : ContDiff ℝ 3 smooth7 := by
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_smooth7 t).differentiableAt, by simp, ?_⟩
  rw [show deriv smooth7 = sm1 from funext fun t => (hasDerivAt_smooth7 t).deriv]
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_sm1 t).differentiableAt, by simp, ?_⟩
  rw [show deriv sm1 = sm2 from funext fun t => (hasDerivAt_sm1 t).deriv, contDiff_one_iff_deriv,
    show deriv sm2 = sm3 from funext fun t => (hasDerivAt_sm2 t).deriv]
  exact ⟨fun t => (hasDerivAt_sm2 t).differentiableAt, continuous_sm3⟩

/-! ### `ψ′ ∈ C³` -/

theorem contDiff_dphi : ContDiff ℝ 3 dphi := by
  have h : ContDiff ℝ 3 fun x : ℝ => (1 + x ^ 2) ^ (-(1 / 3) : ℝ) :=
    ContDiff.rpow_const_of_ne (by fun_prop) fun x => by positivity
  unfold dphi
  exact (contDiff_id.div_const 3).mul h

theorem contDiff_blendW : ContDiff ℝ 3 blendW := by
  unfold blendW
  exact contDiff_smooth7.comp ((contDiff_id.sub contDiff_const).div_const 8)

theorem contDiff_dpsi : ContDiff ℝ 3 dpsi := by
  have hr : ContDiff ℝ 3 fun x : ℝ => 4 * x / (1 + x ^ 2) :=
    ContDiff.div (by fun_prop) (by fun_prop) fun x => by positivity
  unfold dpsi
  exact ((contDiff_const.sub contDiff_blendW).mul hr).add (contDiff_blendW.mul contDiff_dphi)

/-- `P₂ = ψ″`, `P₃ = ψ‴`, `P₄ = ψ⁗` of the `E_I` weight (Lean `deriv`s of `dpsi = ψ′`). -/
def psiP2 : ℝ → ℝ := deriv dpsi
def psiP3 : ℝ → ℝ := deriv psiP2
def psiP4 : ℝ → ℝ := deriv psiP3

theorem dpsi_jets :
    Differentiable ℝ dpsi ∧ Differentiable ℝ psiP2 ∧ Differentiable ℝ psiP3 ∧ Continuous psiP4 := by
  have h := contDiff_dpsi
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv] at h
  obtain ⟨d0, -, h2⟩ := h
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at h2
  obtain ⟨d1, -, h1⟩ := h2
  rw [contDiff_one_iff_deriv] at h1
  exact ⟨d0, d1, h1.1, h1.2⟩

theorem continuous_dpsi : Continuous dpsi := dpsi_jets.1.continuous

theorem hasDerivAt_psi (x : ℝ) : HasDerivAt psi (dpsi x) x :=
  (continuous_dpsi.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem hasDerivAt_wW (x : ℝ) : HasDerivAt wW (-(dpsi x * wW x)) x := by
  have h := ((hasDerivAt_psi x).neg).exp
  unfold wW
  exact h.congr_deriv (by simp only [Pi.neg_apply]; ring)

theorem continuous_wW : Continuous wW :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_wW x).continuousAt

/-- **The `E_I` weight is a `WJet4` on every interval** (here used on `[10.25, 60]`). -/
theorem wJet4_wW (a b : ℝ) : WJet4 a b wW dpsi psiP2 psiP3 psiP4 where
  pos x _ := wW_pos x
  cW := continuous_wW.continuousOn
  dW x _ := hasDerivAt_wW x
  p1 := ⟨continuous_dpsi.continuousOn, dpsi_jets.2.1.continuous.continuousOn,
    fun x _ => (dpsi_jets.1 x).hasDerivAt⟩
  p2 := ⟨dpsi_jets.2.1.continuous.continuousOn, dpsi_jets.2.2.1.continuous.continuousOn,
    fun x _ => (dpsi_jets.2.1 x).hasDerivAt⟩
  p3 := ⟨dpsi_jets.2.2.1.continuous.continuousOn, dpsi_jets.2.2.2.continuousOn,
    fun x _ => (dpsi_jets.2.2.1 x).hasDerivAt⟩

/-- `ψ′ ≥ 0` on `x ≥ 0`. -/
theorem dpsi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ dpsi x := by
  have hs0 := smooth7_nonneg ((x - xW0) / 8)
  have hs1 := smooth7_le_one ((x - xW0) / 8)
  have hr : 0 ≤ 4 * x / (1 + x ^ 2) := by positivity
  have hp : 0 ≤ dphi x := by unfold dphi; positivity
  unfold dpsi blendW
  have := mul_nonneg (sub_nonneg.2 hs1) hr
  have := mul_nonneg hs0 hp
  linarith

end CWFlow.Hairclip.K6
