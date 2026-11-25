import CWFlow.Curve.Endgame
import CWFlow.Hairclip.EndgameCore

/-!
# Glue: the maximal flow on the circle gives the light `MaxCDF` (WP-0, HEAVY)

`writeup/lean_plan/PLAN.md` §1 ("Why the final statements stay faithful"). The only mathematics here is unpacking:

* `maxCDF_of_isMaximalCDF`: `IsMaximalCDF Tmax Φ → MaxCDF Tmax (fun q => Φ q.1 (Circle.exp q.2))`
  (`cdf` from `isCDF_of_forall_isFlow` (T4), `crit` from `cdf_maximal_shift` (T1, shifted)).
* `constsL`, `trappedL_of_trapped`: field-by-field copies (`lift (Φ t)` is `fun θ => γ (t, θ)` by `rfl`).
* `endgame_via_core`: `CWFlow.Curve.endgame`, statement of commit 7dd55a8 unchanged, re-proved from the light
  `Hairclip.endgame_core`; `not_extendable` is derived here from `IsMaximalCDF.maximal`. The `example`s at the end
  check that the statement is literally the old one.

HEAVY (imports the `IsFlow` closure): compile only in the batched heavy builds (PLAN §3, batch H1,
`lq.sh CWFlow/HairclipGlue/OfFlow.lean 6500`). No light file may import this file.
-/

open Set Function Filter
open scoped Manifold Topology ContDiff ENNReal

noncomputable section

namespace CWFlow.HairclipGlue

open CWFlow CWFlow.Curve

/-- **The maximal flow is a light maximal CDF.** -/
theorem maxCDF_of_isMaximalCDF {Tmax : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} (h : IsMaximalCDF Tmax Φ) :
    Hairclip.MaxCDF Tmax (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) where
  cdf T hT hle := isCDF_of_forall_isFlow fun T' hT' =>
    h.flow T' hT'.1 (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hT).2 hT'.2) hle)
  crit t₀ ht₀ hlt htop K := by
    obtain ⟨-, -, -, hcrit⟩ := cdf_maximal_shift h.flow h.maximal ht₀ hlt
    have hne : Tmax - ENNReal.ofReal t₀ ≠ ⊤ := ne_top_of_le_ne_top htop tsub_le_self
    obtain ⟨s, hs, hK⟩ := hcrit hne K
    have e : (Tmax - ENNReal.ofReal t₀).toReal = Tmax.toReal - t₀ := by
      rw [ENNReal.toReal_sub_of_le hlt.le htop, ENNReal.toReal_ofReal ht₀]
    rw [e] at hs
    exact ⟨t₀ + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hK⟩

/-- The constants, field by field. -/
def constsL (k : EndgameConsts) : Hairclip.EndgameConstsL :=
  ⟨k.abar, k.Cp, k.Θ, k.ℓ, k.ρtip, k.R, k.Cfar, k.Kfar⟩

/-- `Trapped` for `Φ` is `TrappedL` for its lift, field by field. -/
theorem trappedL_of_trapped {Tmax Tf : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConsts} (h : Trapped Tmax Tf Φ t₁ lam p k) :
    Hairclip.TrappedL Tmax Tf (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) t₁ lam p (constsL k) where
  t₁_pos := h.t₁_pos
  t₁_lt := h.t₁_lt
  Tf_le := h.Tf_le
  frame_end := h.frame_end
  abar_nonneg := h.abar_nonneg
  abar_lt := h.abar_lt
  Θ_pos := h.Θ_pos
  ℓ_pos := h.ℓ_pos
  axis := h.axis
  energy := h.energy
  tip := h.tip
  far := h.far
  lam_pos := h.lam_pos
  scale := h.scale
  centre := h.centre

/-- **`CWFlow.Curve.endgame`, re-proved through the light core** (statement unchanged). -/
theorem endgame_via_core {Tmax Tf : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConsts} (hΦ : IsMaximalCDF Tmax Φ) (h : Trapped Tmax Tf Φ t₁ lam p k) :
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusion Tmax Tf Φ t₁ lam p k T pstar := by
  obtain ⟨T, pstar, hC⟩ := Hairclip.endgame_core (maxCDF_of_isMaximalCDF hΦ) (trappedL_of_trapped h)
  exact ⟨T, pstar,
  { T_eq := hC.T_eq
    Tf_eq := hC.Tf_eq
    t₁_lt_T := hC.t₁_lt_T
    T_le := hC.T_le
    scale_bounds := hC.scale_bounds
    lam_tendsto := hC.lam_tendsto
    not_extendable := fun T' Ψ hT' hΨ hΨ0 => by
      have := (hΦ.maximal T' Ψ hT' hΨ hΨ0).1
      rw [hC.T_eq] at this
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 this).1
    pstar_axis := hC.pstar_axis
    centre_bound := hC.centre_bound
    centre_tendsto := hC.centre_tendsto
    rate := hC.rate
    tip_energy := hC.tip_energy
    energy_tendsto := hC.energy_tendsto
    bdd_off := hC.bdd_off
    unbdd_near := hC.unbdd_near }⟩

/-! ### Acceptance (PLAN §1, WP-0): the statement of commit 7dd55a8, unchanged -/

/-- The old statement, written out verbatim (`Endgame.lean:175–177`), proved by the new proof. -/
example : ∀ {Tmax Tf : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConsts}, IsMaximalCDF Tmax Φ → Trapped Tmax Tf Φ t₁ lam p k →
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusion Tmax Tf Φ t₁ lam p k T pstar :=
  @endgame_via_core

/-- The type of the committed theorem itself, proved by the new proof. -/
example : type_of% @CWFlow.Curve.endgame := @endgame_via_core

/-! ## Axiom audit -/

/-- info: 'CWFlow.HairclipGlue.maxCDF_of_isMaximalCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms maxCDF_of_isMaximalCDF
/-- info: 'CWFlow.HairclipGlue.trappedL_of_trapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trappedL_of_trapped
/-- info: 'CWFlow.HairclipGlue.endgame_via_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_via_core

end CWFlow.HairclipGlue
