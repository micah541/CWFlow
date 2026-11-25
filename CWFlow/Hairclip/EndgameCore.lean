import CWFlow.Hairclip.MaxCDF

/-!
# Endgame (M1), light core (WP-0)

Light port of `CWFlow/Curve/Endgame.lean` (M1, commit 7dd55a8), lines 50–146 (definitions) and 175–430 (`endgame`),
plus `trapped_of_frameLaw` and the paper's numbers. The maximal flow `IsMaximalCDF Tmax Φ` on the circle is replaced
by its light form `MaxCDF Tmax γ` (`Hairclip/MaxCDF.lean`) for the lifted flow `γ : ℝ × ℝ → ℂ`, and `lift (Φ t)` by
`fun θ => γ (t, θ)`. For `γ = fun q => Φ q.1 (Circle.exp q.2)` the two agree by `rfl` (`Curve/Defs.lean:36`); the
glue `CWFlow/HairclipGlue/OfFlow.lean` re-proves `CWFlow.Curve.endgame`, statement unchanged, from `endgame_core`.

Differences to `Endgame.lean`, all forced by the light/heavy split (PLAN §1):

* `EndgameConclusionL` omits `not_extendable` (it quantifies over `IsFlow`); the glue derives it from
  `IsMaximalCDF.maximal` and `T_eq`.
* Where `Endgame.lean` used `IsFlow.lift_isCDF`, `isCDF_of_forall_isFlow`, `curv_bdd_of_isFlow` and
  `cdf_maximal_shift`, this file uses `MaxCDF.cdf`, `MaxCDF.slice`, `MaxCDF.curv_bdd` and `MaxCDF.crit`.

Texts: `continuation_v44.tex` §5 (99–112), `author_items.tex` Theorem 9 (a), (b), (d), `main_v3_v44.tex`
Main Theorem (i)–(iii). All conclusions are conditional on `TrappedL`.
-/

open Set Function Filter
open scoped Topology ContDiff ENNReal NNReal

noncomputable section

namespace CWFlow.Hairclip

open CWFlow.Curve

/-! ### Definitions -/

/-- The constants of the endgame (same fields as `CWFlow.Curve.EndgameConsts`; values in `author_items.tex`
Theorem 9 and `continuation_v44.tex`). -/
structure EndgameConstsL where
  /-- `ā = sup |a|`; certified `≤ 2.14039·10⁻⁷` (`modsups_fin13v4c`). -/
  abar : ℝ
  /-- drift of the centre per unit decrease of `λ`: `C b̄/(¼ − ā)` (finite, not certified). -/
  Cp : ℝ
  /-- turning of the tip arc: `6.782`. -/
  Θ : ℝ
  /-- length of the tip arc in units of `λ`: `20.53`. -/
  ℓ : ℝ
  /-- the tip arc lies within `ρtip · λ` of `p`: `13.2`. -/
  ρtip : ℝ
  /-- far-field threshold, in units of `λ` (finite). -/
  R : ℝ
  /-- far-field curvature constant `C_far` (finite, not certified). -/
  Cfar : ℝ
  /-- Lemma O curvature bound `0.3/(50 λ₁)`. -/
  Kfar : ℝ

/-- The hypotheses of the endgame that do not involve the frame law (as `CWFlow.Curve.TrappedCore`, with
`lift (Φ t)` replaced by `fun θ => γ (t, θ)`). `D = [t₁, T_f)` (the frame interval), `T_f ≤ Tmax`. -/
structure TrappedCoreL (Tmax Tf : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) (t₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ)
    (k : EndgameConstsL) : Prop where
  /-- the hand-off time is positive (Main Theorem (i): `t₁ ≈ 4.598`). -/
  t₁_pos : 0 < t₁
  /-- the frame (and so the flow) exists at the hand-off time. -/
  t₁_lt : ENNReal.ofReal t₁ < Tf
  /-- the frame lives inside the maximal interval of the flow. -/
  Tf_le : Tf ≤ Tmax
  /-- **end of the frame**, (P2′)(c): either the frame reaches the maximal time, or `λ` is not bounded below on
  the frame. -/
  frame_end : Tf = Tmax ∨ ∀ ε > 0, ∃ t ∈ frameDom t₁ Tf, lam t ≤ ε
  abar_nonneg : 0 ≤ k.abar
  abar_lt : 4 * k.abar < 1
  Θ_pos : 0 < k.Θ
  ℓ_pos : 0 < k.ℓ
  /-- the centre is on the symmetry axis `ℝ ⊂ ℂ`. -/
  axis : ∀ t ∈ frameDom t₁ Tf, (p t).im = 0
  /-- (ii) energy bound depending only on the scale. -/
  energy : ∀ δ > 0, ∃ K : ℝ, ∀ t ∈ frameDom t₁ Tf, δ ≤ lam t → bendingEnergy (fun θ => γ (t, θ)) ≤ K
  /-- (iii) the tip arc: parameter length `≤ 2π`, length `≤ ℓ λ`, turning `≥ Θ`, within `ρtip λ` of `p`. -/
  tip : ∀ t ∈ frameDom t₁ Tf, ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * Real.pi ∧
    (∫ θ in a..b, ‖deriv (fun θ' => γ (t, θ')) θ‖) ≤ k.ℓ * lam t ∧
    k.Θ ≤ |∫ θ in a..b, curv (fun θ' => γ (t, θ')) θ * ‖deriv (fun θ' => γ (t, θ')) θ‖| ∧
    ∀ θ ∈ Icc a b, ‖γ (t, θ) - p t‖ ≤ k.ρtip * lam t
  /-- (v) far field: at distance `r ≥ R λ` from `p`, `|κ| ≤ C_far/r + K_far`. -/
  far : ∀ t ∈ frameDom t₁ Tf, ∀ θ : ℝ, k.R * lam t ≤ ‖γ (t, θ) - p t‖ →
    |curv (fun θ' => γ (t, θ')) θ| ≤ k.Cfar / ‖γ (t, θ) - p t‖ + k.Kfar

/-- **The hypotheses of the endgame** (light): `TrappedCoreL` and the frame law in integrated form. -/
structure TrappedL (Tmax Tf : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) (t₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ)
    (k : EndgameConstsL) : Prop extends TrappedCoreL Tmax Tf γ t₁ lam p k where
  lam_pos : ∀ t ∈ frameDom t₁ Tf, 0 < lam t
  scale : ∀ s ∈ frameDom t₁ Tf, ∀ t ∈ frameDom t₁ Tf, s ≤ t →
    (1 - 4 * k.abar) * (t - s) ≤ lam s ^ 4 - lam t ^ 4 ∧ lam s ^ 4 - lam t ^ 4 ≤ (1 + 4 * k.abar) * (t - s)
  centre : ∀ s ∈ frameDom t₁ Tf, ∀ t ∈ frameDom t₁ Tf, s ≤ t → ‖p t - p s‖ ≤ k.Cp * (lam s - lam t)

/-- **The conclusions of the endgame** (light): those of `CWFlow.Curve.EndgameConclusion` except
`not_extendable`, which the glue derives. -/
structure EndgameConclusionL (Tmax Tf : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) (t₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ)
    (k : EndgameConstsL) (T : ℝ) (pstar : ℂ) : Prop where
  /-- the maximal time is finite. -/
  T_eq : Tmax = ENNReal.ofReal T
  /-- the frame reaches the maximal time. -/
  Tf_eq : Tf = Tmax
  t₁_lt_T : t₁ < T
  /-- Main Theorem (i). -/
  T_le : T - t₁ ≤ lam t₁ ^ 4 / (1 - 4 * k.abar)
  /-- self-similar scale, Main Theorem (iii). -/
  scale_bounds : ∀ t ∈ Ico t₁ T, lam t ^ 4 / (1 + 4 * k.abar) ≤ T - t ∧ T - t ≤ lam t ^ 4 / (1 - 4 * k.abar)
  lam_tendsto : Tendsto lam (𝓝[<] T) (𝓝 0)
  /-- the limit point is on the axis. -/
  pstar_axis : pstar.im = 0
  centre_bound : ∀ t ∈ Ico t₁ T, ‖p t - pstar‖ ≤ k.Cp * lam t
  centre_tendsto : Tendsto p (𝓝[<] T) (𝓝 pstar)
  /-- rate, Theorem 9(b). -/
  rate : ∀ t ∈ Ico t₁ T, ∃ θ : ℝ, ‖γ (t, θ) - pstar‖ ≤ (k.ρtip + k.Cp) * lam t ∧
    k.Θ / (k.ℓ * (1 + 4 * k.abar) ^ (1 / 4 : ℝ)) * (T - t) ^ (-(1 / 4) : ℝ) ≤ |curv (fun θ' => γ (t, θ')) θ|
  /-- Theorem 9(b): `∫ κ² ds ≥ Θ²/(ℓ λ)` on an arc within `(ρtip + C_p) λ` of `p⋆`, and on the whole curve. -/
  tip_energy : ∀ t ∈ Ico t₁ T, ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * Real.pi ∧
    (∀ θ ∈ Icc a b, ‖γ (t, θ) - pstar‖ ≤ (k.ρtip + k.Cp) * lam t) ∧
    k.Θ ^ 2 / (k.ℓ * lam t) ≤
      ∫ θ in a..b, curv (fun θ' => γ (t, θ')) θ ^ 2 * ‖deriv (fun θ' => γ (t, θ')) θ‖ ∧
    k.Θ ^ 2 / (k.ℓ * lam t) ≤ bendingEnergy (fun θ => γ (t, θ))
  /-- Theorem 9(b), last sentence: `∫ κ² ds → ∞` as `t ↑ T`. -/
  energy_tendsto : ∀ K : ℝ, ∃ t₀ ∈ Ico t₁ T, ∀ t ∈ Ico t₀ T, K < bendingEnergy (fun θ => γ (t, θ))
  /-- Theorem 9(d), first half: the curvature is bounded off every disc about `p⋆`. -/
  bdd_off : ∀ r₀ > 0, ∃ C : ℝ, ∀ t ∈ Ico t₁ T, ∀ θ : ℝ, r₀ ≤ ‖γ (t, θ) - pstar‖ →
    |curv (fun θ' => γ (t, θ')) θ| ≤ C
  /-- Theorem 9(d), second half: the curvature is unbounded in every disc about `p⋆` as `t ↑ T`. -/
  unbdd_near : ∀ r₀ > 0, ∀ K : ℝ, ∃ t₀ ∈ Ico t₁ T, ∀ t ∈ Ico t₀ T, ∃ θ : ℝ,
    ‖γ (t, θ) - pstar‖ < r₀ ∧ K < |curv (fun θ' => γ (t, θ')) θ|

/-! ### The main theorem -/

/-- **Endgame (M1), light core.** A maximal curve diffusion flow (`MaxCDF`) that is trapped in the self-similar
frame on `[t₁, T_f)` has `T_f = Tmax = T < ∞`, blows up at `T` at the rate `(T − t)^{−1/4}`, and only at the
limit `p⋆` of the centre. -/
theorem endgame_core {Tmax Tf : ℝ≥0∞} {γ : ℝ × ℝ → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConstsL} (hγ : MaxCDF Tmax γ) (h : TrappedL Tmax Tf γ t₁ lam p k) :
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusionL Tmax Tf γ t₁ lam p k T pstar := by
  obtain ⟨T, hTfeq, ht₁T, hTle, hD⟩ := frameDom_eq_Ico h.t₁_lt h.abar_lt h.lam_pos h.scale
  have hmem : ∀ {t : ℝ}, t ∈ Ico t₁ T → t ∈ frameDom t₁ Tf := fun ht => by rw [hD]; exact ht
  have hT0 : 0 < T := h.t₁_pos.trans ht₁T
  have hpos : ∀ t ∈ Ico t₁ T, 0 < lam t := fun t ht => h.lam_pos t (hmem ht)
  have hsc : ∀ s ∈ Ico t₁ T, ∀ t ∈ Ico t₁ T, s ≤ t →
      (1 - 4 * k.abar) * (t - s) ≤ lam s ^ 4 - lam t ^ 4 ∧
        lam s ^ 4 - lam t ^ 4 ≤ (1 + 4 * k.abar) * (t - s) :=
    fun s hs t ht hst => h.scale s (hmem hs) t (hmem ht) hst
  have hcen : ∀ s ∈ Ico t₁ T, ∀ t ∈ Ico t₁ T, s ≤ t → ‖p t - p s‖ ≤ k.Cp * (lam s - lam t) :=
    fun s hs t ht hst => h.centre s (hmem hs) t (hmem ht) hst
  have hTmax : ENNReal.ofReal T ≤ Tmax := by rw [← hTfeq]; exact h.Tf_le
  have hofReal : ∀ {s : ℝ}, s < T → ENNReal.ofReal s < Tmax := fun hs =>
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hT0).2 hs) hTmax
  -- each time slice on `[t₁, T)` is a smooth regular closed curve
  have hslice : ∀ t ∈ Ico t₁ T, ContDiff ℝ ∞ (fun θ => γ (t, θ)) ∧
      (∀ θ, deriv (fun θ' => γ (t, θ')) θ ≠ 0) ∧ Periodic (fun θ => γ (t, θ)) (2 * Real.pi) :=
    fun t ht => hγ.slice (h.t₁_pos.trans_le ht.1) (hofReal ht.2)
  have hE : ∀ δ > 0, ∃ K, ∀ t ∈ Ico t₁ T, δ ≤ lam t → bendingEnergy (fun θ => γ (t, θ)) ≤ K := by
    intro δ hδ
    obtain ⟨K, hK⟩ := h.energy δ hδ
    exact ⟨K, fun t ht => hK t (hmem ht)⟩
  -- `λ` is not bounded below on the frame: directly in the case `τ_mod = ∞`; by the blow-up criterion if `T_f = Tmax`
  have hsmall₀ : ∀ ε > 0, ∃ s ∈ Ico t₁ T, lam s ≤ ε := by
    rcases h.frame_end with hTf | hsm
    · have hTeq : Tmax = ENNReal.ofReal T := hTf.symm.trans hTfeq
      have hunb : ∀ K, ∃ t ∈ Ico t₁ T, K < bendingEnergy (fun θ => γ (t, θ)) := by
        intro K
        have hne : Tmax ≠ ⊤ := by rw [hTeq]; exact ENNReal.ofReal_ne_top
        obtain ⟨s, hs, hK⟩ := hγ.crit t₁ h.t₁_pos.le (h.t₁_lt.trans_eq hTf) hne K
        rw [hTeq, ENNReal.toReal_ofReal hT0.le] at hs
        exact ⟨s, hs, hK⟩
      have hup : ∀ t ∈ Ico t₁ T, lam t ^ 4 ≤ (1 + 4 * k.abar) * (T - t) := fun t ht =>
        scale_upper_of_unbounded hpos h.abar_nonneg h.abar_lt hsc hE hunb ht
      intro ε hε
      obtain ⟨t₀, ht₀, h'⟩ := lam_small hpos h.abar_nonneg hup ht₁T hε
      exact ⟨t₀, ht₀, h' t₀ ⟨le_rfl, ht₀.2⟩⟩
    · intro ε hε
      obtain ⟨s, hs, hls⟩ := hsm ε hε
      rw [hD] at hs
      exact ⟨s, hs, hls⟩
  -- the scale
  have hup : ∀ t ∈ Ico t₁ T, lam t ^ 4 ≤ (1 + 4 * k.abar) * (T - t) := fun t ht =>
    scale_upper_of_small hpos h.abar_nonneg h.abar_lt hsc hsmall₀ ht
  have hlow : ∀ t ∈ Ico t₁ T, (1 - 4 * k.abar) * (T - t) ≤ lam t ^ 4 := fun t ht =>
    scale_lower hpos h.abar_lt hsc ht
  have hsmall : ∀ ε > 0, ∃ t₀ ∈ Ico t₁ T, ∀ t ∈ Ico t₀ T, lam t ≤ ε := fun ε hε =>
    lam_small hpos h.abar_nonneg hup ht₁T hε
  -- the tip curvature is unbounded: `|κ| ≥ Θ/(ℓλ) > K` near `T`
  have htipκ : ∀ K : ℝ, ∃ t₀ ∈ Ico t₁ T, ∀ t ∈ Ico t₀ T,
      ∃ θ : ℝ, |K| + 1 ≤ |curv (fun θ' => γ (t, θ')) θ| := by
    intro K
    have hΘℓ : 0 < k.Θ / (k.ℓ * (|K| + 1)) := div_pos h.Θ_pos (mul_pos h.ℓ_pos (by positivity))
    obtain ⟨t₀, ht₀, hsm⟩ := hsmall _ hΘℓ
    refine ⟨t₀, ht₀, fun t ht => ?_⟩
    have ht' : t ∈ Ico t₁ T := ⟨ht₀.1.trans ht.1, ht.2⟩
    obtain ⟨a, b, hab, -, hlen, hturn, -⟩ := h.tip t (hmem ht')
    obtain ⟨hcd, hreg, -⟩ := hslice t ht'
    have hL : 0 < k.ℓ * lam t := mul_pos h.ℓ_pos (hpos t ht')
    obtain ⟨θ, -, hκ⟩ := exists_abs_curv_ge_of_turning hcd hreg hab hL hlen hturn
    refine ⟨θ, ?_⟩
    have hl2 : lam t ≤ k.Θ / (k.ℓ * (|K| + 1)) := hsm t ht
    have hK1 : |K| + 1 ≤ k.Θ / (k.ℓ * lam t) := by
      rw [le_div_iff₀ hL]
      rw [le_div_iff₀ (mul_pos h.ℓ_pos (by positivity))] at hl2
      nlinarith
    exact hK1.trans hκ
  -- **the frame reaches the maximal time**: otherwise the flow is smooth on `[t₁, T]`, so `κ` is bounded there
  have hTeq : Tmax = ENNReal.ofReal T := by
    refine le_antisymm (not_lt.1 fun hcon => ?_) hTmax
    obtain ⟨C, hC⟩ := hγ.curv_bdd h.t₁_pos hcon
    obtain ⟨t₀, ht₀, hκ⟩ := htipκ C
    obtain ⟨θ, hθ⟩ := hκ t₀ ⟨le_rfl, ht₀.2⟩
    have := hC t₀ ⟨ht₀.1, ht₀.2.le⟩ θ
    linarith [le_abs_self C]
  -- the centre
  obtain ⟨pstar, hptend, hpbound⟩ := exists_centre_limit hpos h.abar_lt hsc hsmall hcen
  have haxis : pstar.im = 0 := by
    have h1 : Tendsto (fun t => (p t).im) (𝓝[<] T) (𝓝 pstar.im) :=
      (Complex.continuous_im.tendsto _).comp hptend
    have h2 : Tendsto (fun t => (p t).im) (𝓝[<] T) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ico_mem_nhdsLT ht₁T] with t ht
      exact (h.axis t (hmem ht)).symm
    exact tendsto_nhds_unique h1 h2
  -- the tip arc, read from `p⋆`
  have htip : ∀ t ∈ Ico t₁ T, ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * Real.pi ∧
      (∫ θ in a..b, ‖deriv (fun θ' => γ (t, θ')) θ‖) ≤ k.ℓ * lam t ∧
      k.Θ ≤ |∫ θ in a..b, curv (fun θ' => γ (t, θ')) θ * ‖deriv (fun θ' => γ (t, θ')) θ‖| ∧
      ∀ θ ∈ Icc a b, ‖γ (t, θ) - pstar‖ ≤ (k.ρtip + k.Cp) * lam t := by
    intro t ht
    obtain ⟨a, b, hab, hba, hlen, hturn, hloc⟩ := h.tip t (hmem ht)
    refine ⟨a, b, hab, hba, hlen, hturn, fun θ hθ => ?_⟩
    calc ‖γ (t, θ) - pstar‖ ≤ ‖γ (t, θ) - p t‖ + ‖p t - pstar‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ k.ρtip * lam t + k.Cp * lam t := add_le_add (hloc θ hθ) (hpbound t ht)
      _ = (k.ρtip + k.Cp) * lam t := by ring
  -- curvature at early times (`λ` bounded below): from the energy bound and T5
  have hearly : ∀ b, t₁ < b → b < T → ∃ C, ∀ t ∈ Ico t₁ b, ∀ θ, |curv (fun θ' => γ (t, θ')) θ| ≤ C := by
    intro b hb hbT
    have hcdf := hγ.cdf b (h.t₁_pos.trans hb) (hofReal hbT).le
    have hbD : b ∈ Ico t₁ T := ⟨hb.le, hbT⟩
    obtain ⟨K, hK⟩ := hE (lam b) (hpos b hbD)
    obtain ⟨C, hC⟩ := hcdf.curv_sq_le (t₀ := t₁) (K := K) ⟨h.t₁_pos, hb⟩ fun t ht =>
      hK t ⟨ht.1, ht.2.trans hbT⟩ (lam_antitone hpos h.abar_lt hsc ⟨ht.1, ht.2.trans hbT⟩ hbD ht.2.le)
    exact ⟨√C, fun t ht θ => Real.abs_le_sqrt (hC t ht θ)⟩
  refine ⟨T, pstar, ?_⟩
  exact
  { T_eq := hTeq
    Tf_eq := hTfeq.trans hTeq.symm
    t₁_lt_T := ht₁T
    T_le := hTle
    scale_bounds := fun t ht => by
      have h1 := hup t ht
      have h2 := hlow t ht
      have hd1 : 0 < 1 + 4 * k.abar := by linarith [h.abar_nonneg]
      have hd2 : 0 < 1 - 4 * k.abar := by linarith [h.abar_lt]
      constructor
      · rw [div_le_iff₀ hd1]; linarith
      · rw [le_div_iff₀ hd2]; linarith
    lam_tendsto := lam_tendsto hpos hsmall
    pstar_axis := haxis
    centre_bound := hpbound
    centre_tendsto := hptend
    rate := fun t ht => by
      obtain ⟨a, b, hab, -, hlen, hturn, hloc⟩ := htip t ht
      obtain ⟨hcd, hreg, -⟩ := hslice t ht
      have hL : 0 < k.ℓ * lam t := mul_pos h.ℓ_pos (hpos t ht)
      obtain ⟨θ, hθ, hκ⟩ := exists_abs_curv_ge_of_turning hcd hreg hab hL hlen hturn
      refine ⟨θ, hloc θ hθ, ?_⟩
      have hs : 0 < T - t := by linarith [ht.2]
      have hA : 0 < (1 + 4 * k.abar) ^ (1 / 4 : ℝ) :=
        Real.rpow_pos_of_pos (by linarith [h.abar_nonneg]) _
      have hle := le_mul_rpow_quarter (hpos t ht).le (by linarith [h.abar_nonneg]) hs.le (hup t ht)
      exact (rate_of_le h.Θ_pos.le h.ℓ_pos (hpos t ht) hA hs hle).trans hκ
    tip_energy := fun t ht => by
      obtain ⟨a, b, hab, hba, hlen, hturn, hloc⟩ := htip t ht
      obtain ⟨hcd, hreg, hcp⟩ := hslice t ht
      have hL : 0 < k.ℓ * lam t := mul_pos h.ℓ_pos (hpos t ht)
      have harc := integral_curv_sq_ge_of_turning hcd hreg hab hL h.Θ_pos.le hlen hturn
      exact ⟨a, b, hab, hba, hloc, harc, harc.trans (integral_le_bendingEnergy hcd hreg hcp hab hba)⟩
    energy_tendsto := fun K => by
      have hΘ2 : 0 < k.Θ ^ 2 := pow_pos h.Θ_pos 2
      have hε : 0 < k.Θ ^ 2 / (k.ℓ * (|K| + 1)) := div_pos hΘ2 (mul_pos h.ℓ_pos (by positivity))
      obtain ⟨t₀, ht₀, hsm⟩ := hsmall _ hε
      refine ⟨t₀, ht₀, fun t ht => ?_⟩
      have ht' : t ∈ Ico t₁ T := ⟨ht₀.1.trans ht.1, ht.2⟩
      obtain ⟨a, b, hab, hba, hlen, hturn, -⟩ := htip t ht'
      obtain ⟨hcd, hreg, hcp⟩ := hslice t ht'
      have hL : 0 < k.ℓ * lam t := mul_pos h.ℓ_pos (hpos t ht')
      have hEn := (integral_curv_sq_ge_of_turning hcd hreg hab hL h.Θ_pos.le hlen hturn).trans
        (integral_le_bendingEnergy hcd hreg hcp hab hba)
      have hl2 := hsm t ht
      have hK1 : |K| + 1 ≤ k.Θ ^ 2 / (k.ℓ * lam t) := by
        rw [le_div_iff₀ hL]
        rw [le_div_iff₀ (mul_pos h.ℓ_pos (by positivity))] at hl2
        nlinarith
      linarith [le_abs_self K]
    bdd_off := fun r₀ hr₀ => by
      set M := max k.Cp 0 + max k.R 0 + 1 with hM
      have hM0 : 0 < M := by
        have := le_max_right k.Cp 0; have := le_max_right k.R 0; linarith
      set ε := r₀ / (2 * M) with hε_def
      have hε : 0 < ε := by rw [hε_def]; exact div_pos hr₀ (by linarith)
      have hMε : M * ε = r₀ / 2 := by
        rw [hε_def]
        field_simp [hM0.ne']
        try ring
      obtain ⟨t₀, ht₀, hsm⟩ := hsmall ε hε
      obtain ⟨C₁, hC₁⟩ := hearly ((t₀ + T) / 2) (by linarith [ht₀.1, ht₀.2]) (by linarith [ht₀.2])
      refine ⟨max C₁ (2 * max k.Cfar 0 / r₀ + k.Kfar), fun t ht θ hθ => ?_⟩
      by_cases htt : t < (t₀ + T) / 2
      · exact (hC₁ t ⟨ht.1, htt⟩ θ).trans (le_max_left _ _)
      rw [not_lt] at htt
      have ht' : t ∈ Ico t₀ T := ⟨by linarith [ht₀.2], ht.2⟩
      have hl := hsm t ht'
      have hlp := hpos t ht
      have hpc : ‖p t - pstar‖ ≤ r₀ / 2 := by
        calc ‖p t - pstar‖ ≤ k.Cp * lam t := hpbound t ht
          _ ≤ max k.Cp 0 * lam t := mul_le_mul_of_nonneg_right (le_max_left _ _) hlp.le
          _ ≤ max k.Cp 0 * ε := mul_le_mul_of_nonneg_left hl (le_max_right _ _)
          _ ≤ M * ε := mul_le_mul_of_nonneg_right (by linarith [le_max_right k.R 0]) hε.le
          _ = r₀ / 2 := hMε
      have hd : r₀ / 2 ≤ ‖γ (t, θ) - p t‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (γ (t, θ)) (p t) pstar
        linarith
      have hR : k.R * lam t ≤ ‖γ (t, θ) - p t‖ := by
        calc k.R * lam t ≤ max k.R 0 * lam t := mul_le_mul_of_nonneg_right (le_max_left _ _) hlp.le
          _ ≤ max k.R 0 * ε := mul_le_mul_of_nonneg_left hl (le_max_right _ _)
          _ ≤ M * ε := mul_le_mul_of_nonneg_right (by linarith [le_max_right k.Cp 0]) hε.le
          _ = r₀ / 2 := hMε
          _ ≤ _ := hd
      have hfar := h.far t (hmem ht) θ hR
      have hdpos : 0 < ‖γ (t, θ) - p t‖ := by linarith
      have h1 : k.Cfar / ‖γ (t, θ) - p t‖ ≤ 2 * max k.Cfar 0 / r₀ := by
        calc k.Cfar / ‖γ (t, θ) - p t‖ ≤ max k.Cfar 0 / ‖γ (t, θ) - p t‖ :=
              div_le_div_of_nonneg_right (le_max_left _ _) hdpos.le
          _ ≤ max k.Cfar 0 / (r₀ / 2) :=
              div_le_div_of_nonneg_left (le_max_right _ _) (by linarith) hd
          _ = 2 * max k.Cfar 0 / r₀ := by rw [div_div_eq_mul_div]; ring
      have h2 : k.Cfar / ‖γ (t, θ) - p t‖ + k.Kfar ≤ 2 * max k.Cfar 0 / r₀ + k.Kfar := by linarith
      exact hfar.trans (h2.trans (le_max_right _ _))
    unbdd_near := fun r₀ hr₀ K => by
      set N := |k.ρtip| + |k.Cp| + 1 with hN
      have hN0 : 0 < N := by rw [hN]; positivity
      have hΘℓ : 0 < k.Θ / (k.ℓ * (|K| + 1)) := div_pos h.Θ_pos (mul_pos h.ℓ_pos (by positivity))
      set ε := min (r₀ / (2 * N)) (k.Θ / (k.ℓ * (|K| + 1))) with hε_def
      have hε : 0 < ε := lt_min (div_pos hr₀ (by linarith)) hΘℓ
      obtain ⟨t₀, ht₀, hsm⟩ := hsmall ε hε
      refine ⟨t₀, ht₀, fun t ht => ?_⟩
      have ht' : t ∈ Ico t₁ T := ⟨ht₀.1.trans ht.1, ht.2⟩
      obtain ⟨a, b, hab, -, hlen, hturn, hloc⟩ := htip t ht'
      obtain ⟨hcd, hreg, -⟩ := hslice t ht'
      have hlp := hpos t ht'
      have hL : 0 < k.ℓ * lam t := mul_pos h.ℓ_pos hlp
      obtain ⟨θ, hθ, hκ⟩ := exists_abs_curv_ge_of_turning hcd hreg hab hL hlen hturn
      have hl := hsm t ht
      refine ⟨θ, ?_, ?_⟩
      · have hNl : (k.ρtip + k.Cp) * lam t ≤ N * lam t :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self k.ρtip, le_abs_self k.Cp]) hlp.le
        calc ‖γ (t, θ) - pstar‖ ≤ (k.ρtip + k.Cp) * lam t := hloc θ hθ
          _ ≤ N * lam t := hNl
          _ ≤ N * (r₀ / (2 * N)) := mul_le_mul_of_nonneg_left (hl.trans (min_le_left _ _)) hN0.le
          _ = r₀ / 2 := by
            field_simp [hN0.ne']
            try ring
          _ < r₀ := by linarith
      · have hl2 : lam t ≤ k.Θ / (k.ℓ * (|K| + 1)) := hl.trans (min_le_right _ _)
        have hK1 : |K| + 1 ≤ k.Θ / (k.ℓ * lam t) := by
          rw [le_div_iff₀ hL]
          rw [le_div_iff₀ (mul_pos h.ℓ_pos (by positivity))] at hl2
          nlinarith
        exact lt_of_lt_of_le (by linarith [le_abs_self K]) (hK1.trans hκ) }

/-! ### Corollaries -/

/-- **The frame law in the paper's (derivative) form** gives `TrappedL`, with `C_p = C_b/(¼ − ā)`. -/
theorem TrappedCoreL.trappedL_of_frameLaw {Tmax Tf : ℝ≥0∞} {γ : ℝ × ℝ → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ}
    {p : ℝ → ℂ} {k : EndgameConstsL} {Cb : ℝ} (hc : TrappedCoreL Tmax Tf γ t₁ lam p k)
    (hF : FrameLaw (frameDom t₁ Tf) lam p k.abar Cb) (hk : k.Cp = Cb / (1 / 4 - k.abar)) :
    TrappedL Tmax Tf γ t₁ lam p k where
  toTrappedCoreL := hc
  lam_pos := hF.pos
  scale := hF.scale (frameDom_ordConnected t₁ Tf)
  centre := by rw [hk]; exact hF.centre (frameDom_ordConnected t₁ Tf) hc.abar_lt

/-- `endgame_core` with the frame law in derivative form. -/
theorem endgame_core_of_frameLaw {Tmax Tf : ℝ≥0∞} {γ : ℝ × ℝ → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConstsL} {Cb : ℝ} (hγ : MaxCDF Tmax γ) (hc : TrappedCoreL Tmax Tf γ t₁ lam p k)
    (hF : FrameLaw (frameDom t₁ Tf) lam p k.abar Cb) (hk : k.Cp = Cb / (1 / 4 - k.abar)) :
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusionL Tmax Tf γ t₁ lam p k T pstar :=
  endgame_core hγ (hc.trappedL_of_frameLaw hF hk)

/-- **The paper's numbers** (light form of `CWFlow.Curve.endgame_hairclip`). With `Θ = 6.782`, `ℓ = 20.53`,
`ρtip = 13.2`, `ā ≤ 10⁻⁶` and `λ₁ ≤ 6.75·10⁻⁵`: `T − t₁ ≤ 2.1·10⁻¹⁷`, `|κ| ≥ 0.33 (T − t)^{−1/4}` at a point
within `(13.2 + C_p) λ` of `p⋆`, and `∫ κ² ds ≥ 2.24/λ` on an arc there, hence on the whole curve. Conditional on
`TrappedL`. -/
theorem endgame_core_hairclip {Tmax Tf : ℝ≥0∞} {γ : ℝ × ℝ → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConstsL} (hγ : MaxCDF Tmax γ) (h : TrappedL Tmax Tf γ t₁ lam p k)
    (hΘ : k.Θ = 6.782) (hℓ : k.ℓ = 20.53) (hρ : k.ρtip = 13.2) (ha : k.abar ≤ 1e-6)
    (hl : lam t₁ ≤ 6.75e-5) :
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusionL Tmax Tf γ t₁ lam p k T pstar ∧ T - t₁ ≤ 2.1e-17 ∧
      (∀ t ∈ Ico t₁ T, ∃ θ : ℝ, ‖γ (t, θ) - pstar‖ ≤ (13.2 + k.Cp) * lam t ∧
        0.33 * (T - t) ^ (-(1 / 4) : ℝ) ≤ |curv (fun θ' => γ (t, θ')) θ|) ∧
      ∀ t ∈ Ico t₁ T, ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * Real.pi ∧
        (∀ θ ∈ Icc a b, ‖γ (t, θ) - pstar‖ ≤ (13.2 + k.Cp) * lam t) ∧
        2.24 / lam t ≤ ∫ θ in a..b, curv (fun θ' => γ (t, θ')) θ ^ 2 * ‖deriv (fun θ' => γ (t, θ')) θ‖ ∧
        2.24 / lam t ≤ bendingEnergy (fun θ => γ (t, θ)) := by
  obtain ⟨T, pstar, hC⟩ := endgame_core hγ h
  have hl0 : 0 ≤ lam t₁ := (h.lam_pos t₁ ⟨le_rfl, h.t₁_lt⟩).le
  have hmem : ∀ {t : ℝ}, t ∈ Ico t₁ T → t ∈ frameDom t₁ Tf := fun ht =>
    ⟨ht.1, by rw [hC.Tf_eq, hC.T_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ht.1, ht.2,
      h.t₁_pos])).2 ht.2⟩
  refine ⟨T, pstar, hC, hC.T_le.trans (hairclip_time_const h.abar_nonneg ha hl0 hl), fun t ht => ?_,
    fun t ht => ?_⟩
  · obtain ⟨θ, hloc, hκ⟩ := hC.rate t ht
    rw [hρ] at hloc
    refine ⟨θ, hloc, le_trans ?_ hκ⟩
    have hc := hairclip_rate_const h.abar_nonneg ha
    rw [← hΘ, ← hℓ] at hc
    exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by linarith [ht.2]) _)
  · obtain ⟨a, b, hab, hba, hloc, harc, hEn⟩ := hC.tip_energy t ht
    rw [hρ] at hloc
    have hlp : 0 < lam t := h.lam_pos t (hmem ht)
    have hq : (2.24 : ℝ) / lam t ≤ k.Θ ^ 2 / (k.ℓ * lam t) := by
      rw [hΘ, hℓ, ← div_div]
      exact div_le_div_of_nonneg_right hairclip_energy_const hlp.le
    exact ⟨a, b, hab, hba, hloc, hq.trans harc, hq.trans hEn⟩

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.endgame_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_core
/-- info: 'CWFlow.Hairclip.TrappedCoreL.trappedL_of_frameLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TrappedCoreL.trappedL_of_frameLaw
/-- info: 'CWFlow.Hairclip.endgame_core_of_frameLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_core_of_frameLaw
/-- info: 'CWFlow.Hairclip.endgame_core_hairclip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_core_hairclip

end CWFlow.Hairclip
