import CWFlow.Hairclip.Prelude

/-!
# Maximal curve diffusion flow, light form (WP-0)

`writeup/lean_plan/PLAN.md` §1, rule R4. `MaxCDF Tmax γ` is the light (Mathlib + `Curve/Energy`) form of a maximal
curve diffusion flow, for the lifted flow `γ : ℝ × ℝ → ℂ` (`γ (t, θ)`, `2π`-periodic in `θ`):

* `cdf`: `γ` is a curve diffusion flow (`IsCDF`, `Curve/Arclength.lean`) on `(0, T)` for every `T ≤ Tmax`;
* `crit`: the blow-up criterion: if `Tmax < ∞`, `∫ κ² ds` is unbounded on `[t₀, Tmax)` for every `t₀ < Tmax`.

The heavy glue `CWFlow/HairclipGlue/OfFlow.lean` shows `IsMaximalCDF Tmax Φ → MaxCDF Tmax (lift of Φ)`
(`cdf` from `isCDF_of_forall_isFlow` (T4), `crit` from `cdf_maximal_shift` (T1 shifted); `continuation_v44.tex`
§5). `MaxCDF` appears in no final statement.

Also: `curv_bdd` (curvature bounded on compact time intervals of an `IsCDF` flow; joint smoothness, compactness,
periodicity), and the slice facts of a `MaxCDF` flow.
-/

open Set Function Filter
open scoped Topology ContDiff ENNReal NNReal

noncomputable section

namespace CWFlow.Hairclip

open CWFlow.Curve

/-- **Maximal curve diffusion flow (light form).** `γ` solves curve diffusion on `(0, T)` for every `T ≤ Tmax`,
and, if `Tmax < ∞`, `∫ κ² ds` is unbounded on `[t₀, Tmax)` for every `0 ≤ t₀ < Tmax`. -/
structure MaxCDF (Tmax : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) : Prop where
  cdf  : ∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ Tmax → IsCDF (Ioo 0 T) γ
  crit : ∀ t₀ : ℝ, 0 ≤ t₀ → ENNReal.ofReal t₀ < Tmax → Tmax ≠ ⊤ →
           ∀ K : ℝ, ∃ t ∈ Ico t₀ Tmax.toReal, K < bendingEnergy fun θ => γ (t, θ)

/-- A real time strictly between `t` and `Tmax`. -/
theorem exists_real_btwn_ofReal {t : ℝ} {Tmax : ℝ≥0∞} (h : ENNReal.ofReal t < Tmax) :
    ∃ r : ℝ, t < r ∧ ENNReal.ofReal r < Tmax := by
  obtain ⟨r, -, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  exact ⟨r, (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1, h2⟩

/-- **Curvature is bounded on compact time intervals** of a curve diffusion flow: if `[t₁, T] ⊆ I`, then `κ` is
bounded on `[t₁, T] × ℝ` (joint smoothness of `cKap` on `I × ℝ`, compactness of `[t₁, T] × [0, 2π]`,
`2π`-periodicity). -/
theorem curv_bdd {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hcdf : IsCDF I γ) {t₁ T : ℝ} (hsub : Icc t₁ T ⊆ I) :
    ∃ C : ℝ, ∀ t ∈ Icc t₁ T, ∀ θ : ℝ, |curv (fun θ' => γ (t, θ')) θ| ≤ C := by
  have hk := contDiffOn_cKap hcdf.isOpen hcdf.smooth hcdf.reg'
  have hK : IsCompact (Icc t₁ T ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc.prod isCompact_Icc
  have hsub' : Icc t₁ T ×ˢ Icc (0 : ℝ) (2 * Real.pi) ⊆ I ×ˢ (univ : Set ℝ) := fun q hq =>
    ⟨hsub hq.1, mem_univ _⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hk.continuousOn.mono hsub')
  refine ⟨C, fun t ht θ => ?_⟩
  have htI : t ∈ I := hsub ht
  have hper : Periodic (curv (fun θ' => γ (t, θ'))) (2 * Real.pi) :=
    periodic_curv (hcdf.slice_contDiff htI) (hcdf.reg t htI) (hcdf.slice_periodic t)
  obtain ⟨y, hy, hey⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  rw [hey]
  have h := hC (t, y) ⟨ht, Ico_subset_Icc_self hy⟩
  rw [Real.norm_eq_abs] at h
  exact h

namespace MaxCDF

variable {Tmax : ℝ≥0∞} {γ : ℝ × ℝ → ℂ}

/-- A `MaxCDF` flow solves curve diffusion on `(0, T)` for every `T < Tmax`. -/
theorem isCDF_of_lt (h : MaxCDF Tmax γ) {T : ℝ} (hT : 0 < T) (hlt : ENNReal.ofReal T < Tmax) :
    IsCDF (Ioo 0 T) γ :=
  h.cdf T hT hlt.le

/-- Each time slice `0 < t < Tmax` is a smooth, regular, `2π`-periodic curve. -/
theorem slice (h : MaxCDF Tmax γ) {t : ℝ} (ht : 0 < t) (hlt : ENNReal.ofReal t < Tmax) :
    ContDiff ℝ ∞ (fun θ => γ (t, θ)) ∧ (∀ θ, deriv (fun θ' => γ (t, θ')) θ ≠ 0) ∧
      Periodic (fun θ => γ (t, θ)) (2 * Real.pi) := by
  obtain ⟨r, htr, hr⟩ := exists_real_btwn_ofReal hlt
  have hcdf := h.isCDF_of_lt (ht.trans htr) hr
  have htI : t ∈ Ioo (0 : ℝ) r := ⟨ht, htr⟩
  exact ⟨hcdf.slice_contDiff htI, hcdf.reg t htI, hcdf.slice_periodic t⟩

/-- The curvature of a `MaxCDF` flow is bounded on `[t₁, T] × ℝ` for `0 < t₁` and `T < Tmax`. -/
theorem curv_bdd (h : MaxCDF Tmax γ) {t₁ T : ℝ} (ht₁ : 0 < t₁) (hT : ENNReal.ofReal T < Tmax) :
    ∃ C : ℝ, ∀ t ∈ Icc t₁ T, ∀ θ : ℝ, |curv (fun θ' => γ (t, θ')) θ| ≤ C := by
  obtain ⟨r, hTr, hr⟩ := exists_real_btwn_ofReal hT
  by_cases hle : t₁ ≤ T
  · exact Hairclip.curv_bdd (h.isCDF_of_lt (ht₁.trans_le (hle.trans hTr.le)) hr)
      fun t ht => ⟨ht₁.trans_le ht.1, ht.2.trans_lt hTr⟩
  · refine ⟨0, fun t ht => absurd (ht.1.trans ht.2) hle⟩

end MaxCDF

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.curv_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms curv_bdd
/-- info: 'CWFlow.Hairclip.MaxCDF.slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MaxCDF.slice
/-- info: 'CWFlow.Hairclip.MaxCDF.curv_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MaxCDF.curv_bdd

end CWFlow.Hairclip
