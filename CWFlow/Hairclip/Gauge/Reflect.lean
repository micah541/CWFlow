import CWFlow.Hairclip.Gauge.Gauge

/-!
# Reflected frames (WP-6)

Def. `arc` allows any Euclidean frame. `Cyl` is oriented (`η`-axis `= i e`); a reflected frame with the same
origin and `ξ`-axis has `η' = −η`, the same `ξ` (hence the same graph arcs) and graph function `−graphFn`.
The graph equation is odd in `h` (`a` even, `b` odd), so Lemma O1 holds in reflected frames too
(`graphGauge_refl`).
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.Gauge

/-- `GraphCDF` is invariant under `h ↦ −h`. -/
theorem graphCDF_neg {X t₁ : ℝ} {h : ℝ × ℝ → ℝ} (hh : LemmaO.GraphCDF X t₁ h) :
    LemmaO.GraphCDF X t₁ (fun q => -h q) := by
  refine ⟨hh.smooth.neg, fun t ht x hx => ?_⟩
  have hdx : ∀ k t y, LemmaO.dx X (fun q => -h q) k t y = -LemmaO.dx X h k t y := fun k t y => by
    unfold LemmaO.dx
    exact iteratedDerivWithin_fun_neg _
  have hG : (fun y => LemmaO.Gop X (fun q => -h q) t y) = -(fun y => LemmaO.Gop X h t y) := by
    funext y
    simp only [LemmaO.Gop, hdx, Pi.neg_apply, LemmaO.coefA, LemmaO.coefB]
    ring
  have e1 : derivWithin (fun s => -h (s, x)) (Icc 0 t₁) t = -derivWithin (fun s => h (s, x)) (Icc 0 t₁) t :=
    derivWithin.neg
  have := hh.eqn t ht x hx
  unfold LemmaO.dt at this ⊢
  rw [hG, derivWithin.neg, e1, this]

/-- **Lemma O1 in a reflected frame** (`η' = −η`): the graph function is `−graphFn`. -/
theorem graphGauge_refl {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {C : Cyl} {ta tb : ℝ} {um up : ℝ → ℝ}
    (hγ : CWFlow.Curve.IsCDF I γ) (hsub : Icc ta tb ⊆ I) (hab : ta < tb) (hJ : GraphArc γ C ta tb um up) :
    LemmaO.GraphCDF C.X ((tb - ta) / C.L ^ 4) (fun q => -graphFn γ C ta um up q) :=
  graphCDF_neg (graphGauge I γ C ta tb um up hγ hsub hab hJ)

end CWFlow.Hairclip.Gauge
