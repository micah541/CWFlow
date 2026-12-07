import CWFlow.Tier3.ChartGraphEvolAK
import CWFlow.Tier3.LocalEvolutionH
import CWFlow.Extension.ChartDeriv

/-!
# Auxiliary lemmas for the derivative of a cut-off chart energy in a net chart (tier 3, P14j second half)

Variable-metric versions of the pieces of `Extension/ChartDeriv.lean` that are specific to the flat structure:

* `cdA_dtxi`: the time derivative of the reparametrization `ξ` at `t₀` is `−horCL U0 (V x)` for a family moving with
  velocity `V` (`V = κ • velH d Y_{t₀}`);
* `cdA_pointwise`: the density `eDensH d Y k y` of `Y = y₀ + graphH Ψ' ∘ χ` is `eSymH` of the jets of the shifted
  function `Ψ'(· − h)` at `χ y + h` times `|det Dχ|` (`h = hpartS y₀`);
* `velH_shift_graphH`: `velH d (y₀ + graphH ψ) z = velH d (graphH ψ(· − h)) (z + h)`;
* cut-off and integral bookkeeping for the shift `x ↦ x + h` (`isCutoff_shift`, ...).
-/

open Set Function Metric MeasureTheory
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-! ### The time derivative of the reparametrization -/

theorem cdA_dtxi {y₀ : 𝕎} {T : Set ℝ} (hT : IsOpen T) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    {Y : ℝ × 𝔼 → 𝕎} (hY : ContDiffOn ℝ ∞ Y (T ×ˢ ball (0 : 𝔼) (23 / 4)))
    {ξ : ℝ × 𝔼 → 𝔼} (hξ : ContDiffOn ℝ ∞ ξ (T ×ˢ ball (0 : 𝔼) 5))
    (hξ0 : ∀ x ∈ ball (0 : 𝔼) 5, ξ (t₀, x) = x)
    (hpos : ∀ t ∈ T, ∀ x ∈ ball (0 : 𝔼) 5,
      ξ (t, x) ∈ ball (0 : 𝔼) (11 / 2) ∧ horC U0 y₀ (Y (t, ξ (t, x))) = x)
    {V : 𝔼 → 𝕎} (hvel : ∀ y ∈ ball (0 : 𝔼) (23 / 4), HasDerivAt (fun s => Y (s, y)) (V y) t₀)
    (hgraph : ∀ y ∈ ball (0 : 𝔼) (23 / 4), horC U0 y₀ (Y (t₀, y)) = y)
    {x : 𝔼} (hx : x ∈ ball (0 : 𝔼) 5) :
    fderiv ℝ ξ (t₀, x) (1, 0) = -horCL U0 (V x) := by
  have hx6 : x ∈ ball (0 : 𝔼) (23 / 4) := ball_subset_ball (by norm_num) hx
  have hOξ : IsOpen (T ×ˢ ball (0 : 𝔼) 5) := hT.prod isOpen_ball
  have hOY : IsOpen (T ×ˢ ball (0 : 𝔼) (23 / 4)) := hT.prod isOpen_ball
  have hm5 : (t₀, x) ∈ T ×ˢ ball (0 : 𝔼) 5 := ⟨ht₀, hx⟩
  have hξc : ContDiffAt ℝ ∞ ξ (t₀, x) := hξ.contDiffAt (hOξ.mem_nhds hm5)
  have hξd : HasFDerivAt ξ (fderiv ℝ ξ (t₀, x)) (t₀, x) :=
    (hξc.differentiableAt (by simp)).hasFDerivAt
  set v : 𝔼 := fderiv ℝ ξ (t₀, x) (1, 0) with hv
  have hm6 : (t₀, x) ∈ T ×ˢ ball (0 : 𝔼) (23 / 4) := ⟨ht₀, hx6⟩
  have hYc : ContDiffAt ℝ ∞ Y (t₀, x) := hY.contDiffAt (hOY.mem_nhds hm6)
  have hYd : HasFDerivAt Y (fderiv ℝ Y (t₀, x)) (t₀, x) :=
    (hYc.differentiableAt (by simp)).hasFDerivAt
  have hc1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : 𝔼)) t₀ :=
    (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x)
  have hξs : HasDerivAt (fun s : ℝ => ξ (s, x)) v t₀ := hξd.comp_hasDerivAt t₀ hc1
  have hc2 : HasDerivAt (fun s : ℝ => (s, ξ (s, x))) ((1 : ℝ), v) t₀ :=
    (hasDerivAt_id t₀).prodMk hξs
  have hYd' : HasFDerivAt Y (fderiv ℝ Y (t₀, x)) (t₀, ξ (t₀, x)) := by
    rw [hξ0 x hx]; exact hYd
  have hγ : HasDerivAt (fun s : ℝ => Y (s, ξ (s, x))) (fderiv ℝ Y (t₀, x) (1, v)) t₀ :=
    hYd'.comp_hasDerivAt t₀ hc2
  have hhor : HasDerivAt (fun s : ℝ => horC U0 y₀ (Y (s, ξ (s, x))))
      (horCL U0 (fderiv ℝ Y (t₀, x) (1, v))) t₀ :=
    (hasFDerivAt_horC (U := U0) (y₀ := y₀) _).comp_hasDerivAt t₀ hγ
  have hconst : HasDerivAt (fun s : ℝ => horC U0 y₀ (Y (s, ξ (s, x)))) 0 t₀ := by
    refine (hasDerivAt_const t₀ x).congr_of_eventuallyEq ?_
    filter_upwards [hT.mem_nhds ht₀] with s hs using (hpos s hs x hx).2
  have h0 : horCL U0 (fderiv ℝ Y (t₀, x) (1, v)) = 0 := hhor.unique hconst
  have hpt : fderiv ℝ Y (t₀, x) (1, 0) = V x := by
    have h1 : HasDerivAt (fun s : ℝ => Y (s, x)) (fderiv ℝ Y (t₀, x) (1, 0)) t₀ :=
      hYd.comp_hasDerivAt t₀ hc1
    exact h1.unique (hvel x hx6)
  have hspace : HasFDerivAt (fun y : 𝔼 => Y (t₀, y))
      ((fderiv ℝ Y (t₀, x)).comp (ContinuousLinearMap.inr ℝ ℝ 𝔼)) x :=
    hYd.comp x (hasFDerivAt_prodMk_right t₀ x)
  have hsid : HasFDerivAt (fun y : 𝔼 => horC U0 y₀ (Y (t₀, y)))
      ((horCL U0).comp ((fderiv ℝ Y (t₀, x)).comp (ContinuousLinearMap.inr ℝ ℝ 𝔼))) x :=
    (hasFDerivAt_horC (U := U0) (y₀ := y₀) _).comp x hspace
  have hid : HasFDerivAt (fun y : 𝔼 => horC U0 y₀ (Y (t₀, y))) (ContinuousLinearMap.id ℝ 𝔼) x := by
    refine (hasFDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hx6] with y hy using hgraph y hy
  have hlin := hsid.unique hid
  have hvv : horCL U0 (fderiv ℝ Y (t₀, x) (0, v)) = v := by
    have := congrArg (fun L : 𝔼 →L[ℝ] 𝔼 => L v) hlin
    simpa using this
  have hsplit : fderiv ℝ Y (t₀, x) (1, v) =
      fderiv ℝ Y (t₀, x) (1, 0) + fderiv ℝ Y (t₀, x) (0, v) := by
    rw [← map_add]; simp
  rw [hsplit, map_add, hpt, hvv] at h0
  exact eq_neg_of_add_eq_zero_right h0

/-! ### The density of a reparametrized graph -/

theorem cdA_pointwise {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {y₀ : 𝕎}
    (hy₀ : ∀ a, y₀ (Sum.inr a) = 0) {Ψ' : 𝔼 → ℝ} (hΨ : ContDiff ℝ ∞ Ψ') {Y : 𝔼 → 𝕎}
    {ξ' : 𝔼 → 𝔼} (hY : ContDiffOn ℝ ∞ Y (ball (0 : 𝔼) (11 / 2)))
    (hYO : ∀ y ∈ ball (0 : 𝔼) (11 / 2), Y y ∈ O)
    (hder : ∀ y ∈ ball (0 : 𝔼) (11 / 2),
      Function.Injective (fderiv ℝ (fun y' => horC U0 y₀ (Y y')) y))
    (hgr : ∀ x ∈ ball (0 : 𝔼) 4, Y (ξ' x) = y₀ + graphH Ψ' x)
    (hleft : ∀ y ∈ ball (0 : 𝔼) (11 / 2), horC U0 y₀ (Y y) ∈ ball (0 : 𝔼) 5 →
      ξ' (horC U0 y₀ (Y y)) = y)
    (hmap : ∀ y ∈ ball (0 : 𝔼) 2, horC U0 y₀ (Y y) ∈ ball (0 : 𝔼) 4)
    (k : ℕ) (hN : k + 3 ≤ N) {y : 𝔼} (hy : y ∈ ball (0 : 𝔼) 2) :
    eDensH d Y k y = eSymH d k (jp N (fun w => Ψ' (w - hpartS y₀)) (horC U0 y₀ (Y y) + hpartS y₀)) *
      |(fderiv ℝ (fun y' => horC U0 y₀ (Y y')) y).det| := by
  set h := hpartS y₀ with hh
  set Ψh : 𝔼 → ℝ := fun w => Ψ' (w - h) with hΨh
  have hΨhc : ContDiff ℝ ∞ Ψh := hΨ.comp (contDiff_id.sub contDiff_const)
  set χ : 𝔼 → 𝔼 := fun y' => horC U0 y₀ (Y y') with hχ
  set τ : 𝔼 → 𝔼 := fun y' => χ y' + h with hτ
  have h211 : ball (0 : 𝔼) 2 ⊆ ball (0 : 𝔼) (11 / 2) := ball_subset_ball (by norm_num)
  have hpt : ∀ y' ∈ ball (0 : 𝔼) 2, Y y' = graphH Ψh (τ y') := by
    intro y' hy'
    have h4 := hmap y' hy'
    have h5 : χ y' ∈ ball (0 : 𝔼) 5 := ball_subset_ball (by norm_num) h4
    have := hgr (χ y') h4
    rw [hleft y' (h211 hy') h5] at this
    rw [this]
    exact graphH_shift hy₀ Ψ' (χ y')
  have hev : Y =ᶠ[𝓝 y] (graphH Ψh) ∘ τ := by
    filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
    exact hpt y' hy'
  have hχs : ContDiffOn ℝ ∞ χ (ball (0 : 𝔼) 2) :=
    (cd_contDiff_horC U0 y₀).comp_contDiffOn (hY.mono h211)
  have hτs : ContDiffOn ℝ ∞ τ (ball (0 : 𝔼) 2) := hχs.add contDiffOn_const
  have hfτ : ∀ z, fderiv ℝ τ z = fderiv ℝ χ z := fun z => fderiv_add_const _
  have hdet : ∀ z ∈ ball (0 : 𝔼) 2, (jacW τ z).det ≠ 0 := fun z hz => by
    rw [iv_det_jac, hfτ]
    exact cd_det_ne _ (hder z (h211 hz))
  have hV := isOpen_graphH_preimage hd.isOpen hΨhc
  have hL : IsLagH d (graphH Ψh) {u | graphH Ψh u ∈ O} :=
    isLagH_graphH hd hV hΨhc.contDiffOn (fun u hu => hu)
  have hmaps : ∀ z ∈ ball (0 : 𝔼) 2, τ z ∈ {u | graphH Ψh u ∈ O} := fun z hz => by
    show graphH Ψh (τ z) ∈ O
    rw [← hpt z hz]
    exact hYO z (h211 hz)
  rw [eDensH_congr hev k,
    eDensH_comp hd.toIsAK hL (fun u hu => hu) isOpen_ball hτs hmaps hdet k hy]
  have hmem : graphH Ψh (τ y) ∈ O := hmaps y hy
  rw [eDensH_graphH hd.toIsAK hΨhc k hN hmem, iv_det_jac, hfτ]

/-! ### The velocity of a shifted graph -/

theorem velH_shift_graphH {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {ψ : 𝔼 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {y₀ : 𝕎} (hy₀ : ∀ a, y₀ (Sum.inr a) = 0) {z : 𝔼}
    (hz : y₀ + graphH ψ z ∈ O) :
    velH d (fun u => y₀ + graphH ψ u) z =
      velH d (graphH (fun w => ψ (w - hpartS y₀))) (z + hpartS y₀) := by
  set h := hpartS y₀ with hh
  set ψ' : 𝔼 → ℝ := fun w => ψ (w - h) with hψ'
  have hψ'c : ContDiff ℝ ∞ ψ' := hψ.comp (contDiff_id.sub contDiff_const)
  have hfun : (fun u => y₀ + graphH ψ u) = (graphH ψ') ∘ (fun u => u + h) := by
    funext u; exact graphH_shift hy₀ ψ u
  have hmem : graphH ψ' (z + h) ∈ O := by rw [← graphH_shift hy₀ ψ z]; exact hz
  have hV := isOpen_graphH_preimage hd.isOpen hψ'c
  have hL : IsLagH d (graphH ψ') {y | graphH ψ' y ∈ O} :=
    isLagH_graphH hd hV hψ'c.contDiffOn (fun y hy => hy)
  have hτ : ContDiffOn ℝ ∞ (fun u : 𝔼 => u + h) {u | graphH ψ' (u + h) ∈ O} :=
    (contDiff_id.add contDiff_const).contDiffOn
  have hNo : IsOpen {u : 𝔼 | graphH ψ' (u + h) ∈ O} :=
    hV.preimage (continuous_id.add continuous_const)
  have hdet : ∀ u ∈ {u : 𝔼 | graphH ψ' (u + h) ∈ O}, (fderiv ℝ (fun u : 𝔼 => u + h) u).det ≠ 0 := by
    intro u _
    rw [fderiv_add_const, fderiv_id']
    simp [ContinuousLinearMap.det]
  rw [hfun]
  exact velH_comp hd.toIsAK hL (fun y hy => hy) hNo hτ (fun u hu => hu) hdet hmem

/-! ### Cut-offs and integrals under the shift -/

theorem isCutoff_shift {ρ : 𝔼 → ℝ} {Λ : ℝ} (hρ : IsCutoff ρ Λ) (hs : tsupport ρ ⊆ ball (0 : 𝔼) (7 / 4))
    {h : 𝔼} (hh : ‖h‖ ≤ 1 / 8) : IsCutoff (fun w => ρ (w - h)) Λ := by
  have hf1 : ∀ w, fderiv ℝ (fun w => ρ (w - h)) w = fderiv ℝ ρ (w - h) := by
    intro w
    have h2 : (fun w => ρ (w - h)) = fun w => ρ (w + -h) := by funext w; rw [sub_eq_add_neg]
    rw [h2, fderiv_comp_add_right (𝕜 := ℝ) (f := ρ) (-h), sub_eq_add_neg]
  have hf2 : ∀ w, fderiv ℝ (fderiv ℝ (fun w => ρ (w - h))) w = fderiv ℝ (fderiv ℝ ρ) (w - h) := by
    intro w
    have h3 : fderiv ℝ (fun w => ρ (w - h)) = fun w => fderiv ℝ ρ (w - h) := funext hf1
    have h2 : (fun w => fderiv ℝ ρ (w - h)) = fun w => fderiv ℝ ρ (w + -h) := by
      funext w; rw [sub_eq_add_neg]
    rw [h3, h2, fderiv_comp_add_right (𝕜 := ℝ) (f := fderiv ℝ ρ) (-h), sub_eq_add_neg]
  refine ⟨hρ.smooth.comp (contDiff_id.sub contDiff_const), ?_, fun x => hρ.le_one _,
    fun x => by rw [hf1]; exact hρ.d1 _, fun x => by rw [hf2]; exact hρ.d2 _⟩
  have hsup : support (fun w => ρ (w - h)) ⊆ closedBall h (7 / 4) := by
    intro w hw
    have : w - h ∈ tsupport ρ := subset_tsupport ρ (by simpa [support] using hw)
    have h1 := hs this
    rw [mem_ball_zero_iff] at h1
    rw [mem_closedBall, dist_eq_norm]
    exact h1.le
  have : tsupport (fun w => ρ (w - h)) ⊆ closedBall h (7 / 4) :=
    closure_minimal hsup isClosed_closedBall
  intro w hw
  have := this hw
  rw [mem_closedBall, dist_eq_norm] at this
  rw [mem_ball_zero_iff]
  calc ‖w‖ = ‖(w - h) + h‖ := by rw [sub_add_cancel]
    _ ≤ ‖w - h‖ + ‖h‖ := norm_add_le _ _
    _ < 2 := by linarith

theorem fderiv_sq_shift (ρ : 𝔼 → ℝ) (h w : 𝔼) :
    fderiv ℝ (fun y => (fun w => ρ (w - h)) y ^ 2) w = fderiv ℝ (fun y => ρ y ^ 2) (w - h) := by
  have h2 : (fun y => (fun w => ρ (w - h)) y ^ 2) = fun y => (fun u => ρ u ^ 2) (y + -h) := by
    funext y; simp only [sub_eq_add_neg]
  rw [h2, fderiv_comp_add_right (𝕜 := ℝ) (f := fun u => ρ u ^ 2) (-h), sub_eq_add_neg]

theorem integral_shift (f : 𝔼 → ℝ) (h : 𝔼) : (∫ z, f (z + h)) = ∫ w, f w :=
  integral_add_right_eq_self f h

end CWFlow.AK
