import CWFlow.Scalar.Smooth
import CWFlow.Scalar.Graph

/-!
# Locality: the operator depends only on finitely many jets

* `iteratedFDeriv_fderiv_eq_of_jets`: the jets of `Df` at `y` up to order `m` are determined by those of `f` up
  to order `m + 1` (no smoothness needed).
* `iteratedFDeriv_comp_eq_of_jets`: for `Ψ` smooth on an open set, the jets of `Ψ ∘ c` at `y` up to order `m`
  are determined by those of `c` up to order `m`. Proof by induction on `m`, using
  `D(Ψ ∘ c) = Φ ∘ (c, Dc)` with `Φ(β, L) = DΨ(β) ∘ L`; the intermediate spaces are kept abstract, so all
  spaces are taken in one universe.
* `flowPot_eq_of_jets`: `div(JH)[X](y)` depends only on the 3-jet of `X` at `y`.
* `flowPot_graphFu_eq_of_jets`: `div(JH)[F_u](y)` depends only on the 4-jet of `u` at `y`.
-/

open Filter Set

open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff

noncomputable section

namespace CWFlow

universe u

/-- Jets of `Df` from jets of `f`. -/
theorem iteratedFDeriv_fderiv_eq_of_jets {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f₁ f₂ : E → W} {y : E} {m : ℕ}
    (h : ∀ k ≤ m + 1, iteratedFDeriv ℝ k f₁ y = iteratedFDeriv ℝ k f₂ y) :
    ∀ k ≤ m, iteratedFDeriv ℝ k (fderiv ℝ f₁) y = iteratedFDeriv ℝ k (fderiv ℝ f₂) y := by
  intro k hk
  have h1 := h (k + 1) (by omega)
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right] at h1
  exact (continuousMultilinearCurryRightEquiv' ℝ k E W).symm.injective h1

theorem eq_of_iteratedFDeriv_zero_eq {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f₁ f₂ : E → W} {y : E}
    (h : iteratedFDeriv ℝ 0 f₁ y = iteratedFDeriv ℝ 0 f₂ y) : f₁ y = f₂ y := by
  have := congrArg (fun T => T (fun _ => (0 : E))) h
  simpa using this

theorem iteratedFDeriv_zero_eq_of_eq {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f₁ f₂ : E → W} {y : E} (h : f₁ y = f₂ y) :
    iteratedFDeriv ℝ 0 f₁ y = iteratedFDeriv ℝ 0 f₂ y := by
  ext v
  simp [h]

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Locality of jets under composition.** -/
theorem iteratedFDeriv_comp_eq_of_jets (m : ℕ) :
    ∀ {B W : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup W]
      [NormedSpace ℝ W] {Ψ : B → W} {O : Set B}, IsOpen O → ContDiffOn ℝ ∞ Ψ O →
      ∀ {c₁ c₂ : E → B} {U : Set E} {y : E}, IsOpen U → y ∈ U → ContDiffOn ℝ ∞ c₁ U →
        ContDiffOn ℝ ∞ c₂ U → c₁ y ∈ O →
        (∀ k ≤ m, iteratedFDeriv ℝ k c₁ y = iteratedFDeriv ℝ k c₂ y) →
        ∀ k ≤ m, iteratedFDeriv ℝ k (Ψ ∘ c₁) y = iteratedFDeriv ℝ k (Ψ ∘ c₂) y := by
  induction m with
  | zero =>
    intro B W _ _ _ _ Ψ O _ _ c₁ c₂ U y _ _ _ _ _ hj k hk
    obtain rfl : k = 0 := by omega
    have h0 := eq_of_iteratedFDeriv_zero_eq (hj 0 le_rfl)
    exact iteratedFDeriv_zero_eq_of_eq (by simp [Function.comp_apply, h0])
  | succ m ih =>
    intro B W _ _ _ _ Ψ O hO hΨ c₁ c₂ U y hU hy hc₁ hc₂ hyO hj k hk
    rcases k with _ | k
    · have h0 := eq_of_iteratedFDeriv_zero_eq (hj 0 (by omega))
      exact iteratedFDeriv_zero_eq_of_eq (by simp [Function.comp_apply, h0])
    have hy₂ : c₂ y ∈ O := by
      rw [← eq_of_iteratedFDeriv_zero_eq (hj 0 (by omega))]
      exact hyO
    -- `D(Ψ ∘ c) = Φ ∘ (c, Dc)` near `y`
    have hDΨ : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) O := hΨ.fderiv_of_isOpen hO (m := ∞) le_rfl
    let Φ : B × (E →L[ℝ] B) → (E →L[ℝ] W) := fun p => (fderiv ℝ Ψ p.1).comp p.2
    have hO' : IsOpen (O ×ˢ (univ : Set (E →L[ℝ] B))) := hO.prod isOpen_univ
    have hΦ : ContDiffOn ℝ ∞ Φ (O ×ˢ univ) := by
      intro p hp
      have h1 : ContDiffAt ℝ ∞ (fun p : B × (E →L[ℝ] B) => fderiv ℝ Ψ p.1) p :=
        (hDΨ.contDiffAt (hO.mem_nhds hp.1)).comp p contDiffAt_fst
      exact (h1.clm_comp contDiffAt_snd).contDiffWithinAt
    have hDc : ∀ {c : E → B}, ContDiffOn ℝ ∞ c U →
        ContDiffOn ℝ ∞ (fun w => (c w, fderiv ℝ c w)) U := fun hc =>
      hc.prodMk (hc.fderiv_of_isOpen hU (m := ∞) le_rfl)
    have hev : ∀ {c : E → B}, ContDiffOn ℝ ∞ c U → c y ∈ O →
        fderiv ℝ (Ψ ∘ c) =ᶠ[𝓝 y] Φ ∘ fun w => (c w, fderiv ℝ c w) := fun {c} hc hcy => by
      have hpre : ∀ᶠ w in 𝓝 y, c w ∈ O :=
        (hc.contDiffAt (hU.mem_nhds hy)).continuousAt.preimage_mem_nhds (hO.mem_nhds hcy)
      filter_upwards [hU.mem_nhds hy, hpre] with w hw hwO
      exact fderiv_comp w ((hΨ.contDiffAt (hO.mem_nhds hwO)).differentiableAt (by simp))
        ((hc.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp))
    -- jets of `(c, Dc)` agree up to order `m`
    have hj' : ∀ k ≤ m, iteratedFDeriv ℝ k (fun w => (c₁ w, fderiv ℝ c₁ w)) y =
        iteratedFDeriv ℝ k (fun w => (c₂ w, fderiv ℝ c₂ w)) y := by
      intro j hjm
      have hD := iteratedFDeriv_fderiv_eq_of_jets (m := m) (fun k hk => hj k hk) j hjm
      have e₁ := iteratedFDeriv_prodMk (𝕜 := ℝ) (i := j) (hc₁.contDiffAt (hU.mem_nhds hy))
        ((hc₁.fderiv_of_isOpen hU (m := ∞) le_rfl).contDiffAt (hU.mem_nhds hy))
        (by exact_mod_cast le_top)
      have e₂ := iteratedFDeriv_prodMk (𝕜 := ℝ) (i := j) (hc₂.contDiffAt (hU.mem_nhds hy))
        ((hc₂.fderiv_of_isOpen hU (m := ∞) le_rfl).contDiffAt (hU.mem_nhds hy))
        (by exact_mod_cast le_top)
      rw [e₁, e₂, hj j (by omega), hD]
    have hIH := ih hO' hΦ hU hy (hDc hc₁) (hDc hc₂) (by exact ⟨hyO, mem_univ _⟩) hj' k (by omega)
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
    simp only [Function.comp_apply]
    congr 1
    rw [((hev hc₁ hyO).iteratedFDeriv ℝ k).eq_of_nhds, ((hev hc₂ hy₂).iteratedFDeriv ℝ k).eq_of_nhds]
    exact hIH

variable [FiniteDimensional ℝ E] {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **`div(JH)[X](y)` depends only on the 3-jet of `X` at `y`.** -/
theorem flowPot_eq_of_jets (J : V →L[ℝ] V) {X₁ X₂ : E → V} {S : Set E} (hS : IsOpen S)
    (hX₁ : ContDiffOn ℝ ∞ X₁ S) (hX₂ : ContDiffOn ℝ ∞ X₂ S)
    (hinj₁ : ∀ y ∈ S, Function.Injective (fderiv ℝ X₁ y)) {y : E} (hy : y ∈ S)
    (hj : ∀ k ≤ 3, iteratedFDeriv ℝ k X₁ y = iteratedFDeriv ℝ k X₂ y) :
    flowPot J X₁ y = flowPot J X₂ y := by
  have hD := iteratedFDeriv_fderiv_eq_of_jets (m := 2) hj
  have hDD := iteratedFDeriv_fderiv_eq_of_jets (m := 1) hD
  have hL : fderiv ℝ X₁ y = fderiv ℝ X₂ y := eq_of_iteratedFDeriv_zero_eq (hD 0 (by omega))
  have hc : ∀ {X : E → V}, ContDiffOn ℝ ∞ X S →
      ContDiffOn ℝ ∞ (fun w => (fderiv ℝ X w, fderiv ℝ (fderiv ℝ X) w)) S := fun {X} hX =>
    (hX.fderiv_of_isOpen hS (m := ∞) le_rfl).prodMk
      ((hX.fderiv_of_isOpen hS (m := ∞) le_rfl).fderiv_of_isOpen hS (m := ∞) le_rfl)
  have hjc : ∀ k ≤ 1, iteratedFDeriv ℝ k (fun w => (fderiv ℝ X₁ w, fderiv ℝ (fderiv ℝ X₁) w)) y =
      iteratedFDeriv ℝ k (fun w => (fderiv ℝ X₂ w, fderiv ℝ (fderiv ℝ X₂) w)) y := by
    intro k hk
    have e : ∀ {X : E → V}, ContDiffOn ℝ ∞ X S →
        iteratedFDeriv ℝ k (fun w => (fderiv ℝ X w, fderiv ℝ (fderiv ℝ X) w)) y =
          (iteratedFDeriv ℝ k (fderiv ℝ X) y).prod (iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ X)) y) :=
      fun {X} hX => iteratedFDeriv_prodMk
        ((hX.fderiv_of_isOpen hS (m := ∞) le_rfl).contDiffAt (hS.mem_nhds hy))
        (((hX.fderiv_of_isOpen hS (m := ∞) le_rfl).fderiv_of_isOpen hS (m := ∞)
          le_rfl).contDiffAt (hS.mem_nhds hy)) (by exact_mod_cast le_top)
    rw [e hX₁, e hX₂, hD k (by omega), hDD k hk]
  -- the map `p ↦ J (HOf p)` on the open set where `p.1` is injective
  set O : Set ((E →L[ℝ] V) × Hess V E) := {p | Function.Injective p.1}
  have hO : IsOpen O := isOpen_injective.preimage continuous_fst
  have hΨ : ContDiffOn ℝ ∞ (fun p => J (HOfP p)) O := fun p hp =>
    (J.contDiff.contDiffAt.comp p (contDiffAt_HOfP hp)).contDiffWithinAt
  have hloc := iteratedFDeriv_comp_eq_of_jets 1 hO hΨ hS hy (hc hX₁) (hc hX₂) (hinj₁ y hy) hjc
  have hDH : fderiv ℝ (fun w => J (meanCurv X₁ w)) y = fderiv ℝ (fun w => J (meanCurv X₂ w)) y :=
    eq_of_iteratedFDeriv_zero_eq (iteratedFDeriv_fderiv_eq_of_jets (m := 0) hloc 0 le_rfl)
  simp only [flowPot, hL, hDH]

/-- **`div(JH)[F_u](y)` depends only on the 4-jet of `u` at `y`.** -/
theorem flowPot_graphFu_eq_of_jets (J : V →L[ℝ] V) {Ψ : E × (E →L[ℝ] ℝ) → V}
    {O : Set (E × (E →L[ℝ] ℝ))} (hO : IsOpen O) (hΨ : ContDiffOn ℝ ∞ Ψ O)
    (hs : ∀ q ∈ O, ∀ a b, ⟪J (fderiv ℝ Ψ q a), fderiv ℝ Ψ q b⟫ = omegaCanVal a b)
    {u₁ u₂ : E → ℝ} {U : Set E} (hU : IsOpen U) (hu₁ : ContDiffOn ℝ ∞ u₁ U)
    (hu₂ : ContDiffOn ℝ ∞ u₂ U) (hgr₁ : ∀ w ∈ U, graphMap u₁ w ∈ O)
    (hgr₂ : ∀ w ∈ U, graphMap u₂ w ∈ O) {y : E} (hy : y ∈ U)
    (hj : ∀ k ≤ 4, iteratedFDeriv ℝ k u₁ y = iteratedFDeriv ℝ k u₂ y) :
    flowPot J (graphFu Ψ u₁) y = flowPot J (graphFu Ψ u₂) y := by
  have hg : ∀ {v : E → ℝ}, ContDiffOn ℝ ∞ v U → ContDiffOn ℝ ∞ (graphMap v) U := fun {v} hv =>
    contDiffOn_id.prodMk (hv.fderiv_of_isOpen hU (m := ∞) le_rfl)
  have hD := iteratedFDeriv_fderiv_eq_of_jets (m := 3) hj
  have hjg : ∀ k ≤ 3, iteratedFDeriv ℝ k (graphMap u₁) y = iteratedFDeriv ℝ k (graphMap u₂) y := by
    intro k hk
    have e : ∀ {v : E → ℝ}, ContDiffOn ℝ ∞ v U →
        iteratedFDeriv ℝ k (graphMap v) y =
          (iteratedFDeriv ℝ k (fun w : E => w) y).prod (iteratedFDeriv ℝ k (fderiv ℝ v) y) :=
      fun {v} hv => iteratedFDeriv_prodMk contDiffAt_id
        ((hv.fderiv_of_isOpen hU (m := ∞) le_rfl).contDiffAt (hU.mem_nhds hy))
        (by exact_mod_cast le_top)
    rw [e hu₁, e hu₂, hD k hk]
  have hloc := iteratedFDeriv_comp_eq_of_jets 3 hO hΨ hU hy (hg hu₁) (hg hu₂) (hgr₁ y hy) hjg
  have hX : ∀ {v : E → ℝ}, ContDiffOn ℝ ∞ v U → (∀ w ∈ U, graphMap v w ∈ O) →
      ContDiffOn ℝ ∞ (graphFu Ψ v) U := fun {v} hv hgr => hΨ.comp (hg hv) hgr
  have hinj : ∀ w ∈ U, Function.Injective (fderiv ℝ (graphFu Ψ u₁) w) := fun w hw =>
    injective_fderiv_graphFu ((hΨ.contDiffAt (hO.mem_nhds (hgr₁ w hw))).differentiableAt (by simp))
      ((hu₁.contDiffAt (hU.mem_nhds hw)).of_le two_le_infty) (hs _ (hgr₁ w hw))
  exact flowPot_eq_of_jets J hU (hX hu₁ hgr₁) (hX hu₂ hgr₂) hinj hy hloc

end CWFlow
