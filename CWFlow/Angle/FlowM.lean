import CWFlow.Angle.Flow
import CWFlow.Flow.GraphUnique

/-!
# Tier 4(b), part (b2) on a manifold: `∂ₜ θ = −Δ²_{g_t} θ` for a solution `IsFlow`

Transfer of `angle_evolution` (chart statement) to a solution `Φ` of the flow on a manifold `M`
modelled on `ℝⁿ`, mapping to `ℂⁿ`. `θ : ℝ → M → ℝ` is a function on `(0,T) × U` which is jointly smooth and
which, in every chart `z` of `M`, is an angle of the Lagrangian immersion `Φ t` on `U`
(`det_ℂ(∂Φ_t) = e^{iθ} √det g_t` in the chart). Then `∂ₜ θ = −Δ_{g_t} Δ_{g_t} θ` where
`lapX (chartRep E (Φ t) z)` is the Laplace–Beltrami operator of `g_t` in the chart `z`
(`lapX_eq` in `Angle/Lap.lean`). A local angle exists near every point (`exists_local_angle`).
-/

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace Manifold

open CWFlow CWFlow.Extension

namespace CWFlow.Angle

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

/-- Chart pre-composition `(t, y) ↦ (t, φ_z⁻¹ y)` is smooth from `Ioo 0 T × target` into `ℝ × M`. -/
theorem contMDiffOn_chartPreIoo (z : M) (T : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        ((p.1, (chart (EuclideanSpace ℝ (Fin n)) z).symm p.2) : ℝ × M))
      (Ioo 0 T ×ˢ (chart (EuclideanSpace ℝ (Fin n)) z).target) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × _ => p.1)
      (Ioo 0 T ×ˢ (chart (EuclideanSpace ℝ (Fin n)) z).target) :=
    contDiff_fst.contMDiff.contMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => (chart (EuclideanSpace ℝ (Fin n)) z).symm p.2)
      (Ioo 0 T ×ˢ (chart (EuclideanSpace ℝ (Fin n)) z).target) :=
    ContMDiffOn.comp (g := (chart (EuclideanSpace ℝ (Fin n)) z).symm) (f := fun p : ℝ × _ => p.2)
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) z)
      contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  exact h1.prodMk h2

/-- **(b2) on a manifold.** Let `Φ` solve the flow `∂ₜΦ = J∇div(JH)` on `[0,T]` (`IsFlow`), `U ⊆ M` open and
`θ` jointly smooth on `(0,T) × U` with `θ t` an angle of `Φ t` on `U` in every chart. Then
`∂ₜ θ = −Δ_{g_t} Δ_{g_t} θ` at every `(t, x)`, `t ∈ (0,T)`, `x ∈ U`, computed in any chart around `x`. -/
theorem angle_evolution_flow {T : ℝ} {Φ : ℝ → M → Vn n}
    (hΦ : IsFlow (EuclideanSpace ℝ (Fin n)) (Jn n) T Φ) {U : Set M} (hU : IsOpen U)
    {θ : ℝ → M → ℝ}
    (hθs : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => θ q.1 q.2) (Ioo 0 T ×ˢ U))
    (hθ : ∀ t ∈ Ioo 0 T, ∀ z : M,
      IsAngle (chartRep (EuclideanSpace ℝ (Fin n)) (Φ t) z)
        (fun y => θ t ((chart (EuclideanSpace ℝ (Fin n)) z).symm y))
        ((chart (EuclideanSpace ℝ (Fin n)) z).target ∩
          (chart (EuclideanSpace ℝ (Fin n)) z).symm ⁻¹' U))
    {t : ℝ} (ht : t ∈ Ioo 0 T) {x : M} (hx : x ∈ U) {z : M}
    (hxz : x ∈ (chart (EuclideanSpace ℝ (Fin n)) z).source) :
    HasDerivAt (fun s => θ s x)
      (-lapX (chartRep (EuclideanSpace ℝ (Fin n)) (Φ t) z)
        (lapX (chartRep (EuclideanSpace ℝ (Fin n)) (Φ t) z)
          (fun y => θ t ((chart (EuclideanSpace ℝ (Fin n)) z).symm y)))
        (chart (EuclideanSpace ℝ (Fin n)) z x)) t := by
  set E := EuclideanSpace ℝ (Fin n) with hE
  set W : Set E := (chart E z).target ∩ (chart E z).symm ⁻¹' U with hW
  have hWo : IsOpen W :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) z).isOpen_inter_preimage
      (isOpen_extChartAt_target z) hU
  set O : Set (ℝ × E) := Ioo 0 T ×ˢ W with hO
  have hOo : IsOpen O := isOpen_Ioo.prod hWo
  have hOsub : O ⊆ Icc 0 T ×ˢ (chart E z).target := fun q hq =>
    ⟨Ioo_subset_Icc_self hq.1, hq.2.1⟩
  have hY : ContDiffOn ℝ ∞ (flowRep E Φ z) O := by
    have h3 := ContMDiffOn.comp (g := fun q : ℝ × M => Φ q.1 q.2) hΦ.smooth
      ((contMDiffOn_chartPreIoo z T).mono (fun q hq => ⟨hq.1, hq.2.1⟩) :
        ContMDiffOn _ _ ∞ _ O)
      (fun p hp => ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩)
    exact contMDiffOn_iff_contDiffOn.mp h3
  have hθ' : ContDiffOn ℝ ∞ (fun q : ℝ × E => θ q.1 ((chart E z).symm q.2)) O := by
    have h3 := ContMDiffOn.comp (g := fun q : ℝ × M => θ q.1 q.2) hθs
      ((contMDiffOn_chartPreIoo z T).mono (fun q hq => ⟨hq.1, hq.2.1⟩) :
        ContMDiffOn _ _ ∞ _ O)
      (fun p hp => ⟨hp.1, hp.2.2⟩)
    exact contMDiffOn_iff_contDiffOn.mp h3
  have hmem : ∀ q ∈ O, q.2 ∈ (chart E z).target := fun q hq => hq.2.1
  have hvel : ∀ q ∈ O, deriv (fun s => flowRep E Φ z (s, q.2)) q.1 =
      velX (Jn n) (fun y => flowRep E Φ z (q.1, y)) q.2 := by
    intro q hq
    have hq1 : q.1 ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hq.1
    have hy := hmem q hq
    have hs : (chart E z).symm q.2 ∈ (chart E z).source := (chart E z).map_target hy
    have h1 := hΦ.vel q.1 hq1 ((chart E z).symm q.2) z hs
    have h2 : HasDerivAt (fun s => Φ s ((chart E z).symm q.2))
        (flowVel (Jn n) (chartRep E (Φ q.1) z) (chart E z ((chart E z).symm q.2))) q.1 :=
      h1.hasDerivAt (Icc_mem_nhds hq.1.1 hq.1.2)
    rw [(chart E z).right_inv hy] at h2
    have h3 : deriv (fun s => flowRep E Φ z (s, q.2)) q.1 = _ := h2.deriv
    rw [h3]
    have hI := hΦ.imm q.1 hq1
    exact flowVel_eq_velX (fun u v => Jn_isom u v) (fun v => Jn_JJ v) (isOpen_extChartAt_target z)
      (hI.smooth z) (hI.inj z) (hI.lag z) hy
  have key := angle_evolution (Y := flowRep E Φ z) (O := O) hOo hY
    (fun q hq => (hΦ.imm q.1 (Ioo_subset_Icc_self hq.1)).inj z q.2 (hmem q hq))
    (fun q hq => (hΦ.imm q.1 (Ioo_subset_Icc_self hq.1)).lag z q.2 (hmem q hq))
    hvel (θ := fun q : ℝ × E => θ q.1 ((chart E z).symm q.2)) hθ'
    (fun q hq => hθ q.1 hq.1 z q.2 hq.2)
    (t := t) (y := chart E z x) (by
      refine ⟨ht, (chart E z).map_source hxz, ?_⟩
      show (chart E z).symm (chart E z x) ∈ U
      rwa [(chart E z).left_inv hxz])
  have e : (fun s => θ s x) = fun s => θ s ((chart E z).symm (chart E z x)) := by
    funext s
    rw [(chart E z).left_inv hxz]
  rw [e]
  exact key

/-- info: 'CWFlow.Angle.angle_evolution_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms angle_evolution_flow

end CWFlow.Angle
