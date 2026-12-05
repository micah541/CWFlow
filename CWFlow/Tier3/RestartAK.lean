import CWFlow.Tier3.RestartAKFlow
import CWFlow.Tier3.RestartAKScalar
import CWFlow.AK.InducedMetricAK
import CWFlow.AK.WeinsteinAK
import CWFlow.AK.GaugeGraphAK

/-!
# Restarting a flow beyond its time of existence, in an almost Kähler manifold (tier 3, P14m)

`isFlowAK_restart`: a flow `Φ` of Lagrangian immersions of a compact manifold into a compact almost Kähler manifold on
`[0, T]` extends to a flow on `[0, T + ε]` for some `ε > 0`, with the same values on `[0, T]`. The almost Kähler version
of `isFlow_restart` (`Flow/Restart.lean`; Chen-Warren, blueprint step 5, "restart without matching derivatives");
`isFlowAK_restart_of_spray` is the version with a spray on `N` given.

Proof (as in tier 1).
* The reversed path `Γ_s = Φ_{T-s}` is an `IsFlowAKS (-1)` (`rst_reverseAK`), so by the gauge theorem
  (`exists_gauge_graphAKS`) for a short time `Γ_s ∘ ψ_s = graphMapAK D Ψ (w_s)` over `Γ_0 = Φ_T`, with `w` jointly
  smooth, `w_0 = 0`. The family `G'_s = Γ_s ∘ ψ_s` is an `IsNormalFamilyAKS (-1)` (`isNormalFamilyAKS_comp`), and the flow
  `χ'` of `tanFieldAK G'` inverts `ψ` (`psi_comp_chiAKS`; only the normality of the velocity of `Γ` is used), so
  `graphMapAK D Ψ (w_s) ∘ χ'_s = Γ_s`.
* The scalar data `w_s` tend to the datum `0` as `s → 0⁺`; by continuous dependence for the Mantegazza-Martinazzi
  equation (`rsa_scalar`), for small `s` there is a flow `Θ''` from the graph of `w_s` on `[0, T₁]`, `T₁` independent
  of `s`; `Θ_t = Θ''_t ∘ χ'_s` is a flow from `Φ_{T-s}`.
* By uniqueness (`flow_uniqueAK`) `Θ_t = Φ_{T-s+t}` on `[0, s]`, so `Φ` followed by `Θ` is a flow on `[0, T + T₁ - s]`
  (`rst_glueAK`).
-/

open Set Filter Bundle
open DifferentialGeometry ShortTime
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

/-- The chart readings of a smooth function are smooth. -/
theorem rstA_contDiffOn_chartRep [IsManifold 𝓘(ℝ, 𝔼) ∞ M] {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ f) (β : M) :
    ContDiffOn ℝ ∞ (chartRep 𝔼 f β) (chart 𝔼 β).target :=
  contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) β))

section restart

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] [T2Space N]

/-- **Restart** (with a spray on `N` given). -/
theorem isFlowAK_restart_of_spray {A : AKMfd ι N} {S : Spray (EuclideanSpace ℝ ι) N}
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hS : S.IsSpray) {T : ℝ} (hT : 0 < T) {Φ : ℝ → M → N}
    (hΦ : IsFlowAK (n := n) A T Φ) :
    ∃ ε > 0, ∃ Ψ : ℝ → M → N, IsFlowAK (n := n) A (T + ε) Ψ ∧ ∀ t ∈ Icc (0 : ℝ) T, Ψ t = Φ t := by
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : ℝ → M → N, Γ = fun s => Φ (T - s) := ⟨_, rfl⟩
  have hΓ : IsFlowAKS (n := n) A (-1) T Γ := by
    rw [hΓdef]
    exact rst_reverseAK hΦ
  have hΓΦ : ∀ s x, Γ s x = Φ (T - s) x := fun s x => by rw [hΓdef]
  have hF : IsLagImmAK (n := n) A (Γ 0) := hΓ.lag 0 ⟨le_rfl, hT.le⟩
  obtain ⟨D, Ψ, hD, hΨ⟩ := exists_weinstein_AK hdim hA hF hS
  obtain ⟨δ, hδ, hδT, ψ, hψ, hψ0, hpot, -, hcov⟩ :=
    exists_gauge_graphAKS hdim hA hD hΨ (κ := -1) hT hΓ rfl
  obtain ⟨w, hw⟩ : ∃ w : ℝ → M → ℝ, ∀ t x, w t x = -1 * gaugePotAK (n := n) A Γ ψ t x :=
    ⟨fun t x => -1 * gaugePotAK (n := n) A Γ ψ t x, fun _ _ => rfl⟩
  have hwt : ∀ t, w t = fun x => -1 * gaugePotAK (n := n) A Γ ψ t x := fun t => funext (hw t)
  have hwsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => w q.1 q.2)
      (Icc 0 δ ×ˢ univ) := hpot.congr (fun q _ => hw q.1 q.2)
  have hw0 : ∀ x, w 0 x = 0 := fun x => by rw [hw, gaugePotAK_zero, mul_zero]
  have hcov' : ∀ t ∈ Icc (0 : ℝ) δ, ∀ x : M, (∃ α, CoversAK D (w t) α x) ∧
      Γ t (ψ t x) = graphMapAK D Ψ (w t) x := by
    intro t ht x
    rw [hwt t]
    exact hcov t ht x
  have hG'eq : ∀ t ∈ Icc (0 : ℝ) δ, ∀ x : M, Γ t (ψ t x) = graphMapAK D Ψ (w t) x :=
    fun t ht x => (hcov' t ht x).2
  -- the family `Γ_t ∘ ψ_t` consists of Lagrangian immersions
  have hlag : ∀ t ∈ Icc (0 : ℝ) δ, IsLagImmAK (n := n) A (fun x => Γ t (ψ t x)) := by
    intro t ht
    have hsl := Bridge.contMDiff_slice_fn hwsm ht
    have heq : graphMapAK D Ψ (w t) = fun x => Γ t (ψ t x) := funext fun x => (hG'eq t ht x).symm
    have hcont : Continuous (fun x => Γ t (ψ t x)) :=
      hΓ.continuousOn.comp_continuous (f := fun x : M => ((t, ψ t x) : ℝ × M))
        (continuous_const.prodMk (contMDiff_sliceAK hψ ht).continuous)
        (fun x => ⟨⟨ht.1, ht.2.trans hδT⟩, mem_univ _⟩)
    rw [← heq] at hcont ⊢
    exact isLagImmAK_graphMapAK hdim hD hΨ (rstA_contDiffOn_chartRep hsl) hcont
      (fun x => (hcov' t ht x).1)
  have hG'N : IsNormalFamilyAKS (n := n) A (-1) δ (fun t x => Γ t (ψ t x)) :=
    isNormalFamilyAKS_comp hA hδ (hΓ.mono hδT) hψ hlag
  obtain ⟨χ', hχ0, hχ⟩ := exists_chiAKS hA hδ hG'N
  have hχc : ∀ s ∈ Icc (0 : ℝ) δ, ∀ x : M, graphMapAK D Ψ (w s) (χ' s x) = Γ s x := by
    intro s hs x
    have h := psi_comp_chiAKS hA hδ hG'N (hΓ.mono hδT) hψ hψ0 (fun t ht x => rfl)
      (χ := fun t x => χ' t x) hχ0 hχ hs x
    rw [← hG'eq s hs (χ' s x)]
    show Γ s (ψ s (χ' s x)) = Γ s x
    rw [h]
  -- the scalar side
  obtain ⟨g, -⟩ := exists_inducedMetricAK hA hF
  obtain ⟨T₁, s, hs, hsδ, hsT₁, Θ'', hΘ'', hΘ''0⟩ := rsa_scalar g hdim hA hD hΨ hδ hwsm hw0
  have hsT : s ≤ T := hsδ.trans hδT
  -- the flow from `Φ (T - s)`
  have hΘ : IsFlowAK (n := n) A T₁ (fun t x => Θ'' t (χ' s x)) := hΘ''.comp_diffeo hA (χ' s)
  have hΘ0 : ∀ x, Θ'' 0 (χ' s x) = Φ (T - s) x := by
    intro x
    rw [hΘ''0, hχc s ⟨hs.le, hsδ⟩ x, hΓΦ]
  -- uniqueness on `[0, s]`
  have hsh : IsFlowAK (n := n) A s (fun t => Φ (t + (T - s))) := by
    have h := hΦ.shift (a := T - s) (by linarith)
    rwa [show T - (T - s) = s by ring] at h
  have hΘs : IsFlowAK (n := n) A s (fun t x => Θ'' t (χ' s x)) := hΘ.mono hsT₁.le
  have hun := flow_uniqueAK hdim hA hS hΘs hsh (by
    funext x
    show Θ'' 0 (χ' s x) = Φ (0 + (T - s)) x
    rw [zero_add]
    exact hΘ0 x)
  have hΦ' : IsFlowAK (n := n) A (T - s + s) Φ := by rwa [sub_add_cancel]
  obtain ⟨Ψ', hΨ', hΨΦ⟩ := rst_glueAK (a := T - s) (by linarith) hs hsT₁.le hΦ' hΘ
    (fun t ht => by
      have h := hun t ht
      rw [add_comm t (T - s)] at h
      exact h)
  refine ⟨T₁ - s, by linarith, Ψ', ?_, ?_⟩
  · rw [show T + (T₁ - s) = T - s + T₁ by ring]
    exact hΨ'
  · rw [sub_add_cancel] at hΨΦ
    exact hΨΦ

end restart

section compact

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] [CompactSpace N] [T2Space N]

/-- **Restart.** A flow of Lagrangian immersions of a compact manifold into a compact almost Kähler manifold on
`[0, T]` extends to a flow on `[0, T + ε]` for some `ε > 0`. -/
theorem isFlowAK_restart {A : AKMfd ι N} (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) {T : ℝ}
    (hT : 0 < T) {Φ : ℝ → M → N} (hΦ : IsFlowAK (n := n) A T Φ) :
    ∃ ε > 0, ∃ Ψ : ℝ → M → N, IsFlowAK (n := n) A (T + ε) Ψ ∧ ∀ t ∈ Icc (0 : ℝ) T, Ψ t = Φ t := by
  obtain ⟨S, hS⟩ := exists_spray (EuclideanSpace ℝ ι) N
  exact isFlowAK_restart_of_spray hdim hA hS hT hΦ

end compact

/-- info: 'CWFlow.AK.isFlowAK_restart_of_spray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isFlowAK_restart_of_spray

/-- info: 'CWFlow.AK.isFlowAK_restart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isFlowAK_restart

end CWFlow.AK
