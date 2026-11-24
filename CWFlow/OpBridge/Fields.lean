import CWFlow.OpBridge.Defs
import CWFlow.Bridge.Fields

/-!
# The Mantegazza–Martinazzi data of a chart operator: the algebraic fields

The analogue of `Bridge/Fields.lean` for `OpBridge/Defs.lean`:

* `mmEf_lower`, `mmb_lower`: `E` and `b` do not depend on the top component of the jet;
* `mmEf_symm`, `mmEf_pos`: `E` is symmetric, and positive definite on the domain.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle ShortTime ShortTime.HFlow CWFlow.JetRec
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open CWFlow.Bridge ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.OpBridge

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (op : ChartOp E M)

/-! ### Dependence on the lower part of the jet -/

theorem Ci_lower (α x : M) {ζ ζ' : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x}
    (h : ∀ k, k ≠ Fin.last (2 * 2) → ζ k = ζ' k) : Ci g op α x ζ = Ci g op α x ζ' := by
  unfold Ci ChartOp.Cz
  rw [(cJet_lower g α x h).1, (cJet_lower g α x h).2.1]

theorem good_lower (α x : M) {ζ ζ' : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x}
    (h : ∀ k, k ≠ Fin.last (2 * 2) → ζ k = ζ' k) : good g op α x ζ ↔ good g op α x ζ' := by
  unfold good
  rw [(cJet_lower g α x h).1]

theorem good_zeroTopC (α x : M) (ζ : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x) :
    good g op α x (zeroTopC ζ) ↔ good g op α x ζ :=
  good_lower g op α x fun _ hk => zeroTopC_apply_of_ne ζ hk

theorem mmEf_lower (t : ℝ) (x : M) (ζ ζ' : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x)
    (h : ∀ k, k ≠ Fin.last (2 * 2) → ζ k = ζ' k) : mmEf g op t x ζ = mmEf g op t x ζ' := by
  unfold mmEf
  exact Finset.sum_congr rfl fun i _ => by rw [Ci_lower g op i.1 x h]

theorem mmb_lower (t : ℝ) (x : M) (ζ ζ' : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x)
    (h : ∀ k, k ≠ Fin.last (2 * 2) → ζ k = ζ' k) : mmb g op t x ζ = mmb g op t x ζ' := by
  unfold mmb mmbS
  rw [zeroTopC_congr h]

/-! ### Symmetry and positivity -/

theorem mmEf_apply (t : ℝ) (x : M) (ζ : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x)
    (ξ η : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    mmEf g op t x ζ ξ η =
      ∑ i : PIdx E M, patchρ E M i x * cometricAtC i.1 x (Ci g op i.1 x ζ) ξ η := by
  simp only [mmEf, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

theorem mmEf_symm (t : ℝ) (x : M) (ζ : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x)
    (ξ η : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) : mmEf g op t x ζ ξ η = mmEf g op t x ζ η ξ := by
  rw [mmEf_apply, mmEf_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [cometricAtC_symm]

variable {g op}

theorem mmEf_pos (hop : IsChartOp op) {t : ℝ} {x : M} {ζ : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x}
    (hζ : ζ ∈ mmDom g op t x)
    {ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) : 0 < mmEf g op t x ζ ξ ξ := by
  rw [mmEf_apply]
  have hterm : ∀ i : PIdx E M, 0 < patchρ E M i x →
      0 < patchρ E M i x * cometricAtC i.1 x (Ci g op i.1 x ζ) ξ ξ := by
    intro i hi
    have hx : x ∈ tsupport (patchρ E M i) := subset_tsupport _ (Function.mem_support.2 hi.ne')
    have hgood : good g op i.1 x ζ := hζ i hx
    exact mul_pos hi (cometricAtC_pos (mem_source_of_mem_tsupport hx)
      (hop.C_pos i.1 (chart E i.1 x, (cJet g i.1 x ζ).1, (cJet g i.1 x ζ).2.1) hgood) hξ)
  obtain ⟨i₀, hi₀⟩ := (patchρ E M).exists_pos_of_mem (mem_univ x)
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, hterm i₀ hi₀⟩
  rcases ((patchρ E M).nonneg i x).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
  · exact (hterm i hpos).le

end CWFlow.OpBridge
