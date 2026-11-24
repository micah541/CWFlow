import CWFlow.OpBridge.Data
import CWFlow.OpBridge.Realizable
import CWFlow.Bridge.ScalarSolution

/-!
# The scalar equation for an abstract chart operator: existence, uniqueness, meaning of a solution

For a chart operator `op` satisfying `IsChartOp` (`OpBridge/Defs.lean`) on a closed manifold `M`:

* `lam_opData_F`: on the jet of a function `u`, the right side of the Mantegazza–Martinazzi equation `opData` is
  `P α` of the coordinate jet of `u`, in any chart `α` around `x` whose domain contains the jet;
* `exists_scalar_solution`, `scalar_solution_unique`: the Mantegazza–Martinazzi theorem for `opData`, from `u = 0`;
* `hasDerivWithinAt_fnOf`: a solution satisfies `∂ₜ u(t, x) = P α (chart α x, jet of u(t) in the chart α)`;
* `isSolution_scalarFam`: conversely, a jointly smooth family `f` with `∂ₜ f = P` and good jets is a solution.

The generic versions of `Bridge/Realizable.lean` (second half), `Bridge/Existence.lean` and
`Bridge/ScalarSolution.lean`.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle ShortTime ShortTime.HFlow CWFlow.JetRec
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral DifferentialGeometry.Analysis.Elliptic
open CWFlow.Bridge
open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.OpBridge

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {op : ChartOp E M} (hop : IsChartOp op)
include hop

/-- **The right side of the Mantegazza–Martinazzi equation at the jet of a function is the chart operator** of
the jet, computed in any chart `α` around `x` whose domain contains the jet. -/
theorem lam_opData_F (u : SmoothCcTensor g 0 0) (t : ℝ) {α x : M}
    (hζ : covJet g 0 0 (2 * 2) u x ∈ mmDom g op t x) (hα : x ∈ patchU E α)
    (hgα : good g op α x (covJet g 0 0 (2 * 2) u x)) :
    lam x ((opData g hop).F t x (covJet g 0 0 (2 * 2) u x)) = op.Pf α (fnOf g u) (chart E α x) := by
  set ζ := covJet g 0 0 (2 * 2) u x with hζdef
  set Q := op.Pf α (fnOf g u) (chart E α x) with hQ
  have hF' : (opData g hop).F t x ζ =
      frameSum 2 x (fun _ => mmEf g op t x ζ) (stdFrame x) (stdCoframe x) (ζ (Fin.last (2 * 2))) +
        mmb g op t x ζ := rfl
  rw [hF', map_add, lam_mmb, mmEf_covJet hop u t hζ hα hgα]
  set A := lam x (frameSum 2 x (fun _ => cometricAtC α x (Ci g op α x ζ)) (stdFrame x)
    (stdCoframe x) (ζ (Fin.last (2 * 2)))) with hA
  -- each active chart contributes `Q − A` to the lower-order term
  have hterm : ∀ i : PIdx E M, patchρ E M i x * Fi g op i.1 x (zeroTopC ζ) =
      patchρ E M i x * (Q - A) := by
    intro i
    by_cases h0 : patchρ E M i x = 0
    · rw [h0, zero_mul, zero_mul]
    · have hx : x ∈ tsupport (patchρ E M i) := subset_tsupport _ (Function.mem_support.2 h0)
      have hi := tsupport_patchρ_subset i hx
      have hgi := hζ i hx
      have hsymi : ∀ a b, (cJet g i.1 x ζ).2.1 ![a, b] = (cJet g i.1 x ζ).2.1 ![b, a] := by
        intro a b
        rw [hζdef, cJet_covJet g u hi]
        exact jetOf_two_symm (contDiffAt_chartRep_fnOf g u hi.1) a b
      have h1 := lam_frameSum_cometricAtC_eq hop (mem_source_of_mem_tsupport hx) hgi hsymi
      rw [cometricAtC_covJet_indep hop u hi hα hgi hgα] at h1
      have h2 : Fi g op i.1 x ζ = Q := by
        rw [hQ, Fi_covJet_indep hop u hi hα hgi hgα, Fi_covJet g u hα]
      rw [h2] at h1
      congr 1
      linarith
  unfold mmbS
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul]
  have h1 : ∑ i : PIdx E M, patchρ E M i x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact (patchρ E M).sum_eq_one (mem_univ x)
  rw [h1, one_mul]
  ring

/-- The zero function lies in the domain of the equation. -/
theorem covJet_zero_mem_mmDom (t : ℝ) (x : M) :
    covJet g 0 0 (2 * 2) (0 : SmoothCcTensor g 0 0) x ∈ mmDom g op t x := by
  intro i hx
  have hi := tsupport_patchρ_subset i hx
  unfold good
  rw [cJet_covJet g 0 hi]
  have h0 : (jetOf (chartRep E (fnOf g (0 : SmoothCcTensor g 0 0)) i.1) (chart E i.1 x)).1 = 0 := by
    show fderiv ℝ (chartRep E (fnOf g (0 : SmoothCcTensor g 0 0)) i.1) (chart E i.1 x) = 0
    rw [fnOf_zero]
    exact fderiv_const_apply (0 : ℝ)
  rw [h0]
  exact hop.zero_mem i.1 _ ((chart E i.1).map_source hi.1)

/-- **Short-time existence for the scalar equation**, starting from `u = 0`. -/
theorem exists_scalar_solution :
    ∃ T > 0, ∃ u : ℝ → SmoothCcTensor g 0 0, (opData g hop).toEquationData.IsSolution g 0 T u :=
  (mantegazza_martinazzi (opData g hop) (by norm_num) g).1 0
    fun x => covJet_zero_mem_mmDom g hop 0 x

/-- **Uniqueness for the scalar equation.** -/
theorem scalar_solution_unique (u₀ : SmoothCcTensor g 0 0) (T : ℝ) (u v : ℝ → SmoothCcTensor g 0 0)
    (hu : (opData g hop).toEquationData.IsSolution g u₀ T u)
    (hv : (opData g hop).toEquationData.IsSolution g u₀ T v) :
    ∀ t ∈ Icc (0 : ℝ) T, u t = v t :=
  (mantegazza_martinazzi (opData g hop) (by norm_num) g).2.1 u₀ T u v hu hv

/-- **A solution of the Mantegazza–Martinazzi equation solves the scalar equation:**
`∂ₜ u(t, x) = P α (chart α x, jet of u(t) in the chart α)`, in any chart `α` around `x` whose domain contains the
jet. -/
theorem hasDerivWithinAt_fnOf {u₀ : SmoothCcTensor g 0 0} {T : ℝ} {u : ℝ → SmoothCcTensor g 0 0}
    (hu : (opData g hop).toEquationData.IsSolution g u₀ T u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {α x : M} (hα : x ∈ patchU E α) (hgα : good g op α x (covJet g 0 0 (2 * 2) (u t) x)) :
    HasDerivWithinAt (fun τ => fnOf g (u τ) x) (op.Pf α (fnOf g (u t)) (chart E α x)) (Icc 0 T) t := by
  have h1 := (scal E).hasFDerivAt.comp_hasDerivWithinAt t (hu.eqn t ht x)
  have h2 : (scal E ∘ fun τ => TensorRSSpace.toModel ((u τ).toSection x)) =
      fun τ => fnOf g (u τ) x := funext fun τ => scal_toModel x _
  rw [h2] at h1
  have h3 := lam_opData_F g hop (u t) t (hu.jets_mem t ht x) hα hgα
  rw [← h3, ← scal_toModel]
  exact h1

/-- **A family of functions solving the scalar equation is a Mantegazza–Martinazzi solution.** -/
theorem isSolution_scalarFam {f : ℝ → M → ℝ} {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2)
      (Icc 0 T ×ˢ univ))
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : PIdx E M, ∀ x ∈ tsupport (patchρ E M i), op.GoodAt i.1 (f t) x)
    (heq : ∀ t ∈ Icc (0 : ℝ) T, ∀ x α : M, x ∈ patchU E α → op.GoodAt α (f t) x →
      HasDerivWithinAt (fun s => f s x) (op.Pf α (f t) (chart E α x)) (Icc 0 T) t) :
    (opData g hop).toEquationData.IsSolution g (scalarFam g f 0) T (scalarFam g f) := by
  have hsl : ∀ t ∈ Icc (0 : ℝ) T, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f t) := fun t ht =>
    contMDiff_slice_fn hf ht
  have hjets : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      covJet g 0 0 (2 * 2) (scalarFam g f t) x ∈ mmDom g op t x := by
    intro t ht x i hi
    unfold good
    rw [cJet_covJet g _ (tsupport_patchρ_subset i hi), fnOf_scalarFam g (hsl t ht)]
    exact (hdom t ht i x hi).2
  refine ⟨hT, hT1, jointlySmoothOn_scalarFam g hf, rfl, hjets, fun t ht x => ?_⟩
  obtain ⟨i, hi⟩ := (patchρ E M).exists_pos_of_mem (mem_univ x)
  have hx : x ∈ tsupport (patchρ E M i) := subset_tsupport _ (Function.mem_support.2 hi.ne')
  have hα := tsupport_patchρ_subset i hx
  have hgα := hjets t ht x i hx
  have hlam := lam_opData_F g hop (scalarFam g f t) t (hjets t ht x) hα hgα
  rw [fnOf_scalarFam g (hsl t ht)] at hlam
  have hd := (heq t ht x i.1 hα (hdom t ht i x hx)).smul_const
    (TensorRSSpace.toModel (unit00 (I := 𝓘(ℝ, E)) x))
  have hval : TensorRSSpace.toModel ((opData g hop).toEquationData.F t x
      (covJet g 0 0 (2 * 2) (scalarFam g f t) x)) =
      (op.Pf i.1 (f t) (chart E i.1 x)) • TensorRSSpace.toModel (unit00 (I := 𝓘(ℝ, E)) x) := by
    have h1 := eq_lam_smul_unit00 x
      ((opData g hop).F t x (covJet g 0 0 (2 * 2) (scalarFam g f t) x))
    rw [hlam] at h1
    show TensorRSSpace.toModel ((opData g hop).F t x
      (covJet g 0 0 (2 * 2) (scalarFam g f t) x)) = _
    rw [h1, toModel_smul00]
  rw [hval]
  refine hd.congr (fun s hs => ?_) ?_
  · rw [scalarFam_eq g (hsl s hs), scalarTensor_toSection, toModel_smul00]
  · rw [scalarFam_eq g (hsl t ht), scalarTensor_toSection, toModel_smul00]

/-- info: 'CWFlow.OpBridge.exists_scalar_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_scalar_solution

/-- info: 'CWFlow.OpBridge.hasDerivWithinAt_fnOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivWithinAt_fnOf

/-- info: 'CWFlow.OpBridge.isSolution_scalarFam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isSolution_scalarFam

end CWFlow.OpBridge
