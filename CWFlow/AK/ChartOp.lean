import CWFlow.AK.CotDarboux
import CWFlow.OpBridge.TraceBasis
import CWFlow.OpBridge.Existence

/-!
# The almost Kähler instance of the chart-operator interface (blueprint §3, Prop. `prop:scalar`)

Given Darboux data `D` on the cotangent charts of `M` (`CotDarboux`, `IsCotDarboux`), the chart operators of the
scalar equation are the graph operator `PD (D.d α)` and the cometric `CD (D.d α)` of `AK/GraphOp.lean`, on the
domain of 1-jets `(y, ξ)` with `toW (y, ξ) ∈ D.O α` (`akOp D`). `isChartOp_akOp`: these satisfy `IsChartOp`.

* `P_add_top`: `PD_add_top_CD` plus the computation of the trace `trC` in the standard basis (`trC_std`).
* `P_transition`: `potH_graphH_eq_PD` and `potH_graphH_transition` (pullback by the cotangent lift, then
  reparametrization by the change of chart).
* `C_transition`: `gH_graphH_eq_gD`, `gH_graphH_transition` (`g_α = Aᵀ g_β A`), `iv_key` and
  `cd_cometric_alg`.
* `exists_akOp_solution`, `akOp_solution_unique`: existence and uniqueness of the scalar equation `∂ₜu = P` for
  `akOp D` (from `OpBridge/Existence.lean`).
-/

open Set Filter
open scoped ContDiff Matrix Topology Manifold

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-! ### Traces in the standard basis -/

theorem cd_slot_lin (ζ : 𝔼 [×4]→L[ℝ] ℝ) (m : Fin 4 → 𝔼) (i : Fin 4) :
    IsLinearMap ℝ fun v => ζ (Function.update m i v) :=
  ⟨fun x y => ζ.map_update_add m i x y, fun c x => ζ.map_update_smul m i c x⟩

theorem cd_lin0 (ζ : 𝔼 [×4]→L[ℝ] ℝ) (b d c : 𝔼) : IsLinearMap ℝ fun a => ζ ![a, b, d, c] := by
  have h : (fun a => ζ ![a, b, d, c]) = fun a => ζ (Function.update ![0, b, d, c] 0 a) := by
    funext a; congr 1; funext i; fin_cases i <;> rfl
  rw [h]; exact cd_slot_lin ζ _ 0

theorem cd_lin1 (ζ : 𝔼 [×4]→L[ℝ] ℝ) (a d c : 𝔼) : IsLinearMap ℝ fun b => ζ ![a, b, d, c] := by
  have h : (fun b => ζ ![a, b, d, c]) = fun b => ζ (Function.update ![a, 0, d, c] 1 b) := by
    funext b; congr 1; funext i; fin_cases i <;> rfl
  rw [h]; exact cd_slot_lin ζ _ 1

theorem cd_lin2 (ζ : 𝔼 [×4]→L[ℝ] ℝ) (a b c : 𝔼) : IsLinearMap ℝ fun d => ζ ![a, b, d, c] := by
  have h : (fun d => ζ ![a, b, d, c]) = fun d => ζ (Function.update ![a, b, 0, c] 2 d) := by
    funext d; congr 1; funext i; fin_cases i <;> rfl
  rw [h]; exact cd_slot_lin ζ _ 2

theorem cd_lin3 (ζ : 𝔼 [×4]→L[ℝ] ℝ) (a b d : 𝔼) : IsLinearMap ℝ fun c => ζ ![a, b, d, c] := by
  have h : (fun c => ζ ![a, b, d, c]) = fun c => ζ (Function.update ![a, b, d, 0] 3 c) := by
    funext c; congr 1; funext i; fin_cases i <;> rfl
  rw [h]; exact cd_slot_lin ζ _ 3

theorem cd_lin_sum {ι : Type*} [Fintype ι] {f : ι → 𝔼 → ℝ} (h : ∀ k, IsLinearMap ℝ (f k)) :
    IsLinearMap ℝ fun v => ∑ k, f k v :=
  ⟨fun x y => by simp [(h _).map_add, Finset.sum_add_distrib],
    fun c x => by simp [(h _).map_smul, Finset.mul_sum]⟩

/-- The trace `trC` in the standard basis of `𝔼 = ℝⁿ`. -/
theorem trC_std (C : (𝔼 →L[ℝ] ℝ) →L[ℝ] 𝔼) (B : 𝔼 → 𝔼 → ℝ) (hB1 : ∀ c, IsLinearMap ℝ fun a => B a c)
    (hB2 : ∀ a, IsLinearMap ℝ fun c => B a c) :
    OpBridge.trC C B = ∑ j, B (ebn j) (C (EuclideanSpace.proj j)) := by
  rw [OpBridge.trC_eq_sum_basis C (EuclideanSpace.basisFun (Fin n) ℝ).toBasis B hB1 hB2]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j = ebn j := by simp
  have h2 : LinearMap.toContinuousLinearMap ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.coord j) =
      (EuclideanSpace.proj j : 𝔼 →L[ℝ] ℝ) := by
    ext v
    simp [Module.Basis.coord_apply]
  rw [h1, h2]

/-- The principal part of the interface, in the standard basis. -/
theorem trC_trC_std (C : (𝔼 →L[ℝ] ℝ) →L[ℝ] 𝔼) (ζ : 𝔼 [×4]→L[ℝ] ℝ) :
    (OpBridge.trC C fun a c => OpBridge.trC C fun b d => ζ ![a, b, d, c]) =
      ∑ a, ∑ c, ζ ![ebn a, ebn c, C (EuclideanSpace.proj c), C (EuclideanSpace.proj a)] := by
  have hin : ∀ a c, (OpBridge.trC C fun b d => ζ ![a, b, d, c]) =
      ∑ k, ζ ![a, ebn k, C (EuclideanSpace.proj k), c] :=
    fun a c => trC_std C _ (fun d => cd_lin1 ζ a d c) (fun b => cd_lin2 ζ a b c)
  simp only [hin]
  exact trC_std C _ (fun c => cd_lin_sum fun k => cd_lin0 ζ _ _ c)
    (fun a => cd_lin_sum fun k => cd_lin3 ζ a _ _)

/-! ### The chart operator -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- **The almost Kähler chart operators**: in the chart `α`, the domain of 1-jets `(y, ξ)` with
`toW (y, ξ) = (y, ξ(e_·)) ∈ D.O α`, the cometric `CD (D.d α)` and the operator `PD (D.d α)` of the graph. -/
noncomputable def akOp (D : CotDarboux n M) : OpBridge.ChartOp 𝔼 M where
  dom α := {q | toW q ∈ D.O α}
  C α p := CD (D.d α) p
  P α p := PD (D.d α) p

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

theorem cd_good {D : CotDarboux n M} {f : M → ℝ} {α x : M} (h : (akOp D).GoodAt α f x) :
    graphH (chartRep 𝔼 f α) (chart 𝔼 α x) ∈ D.O α := h.2

theorem cd_mem_U {D : CotDarboux n M} {f : M → ℝ} {α x : M} (h : (akOp D).GoodAt α f x) :
    chart 𝔼 α x ∈ (chart 𝔼 α).target ∩ graphH (chartRep 𝔼 f α) ⁻¹' D.O α :=
  ⟨(chart 𝔼 α).map_source h.1, h.2⟩

theorem cd_overlap {α β x : M} (hα : x ∈ (chart 𝔼 α).source) (hβ : x ∈ (chart 𝔼 β).source) :
    chart 𝔼 α x ∈ overlap 𝔼 α β :=
  ⟨(chart 𝔼 α).map_source hα, by
    show (chart 𝔼 α).symm (chart 𝔼 α x) ∈ (chart 𝔼 β).source
    rw [(chart 𝔼 α).left_inv hα]
    exact hβ⟩

theorem cd_transition_chart {α β x : M} (hα : x ∈ (chart 𝔼 α).source) :
    transition 𝔼 α β (chart 𝔼 α x) = chart 𝔼 β x := by
  simp only [transition, Function.comp_apply]
  rw [(chart 𝔼 α).left_inv hα]

/-- The operator on the jet of a function is the potential of its chart graph. -/
theorem Pf_akOp {D : CotDarboux n M} (hD : IsCotDarboux D) {f : M → ℝ}
    (hf : ∀ α, ContDiffOn ℝ ∞ (chartRep 𝔼 f α) (chart 𝔼 α).target) {α x : M} (h : (akOp D).GoodAt α f x) :
    (akOp D).Pf α f (chart 𝔼 α x) = potH (D.d α) (graphH (chartRep 𝔼 f α)) (chart 𝔼 α x) := by
  have hU := cd_isOpen_U hD hf α
  rw [potH_graphH_eq_PD (hD.darboux α) hU ((hf α).mono inter_subset_left) (fun w hw => hw.2) (cd_mem_U h)]
  rfl

/-- The cometric on the jet of a function is the inverse of the induced metric of its chart graph. -/
theorem Cf_akOp (D : CotDarboux n M) {f : M → ℝ} (hf : ∀ α, ContDiffOn ℝ ∞ (chartRep 𝔼 f α) (chart 𝔼 α).target)
    {α : M} {y : 𝔼} (hy : y ∈ (chart 𝔼 α).target) (η : 𝔼 →L[ℝ] ℝ) :
    (akOp D).Cf α f y η =
      ∑ a, ∑ b, ((gH (D.d α) (graphH (chartRep 𝔼 f α)) y)⁻¹ a b * η (ebn b)) • ebn a := by
  have hφ : ContDiffAt ℝ ∞ (chartRep 𝔼 f α) y :=
    (hf α).contDiffAt ((isOpen_chart_target (E := 𝔼) α).mem_nhds hy)
  rw [gH_graphH_eq_gD (D.d α) hφ]
  exact CD_apply (D.d α) _ η

/-- **The almost Kähler chart operators satisfy the interface** (blueprint Prop. `prop:scalar`, Lemma `lem:inv`). -/
theorem isChartOp_akOp {D : CotDarboux n M} (hD : IsCotDarboux D) : OpBridge.IsChartOp (akOp D) where
  isOpen_dom α := (hD.darboux α).isOpen.preimage contDiff_toW.continuous
  zero_mem α y hy := hD.zero_mem α y hy
  contDiffAt_C α p hp := contDiffAt_CD (hD.darboux α) hp
  contDiffAt_P α p hp := contDiffAt_PD (hD.darboux α) hp
  C_symm α p hp ξ η := CD_symm (hD.darboux α) hp ξ η
  C_pos α p hp ξ hξ := CD_pos (hD.darboux α) hp ξ hξ
  P_add_top α y z hq _ ζ := by
    show PD (D.d α) (y, (z.1, z.2.1, z.2.2.1, z.2.2.2 + ζ)) = PD (D.d α) (y, z) -
      OpBridge.trC (CD (D.d α) (y, z.1, z.2.1)) fun a c =>
        OpBridge.trC (CD (D.d α) (y, z.1, z.2.1)) fun b d => ζ ![a, b, d, c]
    rw [PD_add_top_CD (hD.darboux α) hq ζ, trC_trC_std]
  P_transition f hf {α β x} hα hβ := by
    have hy := cd_overlap hα.1 hβ.1
    have hτ := cd_transition_chart (β := β) hα.1
    rw [Pf_akOp hD hf hα, Pf_akOp hD hf hβ, ← hτ]
    exact potH_graphH_transition hD hf hy (cd_good hα) (by rw [hτ]; exact cd_good hβ)
  C_transition f hf {α β x} hα hβ η := by
    have hy := cd_overlap hα.1 hβ.1
    have hτ := cd_transition_chart (β := β) hα.1
    have hg := gH_graphH_transition hD hf hy (cd_good hα) (by rw [hτ]; exact cd_good hβ)
    rw [hτ] at hg
    obtain ⟨e, he⟩ := exists_equiv_fderiv_transition hy
    have hA : IsUnit (jacW (transition 𝔼 α β) (chart 𝔼 α x)).det := by
      rw [iv_det_jac]
      exact isUnit_iff_ne_zero.2 (cd_det_ne_zero e he)
    rw [Cf_akOp D hf ((chart 𝔼 α).map_source hα.1), Cf_akOp D hf ((chart 𝔼 β).map_source hβ.1)]
    exact cd_cometric_alg _ _ _ _ (iv_key hA hg) η

/-- info: 'CWFlow.AK.isChartOp_akOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isChartOp_akOp

/-! ### Existence and uniqueness for the scalar equation -/

section Existence

open DifferentialGeometry DifferentialGeometry.Tensor0SBundle ShortTime ShortTime.HFlow CWFlow.JetRec
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral DifferentialGeometry.Analysis.Elliptic

variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
  (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)

/-- **Short-time existence for the almost Kähler scalar equation**, starting from `u = 0`. -/
theorem exists_akOp_solution {D : CotDarboux n M} (hD : IsCotDarboux D) :
    ∃ T > 0, ∃ u : ℝ → SmoothCcTensor g 0 0,
      (OpBridge.opData g (isChartOp_akOp hD)).toEquationData.IsSolution g 0 T u :=
  OpBridge.exists_scalar_solution g (isChartOp_akOp hD)

/-- **Uniqueness for the almost Kähler scalar equation.** -/
theorem akOp_solution_unique {D : CotDarboux n M} (hD : IsCotDarboux D) (u₀ : SmoothCcTensor g 0 0) (T : ℝ)
    (u v : ℝ → SmoothCcTensor g 0 0)
    (hu : (OpBridge.opData g (isChartOp_akOp hD)).toEquationData.IsSolution g u₀ T u)
    (hv : (OpBridge.opData g (isChartOp_akOp hD)).toEquationData.IsSolution g u₀ T v) :
    ∀ t ∈ Icc (0 : ℝ) T, u t = v t :=
  OpBridge.scalar_solution_unique g (isChartOp_akOp hD) u₀ T u v hu hv

end Existence

/-- info: 'CWFlow.AK.exists_akOp_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_akOp_solution

end CWFlow.AK
