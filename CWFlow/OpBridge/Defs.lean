import CWFlow.Bridge.Defs

/-!
# The scalar equation for an abstract chart operator: definitions

`Bridge/` writes the scalar equation `∂ₜu = −div(JH)[F_u]` of the flow in `ℂⁿ` as Mantegazza–Martinazzi data.
Everything there uses the ambient space only through three functions of the coordinate jet of `u` in a chart
`α` of `M`: the operator itself, the cometric `g⁻¹` of the graph, and the domain of jets where both are defined.
This file axiomatizes exactly that interface (`ChartOp`, `IsChartOp`), so that the MM data, existence, uniqueness
and the realizable identity (the other files of `OpBridge/`) are proved once, for `ℂⁿ` (`OpBridge/Tier1.lean`)
and for almost Kähler targets (blueprint §3, Prop. `prop:scalar`).

* `trC C B = Σᵢ B(bᵢ, C εᵢ)`: the trace of `B` with respect to a cometric `C : E* → E` (for `C = ginvOf L` this
  is tier 1's `trOf L`, by `rfl`).
* `cometricAtC α x C`: the symmetrized cometric on covectors at `x`, read in the chart at `α` (for
  `C = ginvOf L` this is `Bridge.cometricAt α x L`, by `rfl`).
* `ChartOp E M`: per chart `α`, a domain `dom α ⊆ E × E*` of 1-jets, a cometric `C α (y, Du, D²u)` and an operator
  `P α (y, Du, D²u, D³u, D⁴u)`.
* `IsChartOp`: the domain is open and contains the zero section; `C`, `P` are smooth on it; `C` is symmetric and
  positive definite; `P` is affine in the top jet with principal part `−tr_C tr_C` (pairing slots `(0,3), (1,2)`,
  as in tier 1's `Pjet_add_top`); on jets of functions, `P` is independent of the chart and `C` transforms as a
  cometric.
* The glued MM fields `good`, `Fi`, `Ci`, `mmDom`, `mmEf`, `mmbS`, `mmb`, as in `Bridge/Defs.lean` (whose patches,
  partition of unity, chart readings `cJet`, `permTop`, `zeroTopC`, `unitT` are reused).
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

/-! ### Traces and cometrics -/

section Trace

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The trace `Σᵢ B(bᵢ, C εᵢ)` of `B` with respect to the cometric `C : E* → E`. -/
def trC {W : Type*} [AddCommMonoid W] (C : (E →L[ℝ] ℝ) →L[ℝ] E) (B : E → E → W) : W :=
  ∑ i, B (bas E i) (C (dualBas i))

theorem trOf_eq_trC {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {W : Type*}
    [AddCommMonoid W] (L : E →L[ℝ] V) (B : E → E → W) : trOf L B = trC (ginvOf L) B := rfl

end Trace

section Cometric

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

/-- The symmetrized cometric `C` on covectors at `x`, read in the chart at `α`:
`(ξ, η) ↦ ½ (ξ_α(C η_α) + η_α(C ξ_α))`, `ξ_α = chartCovec α x ξ`. -/
def cometricAtC (α x : M) (C : (E →L[ℝ] ℝ) →L[ℝ] E) :
    (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun ξ η => (1 / 2 : ℝ) * (chartCovec α x ξ (C (chartCovec α x η)) +
      chartCovec α x η (C (chartCovec α x ξ))))
    (fun ξ ξ' η => by simp only [chartCovec_add, map_add, add_apply]; ring)
    (fun c ξ η => by simp only [chartCovec_smul, map_smul, smul_apply, smul_eq_mul]; ring)
    (fun ξ η η' => by simp only [chartCovec_add, map_add, add_apply]; ring)
    (fun c ξ η => by simp only [chartCovec_smul, map_smul, smul_apply, smul_eq_mul]; ring)

theorem cometricAtC_apply (α x : M) (C : (E →L[ℝ] ℝ) →L[ℝ] E) (ξ η : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    cometricAtC α x C ξ η = (1 / 2 : ℝ) * (chartCovec α x ξ (C (chartCovec α x η)) +
      chartCovec α x η (C (chartCovec α x ξ))) := rfl

theorem cometricAt_eq_cometricAtC {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α x : M) (L : E →L[ℝ] V) : cometricAt α x L = cometricAtC α x (ginvOf L) := rfl

theorem cometricAtC_symm (α x : M) (C : (E →L[ℝ] ℝ) →L[ℝ] E) (ξ η : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    cometricAtC α x C ξ η = cometricAtC α x C η ξ := by
  simp only [cometricAtC_apply]; ring

/-- For a symmetric `C`, the symmetrized cometric is `ξ_α(C η_α)`. -/
theorem cometricAtC_eq (α x : M) {C : (E →L[ℝ] ℝ) →L[ℝ] E} (hC : ∀ ξ η : E →L[ℝ] ℝ, ξ (C η) = η (C ξ))
    (ξ η : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    cometricAtC α x C ξ η = chartCovec α x ξ (C (chartCovec α x η)) := by
  rw [cometricAtC_apply, hC (chartCovec α x η)]; ring

theorem cometricAtC_pos {α x : M} (hx : x ∈ (chartAt E α).source) {C : (E →L[ℝ] ℝ) →L[ℝ] E}
    (hC : ∀ ξ : E →L[ℝ] ℝ, ξ ≠ 0 → 0 < ξ (C ξ)) {ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    0 < cometricAtC α x C ξ ξ := by
  rw [cometricAtC_apply]
  have h := hC _ (mt (chartCovec_eq_zero_iff hx ξ).1 hξ)
  linarith

end Cometric

/-! ### The interface -/

section Interface

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (M : Type*) [TopologicalSpace M] [ChartedSpace E M]

/-- The 2-jet `(Du, D²u)` of a function, the argument of the cometric. -/
abbrev Jet12 := (E →L[ℝ] ℝ) × (E [×2]→L[ℝ] ℝ)

/-- A family of chart operators for the scalar equation: for each chart `α` of `M`, a domain of 1-jets
`dom α ⊆ E × E*`, the cometric `C α (y, Du, D²u) : E* → E` of the graph, and the operator
`P α (y, Du, D²u, D³u, D⁴u)`. -/
structure ChartOp where
  /-- the domain of 1-jets `(y, Du(y))` in the chart at `α` -/
  dom : M → Set (E × (E →L[ℝ] ℝ))
  /-- the cometric of the graph, as a function of `(y, Du, D²u)` -/
  C : M → E × Jet12 E → (E →L[ℝ] ℝ) →L[ℝ] E
  /-- the operator, as a function of `(y, Du, D²u, D³u, D⁴u)` -/
  P : M → E × SJet E → ℝ

variable {E M}

/-- The cometric at the 4-jet `(y, z)`. -/
abbrev ChartOp.Cz (op : ChartOp E M) (α : M) (y : E) (z : SJet E) : (E →L[ℝ] ℝ) →L[ℝ] E :=
  op.C α (y, z.1, z.2.1)

/-- The cometric of the chart graph of `f : M → ℝ` at `y`. -/
abbrev ChartOp.Cf (op : ChartOp E M) (α : M) (f : M → ℝ) (y : E) : (E →L[ℝ] ℝ) →L[ℝ] E :=
  op.Cz α y (jetOf (chartRep E f α) y)

/-- The operator on the chart graph of `f : M → ℝ` at `y`. -/
abbrev ChartOp.Pf (op : ChartOp E M) (α : M) (f : M → ℝ) (y : E) : ℝ :=
  op.P α (y, jetOf (chartRep E f α) y)

/-- `f : M → ℝ` is smooth in every chart, and its 1-jet at `x` lies in the domain of the chart at `α`. -/
def ChartOp.GoodAt (op : ChartOp E M) (α : M) (f : M → ℝ) (x : M) : Prop :=
  x ∈ (chart E α).source ∧ (chart E α x, fderiv ℝ (chartRep E f α) (chart E α x)) ∈ op.dom α

/-- The axioms of a chart operator (blueprint Prop. `prop:scalar` and Lemma `lem:inv`, in the form used by the
Mantegazza–Martinazzi data). -/
structure IsChartOp (op : ChartOp E M) : Prop where
  isOpen_dom : ∀ α, IsOpen (op.dom α)
  /-- the zero section (the jet of `u = 0`) is in the domain -/
  zero_mem : ∀ α, ∀ y ∈ (chart E α).target, (y, (0 : E →L[ℝ] ℝ)) ∈ op.dom α
  contDiffAt_C : ∀ α (p : E × Jet12 E), (p.1, p.2.1) ∈ op.dom α → ContDiffAt ℝ ∞ (op.C α) p
  contDiffAt_P : ∀ α (p : E × SJet E), (p.1, p.2.1) ∈ op.dom α → ContDiffAt ℝ ∞ (op.P α) p
  C_symm : ∀ α (p : E × Jet12 E), (p.1, p.2.1) ∈ op.dom α → ∀ ξ η : E →L[ℝ] ℝ,
    ξ (op.C α p η) = η (op.C α p ξ)
  C_pos : ∀ α (p : E × Jet12 E), (p.1, p.2.1) ∈ op.dom α → ∀ ξ : E →L[ℝ] ℝ, ξ ≠ 0 → 0 < ξ (op.C α p ξ)
  /-- affine in the top jet, with principal part `−tr_C tr_C`, on jets with symmetric second-order part -/
  P_add_top : ∀ α (y : E) (z : SJet E), (y, z.1) ∈ op.dom α → (∀ a b, z.2.1 ![a, b] = z.2.1 ![b, a]) →
    ∀ ζ : E [×4]→L[ℝ] ℝ, op.P α (y, addTop z ζ) = op.P α (y, z) -
      trC (op.Cz α y z) fun a c => trC (op.Cz α y z) fun b d => ζ ![a, b, d, c]
  /-- on jets of functions, the operator does not depend on the chart -/
  P_transition : ∀ f : M → ℝ, (∀ α, ContDiffOn ℝ ∞ (chartRep E f α) (chart E α).target) →
    ∀ {α β x : M}, op.GoodAt α f x → op.GoodAt β f x →
      op.Pf α f (chart E α x) = op.Pf β f (chart E β x)
  /-- on jets of functions, `C` transforms as a cometric: `Dτ ∘ C_α ∘ Dτ* = C_β` -/
  C_transition : ∀ f : M → ℝ, (∀ α, ContDiffOn ℝ ∞ (chartRep E f α) (chart E α).target) →
    ∀ {α β x : M}, op.GoodAt α f x → op.GoodAt β f x → ∀ η : E →L[ℝ] ℝ,
      fderiv ℝ (transition E α β) (chart E α x)
          (op.Cf α f (chart E α x) (η.comp (fderiv ℝ (transition E α β) (chart E α x)))) =
        op.Cf β f (chart E β x) η

end Interface

/-! ### The Mantegazza–Martinazzi fields -/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (op : ChartOp E M)

/-- The 1-jet of the covariant jet `ζ`, read in the chart at `α`, lies in the domain. -/
def good (α x : M) (ζ : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x) : Prop :=
  (chart E α x, (cJet g α x ζ).1) ∈ op.dom α

/-- The chart operator at a covariant jet. -/
def Fi (α x : M) (ζ : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x) : ℝ :=
  op.P α (chart E α x, permTop (cJet g α x ζ))

/-- The cometric of the chart at a covariant jet. -/
def Ci (α x : M) (ζ : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x) : (E →L[ℝ] ℝ) →L[ℝ] E :=
  op.Cz α (chart E α x) (cJet g α x ζ)

/-- The domain: the 1-jet lies in the domain of each chart whose bump function is nonzero near `x`. -/
def mmDom (_t : ℝ) (x : M) : Set (CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x) :=
  {ζ | ∀ i : PIdx E M, x ∈ tsupport (patchρ E M i) → good g op i.1 x ζ}

/-- The principal coefficient: the glued cometric. -/
def mmEf (_t : ℝ) (x : M) (ζ : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x) :
    (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : PIdx E M, patchρ E M i x • cometricAtC i.1 x (Ci g op i.1 x ζ)

/-- The scalar lower-order term. -/
def mmbS (x : M) (ζ : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x) : ℝ :=
  ∑ i : PIdx E M, patchρ E M i x * Fi g op i.1 x (zeroTopC ζ)

/-- The lower-order term. -/
def mmb (_t : ℝ) (x : M) (ζ : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x) : TensorRSSpace 0 0 𝓘(ℝ, E) x :=
  mmbS g op x ζ • unitT x

theorem lam_mmb (t : ℝ) (x : M) (ζ : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x) :
    lam (I := 𝓘(ℝ, E)) x (mmb g op t x ζ) = mmbS g op x ζ := by
  rw [mmb, map_smul, lam_unitT, smul_eq_mul, mul_one]

end CWFlow.OpBridge
