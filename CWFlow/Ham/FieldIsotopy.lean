import CWFlow.Ham.FieldChart
import CWFlow.Flow.Reparam

/-!
# The Hamiltonian isotopy and the chart form of the key identity (P15b)

* `exists_hamIsotopyAK`: on a closed almost Kähler manifold, the time-dependent Hamiltonian field of a jointly
  smooth `f` has a flow of diffeomorphisms `ψ t`, `ψ 0 = id`, smooth in `(t, q)` with smooth inverses on
  `Ioo (-1) (T+1) × N`, and `∂ₜ ψ t q = hamFieldAK A f t (ψ t q)`.
* `hamV_chart_eq_velH_add`: the chart version of `hamV_eq_velH_add` along a Lagrangian immersion `G : M → N`.
-/

open Set Filter Bundle
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.Ham

open CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "𝕍" => EuclideanSpace ℝ ι

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] {A : AKMfd ι N} {f : ℝ → N → ℝ}

/-- **The Hamiltonian isotopy** of a jointly smooth time-dependent Hamiltonian on a closed almost Kähler
manifold. -/
theorem exists_hamIsotopyAK [CompactSpace N] [T2Space N] (hA : IsAKMfd A)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ ψ : ℝ → (N ≃ₘ⟮𝓘(ℝ, 𝕍), 𝓘(ℝ, 𝕍)⟯ N),
      (∀ q, ψ 0 q = q) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝕍)) 𝓘(ℝ, 𝕍) ∞ (fun q : ℝ × N => ψ q.1 q.2)
        (Ioo (-1) (T + 1) ×ˢ univ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝕍)) 𝓘(ℝ, 𝕍) ∞ (fun q : ℝ × N => (ψ q.1).symm q.2)
        (Ioo (-1) (T + 1) ×ˢ univ) ∧
      ∀ t ∈ Ioo (-1) (T + 1), ∀ q, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝕍) (fun s => ψ s q) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (hamFieldAK A f t (ψ t q))) :=
  CWFlow.exists_reparam_flow (hamFieldAK A f) (contMDiff_hamFieldAK hA hf) hT

/-- info: 'CWFlow.Ham.exists_hamIsotopyAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_hamIsotopyAK

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- **Chart form of the key identity**: for a Lagrangian immersion `G : M → N`, a smooth `f : N → ℝ`, and
`d(f ∘ G) = d(pot[G])` in the charts `α`, `p` at `y`, the field `J∇f` read in the chart `p` at `G((chart α)⁻¹ y)`
(this is `hamFieldAK A (fun _ => f) t` read in the chart `p`, by `trivAt_hamFieldAK`) is
`velH + DX(tangential part)`, `X = chartMap G α p`. -/
theorem hamV_chart_eq_velH_add (hA : IsAKMfd A) {G : M → N} (hG : IsLagImmAK (n := n) A G)
    {f : N → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝕍) 𝓘(ℝ, ℝ) ∞ f) {α : M} {p : N} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ chartDomF (n := n) (ι := ι) G α p) (hcard : Fintype.card ι = n + n)
    (hpot : fderiv ℝ (fun y' => f ((chart 𝕍 p).symm (chartMap (n := n) G α p y'))) y =
      fderiv ℝ (potH (A.d p) (chartMap (n := n) G α p)) y) :
    hamV (A.d p) (fun z => f ((chart 𝕍 p).symm z)) (chartMap (n := n) G α p y) =
      velH (A.d p) (chartMap (n := n) G α p) y +
        fderiv ℝ (chartMap (n := n) G α p) y
          (tanCoef (A.d p) (chartMap (n := n) G α p) y
            (hamV (A.d p) (fun z => f ((chart 𝕍 p).symm z)) (chartMap (n := n) G α p y))) := by
  have hf' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝕍)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => (fun (_ : ℝ) (x : N) => f x) q.1 q.2) :=
    hf.comp contMDiff_snd
  have hpT : chartMap (n := n) G α p y ∈ (chart 𝕍 p).target := (chart 𝕍 p).map_source hy.2
  have hFd : DifferentiableAt ℝ (fun z => f ((chart 𝕍 p).symm z)) (chartMap (n := n) G α p y) :=
    ((contDiffOn_chartRead_t (f := fun (_ : ℝ) (x : N) => f x) hf' 0 p).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, 𝕍)) p).mem_nhds hpT)).differentiableAt (by simp)
  exact hamV_eq_velH_add (hA.isAK p) (hG.lag α p) (fun x hx => (chart 𝕍 p).map_source hx.2) hy hcard hFd hpot

/-- info: 'CWFlow.Ham.hamV_chart_eq_velH_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hamV_chart_eq_velH_add

end CWFlow.Ham
