import CWFlow.Ham.IsotopyChain
import CWFlow.Ham.Unique
import CWFlow.Flow.Reparam
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.BoundaryExtension.SeeleyTimeExtension

/-!
# The Hamiltonian isotopy carries `Φ₀(M)` to `Φ_t(M)` (P15c, Chen–Warren Lemma 2.2 for flows)

Let `Φ` be a flow of Lagrangian immersions `M → N` in a closed almost Kähler manifold, and `f` a jointly smooth
extension of the potential (`f t (Φ t x) = potAtAK A Φ t x`).  Then
* `exists_sigmaAK`: the flow `σ_t` of the tangential part `hamTanAK` of the Hamiltonian field along `Φ`;
* `hamiltonian_isotopy_of_extensionAK`: `Φ_t ∘ σ_t` and `ψ_t ∘ Φ₀` are integral curves of `hamFieldAK A f`
  (`hasMFDerivWithinAt_hamCurve`) with the same initial value, so they agree (`eqOn_Icc_of_integralCurves`);
* `hamiltonian_isotopy_image_of_extensionAK`: `ψ_t (Φ₀ M) = Φ_t M`.
-/

open Set Filter Bundle
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.Ham

open CWFlow CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] [CompactSpace N] [T2Space N]
variable {A : AKMfd ι N} {f : ℝ → N → ℝ} {Φ : ℝ → M → N} {T : ℝ}

/-- **The flow of the tangential part of the Hamiltonian field along `Φ`.** -/
theorem exists_sigmaAK (hA : IsAKMfd A) (hT : 0 < T)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    (hΦ : IsFlowAK (n := n) A T Φ) :
    ∃ σ : ℝ → (M ≃ₘ⟮𝓘(ℝ, 𝔼), 𝓘(ℝ, 𝔼)⟯ M), (∀ x, σ 0 x = x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => σ q.1 q.2)
        (Ioo (-1) (T + 1) ×ˢ univ) ∧
      ∀ t ∈ Icc 0 T, ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) (fun s => σ s x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (hamTanAK (n := n) A f Φ t (σ t x))) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- in dimension `0` every tangent vector vanishes
    have h0 : ∀ c : 𝔼, c = 0 := fun c => by
      ext i
      exact absurd i.2 (by omega)
    refine ⟨fun _ => Diffeomorph.refl 𝓘(ℝ, 𝔼) M ∞, fun x => rfl, ?_, fun t ht x => ?_⟩
    · exact contMDiffOn_snd
    · have hv : (hamTanAK (n := n) A f Φ t x : 𝔼) = 0 := h0 _
      have hc := hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, 𝔼)) x t
      refine hc.congr_mfderiv ?_
      ext
      show (0 : 𝔼) = ((1 : ℝ →L[ℝ] ℝ) 1) • (hamTanAK (n := n) A f Φ t x : 𝔼)
      rw [hv, smul_zero]
      rfl
  · have : NeZero (Module.finrank ℝ 𝔼) := ⟨by rw [finrank_euclideanSpace_fin]; exact hn.ne'⟩
    obtain ⟨Y, hYsm, hYeq⟩ := DifferentialGeometry.Analysis.ODE.seeley_time_extend (I := 𝓘(ℝ, 𝔼))
      (hamTanAK (n := n) A f Φ) T hT (contMDiffOn_hamTanAK hA hT hf hΦ)
    obtain ⟨σ, h0, hσsm, -, hode⟩ := exists_reparam_flow Y hYsm hT.le
    refine ⟨σ, h0, hσsm, fun t ht x => ?_⟩
    have h := hode t (Icc_subset_Ioo_reparam ht) x
    rwa [hYeq t ht] at h

/-- **The Hamiltonian isotopy of an extension of the potential follows the flow** (Chen–Warren Lemma 2.2, flow
version): `ψ_t (Φ₀ x) = Φ_t (σ_t x)` for a family `σ_t` of diffeomorphisms of `M` with `σ_0 = id`. -/
theorem hamiltonian_isotopy_of_extensionAK (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hT : 0 < T)
    (hΦ : IsFlowAK (n := n) A T Φ)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    (hfΦ : ∀ t ∈ Icc 0 T, ∀ x, f t (Φ t x) = potAtAK (n := n) A Φ t x) :
    ∃ ψ : ℝ → (N ≃ₘ⟮𝓘(ℝ, 𝕍), 𝓘(ℝ, 𝕍)⟯ N),
      (∀ q, ψ 0 q = q) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝕍)) 𝓘(ℝ, 𝕍) ∞ (fun q : ℝ × N => ψ q.1 q.2)
        (Ioo (-1) (T + 1) ×ˢ univ) ∧
      (∀ t ∈ Ioo (-1) (T + 1), ∀ q, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝕍) (fun s => ψ s q) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (hamFieldAK A f t (ψ t q)))) ∧
      ∃ σ : ℝ → (M ≃ₘ⟮𝓘(ℝ, 𝔼), 𝓘(ℝ, 𝔼)⟯ M), (∀ x, σ 0 x = x) ∧
        ∀ t ∈ Icc 0 T, ∀ x, ψ t (Φ 0 x) = Φ t (σ t x) := by
  obtain ⟨ψ, hψ0, hψsm, -, hψd⟩ := exists_hamIsotopyAK hA hf hT.le
  obtain ⟨σ, hσ0, -, hσd⟩ := exists_sigmaAK hA hT hf hΦ
  refine ⟨ψ, hψ0, hψsm, hψd, σ, hσ0, fun t ht x => ?_⟩
  have hI : ∀ s ∈ Icc 0 T, s ∈ Ioo (-1) (T + 1) := fun s hs => Icc_subset_Ioo_reparam hs
  have key := eqOn_Icc_of_integralCurves (hamFieldAK A f) (contMDiff_hamFieldAK hA hf) (a := 0) (b := T)
    (fun s => ψ s (Φ 0 x)) (fun s => Φ s (σ s x))
    (by show ψ 0 (Φ 0 x) = Φ 0 (σ 0 x); rw [hψ0, hσ0])
    (fun s hs => (hψd s (hI s hs) _).continuousAt.continuousWithinAt)
    (fun s hs => nf_continuousWithinAt_curve hΦ.continuousOn hs (hσd s hs x).continuousAt)
    (fun s hs => (hψd s (hI s ⟨hs.1, hs.2.le⟩) _).hasMFDerivWithinAt)
    (fun s hs => hasMFDerivWithinAt_hamCurve hA hdim hT hf hΦ hfΦ ⟨hs.1, hs.2.le⟩ (hσd s ⟨hs.1, hs.2.le⟩ x))
  exact key ht

/-- info: 'CWFlow.Ham.hamiltonian_isotopy_of_extensionAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hamiltonian_isotopy_of_extensionAK

/-- **The Hamiltonian isotopy carries `Φ₀(M)` to `Φ_t(M)`.** -/
theorem hamiltonian_isotopy_image_of_extensionAK (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hT : 0 < T) (hΦ : IsFlowAK (n := n) A T Φ)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    (hfΦ : ∀ t ∈ Icc 0 T, ∀ x, f t (Φ t x) = potAtAK (n := n) A Φ t x) :
    ∃ ψ : ℝ → (N ≃ₘ⟮𝓘(ℝ, 𝕍), 𝓘(ℝ, 𝕍)⟯ N),
      (∀ q, ψ 0 q = q) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝕍)) 𝓘(ℝ, 𝕍) ∞ (fun q : ℝ × N => ψ q.1 q.2)
        (Ioo (-1) (T + 1) ×ˢ univ) ∧
      (∀ t ∈ Ioo (-1) (T + 1), ∀ q, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝕍) (fun s => ψ s q) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (hamFieldAK A f t (ψ t q)))) ∧
      ∀ t ∈ Icc 0 T, ψ t '' Set.range (Φ 0) = Set.range (Φ t) := by
  obtain ⟨ψ, h0, hsm, hd, σ, hσ0, hψσ⟩ := hamiltonian_isotopy_of_extensionAK hdim hA hT hΦ hf hfΦ
  refine ⟨ψ, h0, hsm, hd, fun t ht => ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨σ t x, (hψσ t ht x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨Φ 0 ((σ t).symm x), ⟨_, rfl⟩, by rw [hψσ t ht, (σ t).apply_symm_apply]⟩

/-- info: 'CWFlow.Ham.hamiltonian_isotopy_image_of_extensionAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hamiltonian_isotopy_image_of_extensionAK

end CWFlow.Ham
