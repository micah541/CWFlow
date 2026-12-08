import CWFlow.Ham.ExtendGlue
import CWFlow.Ham.IsotopyPotSmooth
import CWFlow.Ham.IsotopyMain

/-!
# The flow is a Hamiltonian deformation (tier 4(a), Chen–Warren Lemma 2.2, embedded case)

Blueprint Target `T:opt`(a). Let `Φ` be a flow (`IsFlowAK`) on `[0, T]` of Lagrangian embeddings of a compact `M`
in a compact almost Kähler manifold `N`. There is a smooth `f : ℝ × N → ℝ`, extending the potential
`f_t ∘ Φ_t = div(JH_t)` (`potAtAK`), whose Hamiltonian isotopy `ψ_t` (the flow of `X_{f_t} = J∇f_t`, `hamFieldAK`;
`ι_{X_f} ω = −df` by `hamV_omega`) satisfies `ψ_t(Φ_0(M)) = Φ_t(M)`.

* `exists_extension_of_embedding` (P15a) extends the potential from the compact embedded submanifold
  `{(t, Φ_t x)}` of `ℝ × N`; its smoothness hypothesis is `contDiffOn_potAtAK_chart` (P15c).
* `hamiltonian_isotopy_image_of_extensionAK` (P15c) works for any such extension: `Φ_t ∘ σ_t` and `ψ_t ∘ Φ_0`
  are integral curves of `X_f` with the same initial value (`σ_t` the flow of the tangential part of `X_f` along
  `Φ_t`), so they agree by forward uniqueness (P15d).

Only the extension uses that the `Φ_t` are injective.
-/

open Set
open scoped ContDiff Manifold

namespace CWFlow.Ham

open CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] [CompactSpace N] [T2Space N]

/-- **Chen–Warren Lemma 2.2, embedded case** (blueprint Target `T:opt`(a)): a flow of Lagrangian embeddings of a
compact `M` in a compact almost Kähler `N` moves by a Hamiltonian isotopy: there are a smooth `f` on `ℝ × N` with
`f_t ∘ Φ_t` the potential `div(JH)` of `Φ_t`, and the flow `ψ_t` of its Hamiltonian field `J∇f_t`, a smooth family
of diffeomorphisms of `N` with `ψ_0 = id`, such that `ψ_t(Φ_0(M)) = Φ_t(M)` for `t ∈ [0, T]`. -/
theorem exists_hamiltonian_isotopyAK {A : AKMfd ι N} {T : ℝ} {Φ : ℝ → M → N}
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hT : 0 < T) (hΦ : IsFlowAK (n := n) A T Φ)
    (hinj : ∀ t ∈ Icc 0 T, Function.Injective (Φ t)) :
    ∃ f : ℝ → N → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2) ∧
      (∀ t ∈ Icc 0 T, ∀ x, f t (Φ t x) = potAtAK (n := n) A Φ t x) ∧
      ∃ ψ : ℝ → (N ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ ι), 𝓘(ℝ, EuclideanSpace ℝ ι)⟯ N),
        (∀ q, ψ 0 q = q) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, EuclideanSpace ℝ ι) ∞
          (fun q : ℝ × N => ψ q.1 q.2) (Ioo (-1) (T + 1) ×ˢ univ) ∧
        (∀ t ∈ Ioo (-1) (T + 1), ∀ q, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ ι) (fun s => ψ s q) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (hamFieldAK A f t (ψ t q)))) ∧
        ∀ t ∈ Icc 0 T, ψ t '' range (Φ 0) = range (Φ t) := by
  obtain ⟨f, hf, hfΦ⟩ := exists_extension_of_embedding (n := n) (ι := ι) hT hΦ.continuousOn hΦ.smooth
    (fun t ht α p y hy => ((hΦ.lag t ht).lag α p).inj y hy) hinj
    (contDiffOn_potAtAK_chart hA hT hΦ)
  exact ⟨f, hf, hfΦ, hamiltonian_isotopy_image_of_extensionAK hdim hA hT hΦ hf hfΦ⟩

end CWFlow.Ham

/-- info: 'CWFlow.Ham.exists_hamiltonian_isotopyAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Ham.exists_hamiltonian_isotopyAK
