import CWFlow.AK.MoserAK
import CWFlow.Moser.Transfer

/-!
# Naturality of the Moser step under changes of chart of `M` (tier 2, blueprint Prop. `prop:weinstein`, W5)

Let `τ = transition α β` be a change of chart of `M` and `cotLift τ (y, ξ) = (τ y, ξ ∘ (Dτ y)⁻¹)` its cotangent lift.
Over the overlap:

* `cotLift τ` maps `OAK α` into `OAK β` (`cotLift_mem_OAK`, from `Φ₀_natural` and `cotLift_dil`);
* `σ_α = (cotLift τ)*σ_β` (`sigmaAK_natural`, from `omPull_natural` and `omegaCanVal_cotLift`), hence
  `β_α = (cotLift τ)*β_β` for the radial primitives (`betaAK_natural`, `radialPrim_natural_cotLift`);
* `moserAK_natural`: `ψ_β (cotLift τ q) = cotLift τ (ψ_α q)` along Moser curves staying over the overlap
  (`moserEnd_natural`, mirroring tier 1's `weinsteinMap_natural`), and `PsiAK_natural`: `Ψ_β ∘ cotLift τ = Ψ_α`;
* `exists_moserCurve_overlap`: if `M` is Hausdorff, `q ∈ domAK α` lies over the overlap and `cotLift τ q ∈ domAK β`,
  then the Moser curve from `q` stays over the overlap (`moserCurve_transfer`, as in tier 1's `chartPsi_compat`).
  Hence `moserAK_compat`, `PsiAK_compat`: the chart Weinstein maps are compatible wherever both sides are defined,
  with no assumption on the Moser curves.
-/

open Set Filter Function
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
variable {A : AKMfd ι N} {F : M → N} {S : Spray (EuclideanSpace ℝ ι) N}

theorem mem_overlap_of_mem_natDom {α β : M} {p : 𝔼 × (𝔼 →L[ℝ] ℝ)}
    (hp : p ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β) : p.1 ∈ overlap 𝔼 α β :=
  hp.2

theorem dil_mem_natDom {α β : M} {p : 𝔼 × (𝔼 →L[ℝ] ℝ)}
    (hp : p ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dil s p ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β := by
  have h1 : dil s p ∈ OAK (n := n) A F S α := dil_mem_OAK hp.1 hs
  have hd : (dil s p).1 = p.1 := rfl
  have h2 : dil s p ∈ Prod.fst ⁻¹' overlap 𝔼 α β := by
    rw [Set.mem_preimage, hd]
    exact hp.2
  exact Set.mem_inter h1 h2

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

/-! ### The cotangent lift of a change of chart -/

theorem contDiffOn_cotLift_transition (α β : M) :
    ContDiffOn ℝ ∞ (cotLift (transition 𝔼 α β)) (Prod.fst ⁻¹' overlap 𝔼 α β) := fun p hp => by
  have hp' : p.1 ∈ overlap 𝔼 α β := hp
  obtain ⟨e, he⟩ := exists_equiv_fderiv_transition hp'
  exact (contDiffAt_cotLift (q := p) (cd_contDiffAt_transition hp') he).contDiffWithinAt

theorem exists_equiv_fderiv_cotLift_transition {α β : M} {p : 𝔼 × (𝔼 →L[ℝ] ℝ)}
    (hp : p.1 ∈ overlap 𝔼 α β) :
    ∃ e : (𝔼 × (𝔼 →L[ℝ] ℝ)) ≃L[ℝ] (𝔼 × (𝔼 →L[ℝ] ℝ)),
      (e : (𝔼 × (𝔼 →L[ℝ] ℝ)) →L[ℝ] (𝔼 × (𝔼 →L[ℝ] ℝ))) = fderiv ℝ (cotLift (transition 𝔼 α β)) p := by
  obtain ⟨e, he⟩ := exists_equiv_fderiv_transition hp
  exact exists_equiv_fderiv_cotLift (q := p) (cd_contDiffAt_transition hp) he

theorem lamCan_natural_transition {α β : M} {p : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hp : p.1 ∈ overlap 𝔼 α β) :
    lamCan p = pb1form (cotLift (transition 𝔼 α β)) lamCan p := by
  obtain ⟨e, he⟩ := exists_equiv_fderiv_transition hp
  exact lamCan_natural (q := p) (cd_contDiffAt_transition hp) he

/-! ### Naturality of the domain and of the forms -/

/-- The cotangent lift maps `OAK α` over the overlap into `OAK β`. -/
theorem cotLift_mem_OAK (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) {α β : M}
    {p : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hp : p ∈ OAK (n := n) A F S α) (hpo : p.1 ∈ overlap 𝔼 α β) :
    cotLift (transition 𝔼 α β) p ∈ OAK (n := n) A F S β := fun s hs => by
  have hps : dil s p ∈ dom0 (n := n) A F S α := hp s hs
  have hpso : (dil s p).1 ∈ overlap 𝔼 α β := hpo
  rw [← cotLift_dil]
  exact (Φ₀_natural hA hF hps hpso).1

theorem isOpen_natDom (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α β : M) :
    IsOpen (OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β) :=
  (isOpen_OAK hA hF hS α).inter ((isOpen_overlap (E := 𝔼) α β).preimage continuous_fst)

/-- `σ_α = (cotLift τ)*σ_β` over the overlap. -/
theorem sigmaAK_natural (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α β : M}
    {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hq : q ∈ dom0 (n := n) A F S α) (hqo : q.1 ∈ overlap 𝔼 α β)
    (a b : 𝔼 × (𝔼 →L[ℝ] ℝ)) :
    sigmaAK (n := n) A F S α q ![a, b] =
      sigmaAK (n := n) A F S β (cotLift (transition 𝔼 α β) q)
        ![fderiv ℝ (cotLift (transition 𝔼 α β)) q a, fderiv ℝ (cotLift (transition 𝔼 α β)) q b] := by
  have h1 : omPull (n := n) A F S β (cotLift (transition 𝔼 α β) q)
      ![fderiv ℝ (cotLift (transition 𝔼 α β)) q a, fderiv ℝ (cotLift (transition 𝔼 α β)) q b] =
      omPull (n := n) A F S α q ![a, b] := by
    rw [← pullback2_apply (omPull (n := n) A F S β) (cotLift (transition 𝔼 α β)) q a b,
      omPull_natural hA hF hS hq hqo]
  have h2 : omegaCanVal (fderiv ℝ (cotLift (transition 𝔼 α β)) q a)
      (fderiv ℝ (cotLift (transition 𝔼 α β)) q b) = omegaCanVal a b :=
    omegaCanVal_cotLift (isOpen_overlap (E := 𝔼) α β) (fun _ hy => cd_contDiffAt_transition hy)
      (fun _ hy => exists_equiv_fderiv_transition hy) hqo a b
  rw [sigmaAK_apply, sigmaAK_apply, h1, h2]

/-- `β_α = (cotLift τ)*β_β` for the radial primitives, on `OAK α` over the overlap. -/
theorem betaAK_natural (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α β : M}
    {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hq : q ∈ OAK (n := n) A F S α) (hqo : q.1 ∈ overlap 𝔼 α β) :
    radialPrim (sigmaAK (n := n) A F S α) q =
      pb1form (cotLift (transition 𝔼 α β)) (radialPrim (sigmaAK (n := n) A F S β)) q := by
  have hτ : ∀ y ∈ overlap 𝔼 α β, ContDiffAt ℝ ∞ (transition 𝔼 α β) y :=
    fun _ hy => cd_contDiffAt_transition hy
  have hτinv : ∀ y ∈ overlap 𝔼 α β, ∃ e : 𝔼 ≃L[ℝ] 𝔼, (e : 𝔼 →L[ℝ] 𝔼) = fderiv ℝ (transition 𝔼 α β) y :=
    fun _ hy => exists_equiv_fderiv_transition hy
  have hO₁S : ∀ p ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β, p.1 ∈ overlap 𝔼 α β :=
    fun _ hp => mem_overlap_of_mem_natDom hp
  have hstar₁ : ∀ p ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β, ∀ s ∈ Icc (0 : ℝ) 1,
      dil s p ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β :=
    fun _ hp _ hs => dil_mem_natDom hp hs
  have hstar₂ : ∀ p ∈ OAK (n := n) A F S β, ∀ s ∈ Icc (0 : ℝ) 1, dil s p ∈ OAK (n := n) A F S β :=
    fun _ hp _ hs => dil_mem_OAK hp hs
  have hσ₂ : ContinuousOn (sigmaAK (n := n) A F S β) (OAK (n := n) A F S β) :=
    ((contDiffOn_sigmaAK hA hF hS β).mono OAK_subset).continuousOn
  have hTO : MapsTo (cotLift (transition 𝔼 α β)) (OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β)
      (OAK (n := n) A F S β) :=
    fun _ hp => cotLift_mem_OAK (β := β) hA hF hp.1 (mem_overlap_of_mem_natDom hp)
  have hσT : ∀ p ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β, ∀ a b,
      sigmaAK (n := n) A F S α p ![a, b] =
        sigmaAK (n := n) A F S β (cotLift (transition 𝔼 α β) p)
          ![fderiv ℝ (cotLift (transition 𝔼 α β)) p a, fderiv ℝ (cotLift (transition 𝔼 α β)) p b] :=
    fun _ hp a b => sigmaAK_natural hA hF hS (OAK_subset hp.1) (mem_overlap_of_mem_natDom hp) a b
  have hqN : q ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β := ⟨hq, hqo⟩
  exact radialPrim_natural_cotLift hτ hτinv hO₁S hstar₁ hstar₂ hσ₂ hTO hσT hqN

/-! ### Naturality of the Moser map and of the Weinstein map -/

/-- **Naturality of the Moser map** along Moser curves staying over the overlap (the tier 2 analogue of
`weinsteinMap_natural`): `ψ_β (cotLift τ q) = cotLift τ (ψ_α q)`. -/
theorem moserAK_natural (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α β : M}
    {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} {γ : ℝ → 𝔼 × (𝔼 →L[ℝ] ℝ)}
    (hγ : IsMoserCurve lamCan (radialPrim (sigmaAK (n := n) A F S α)) (OAK (n := n) A F S α) q γ)
    (hγN : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 ∈ overlap 𝔼 α β) :
    moserAK (n := n) A F S β (cotLift (transition 𝔼 α β) q) =
      cotLift (transition 𝔼 α β) (moserAK (n := n) A F S α q) := by
  have hTN : MapsTo (cotLift (transition 𝔼 α β)) (OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β)
      (OAK (n := n) A F S β) :=
    fun _ hp => cotLift_mem_OAK (β := β) hA hF hp.1 (mem_overlap_of_mem_natDom hp)
  have hT : ContDiffOn ℝ ∞ (cotLift (transition 𝔼 α β))
      (OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β) :=
    (contDiffOn_cotLift_transition α β).mono inter_subset_right
  have hTinv : ∀ p ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β,
      ∃ e : (𝔼 × (𝔼 →L[ℝ] ℝ)) ≃L[ℝ] (𝔼 × (𝔼 →L[ℝ] ℝ)),
        (e : (𝔼 × (𝔼 →L[ℝ] ℝ)) →L[ℝ] (𝔼 × (𝔼 →L[ℝ] ℝ))) = fderiv ℝ (cotLift (transition 𝔼 α β)) p :=
    fun _ hp => exists_equiv_fderiv_cotLift_transition (mem_overlap_of_mem_natDom hp)
  have hlamT : ∀ p ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β,
      lamCan p = pb1form (cotLift (transition 𝔼 α β)) lamCan p :=
    fun _ hp => lamCan_natural_transition (mem_overlap_of_mem_natDom hp)
  have hβT : ∀ p ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β,
      radialPrim (sigmaAK (n := n) A F S α) p =
        pb1form (cotLift (transition 𝔼 α β)) (radialPrim (sigmaAK (n := n) A F S β)) p :=
    fun _ hp => betaAK_natural hA hF hS hp.1 (mem_overlap_of_mem_natDom hp)
  have hγN' : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β := by
    intro t ht
    have h1 : γ t ∈ OAK (n := n) A F S α := hγ.mem ht
    have h2 : (γ t).1 ∈ overlap 𝔼 α β := hγN t ht
    exact ⟨h1, h2⟩
  have h := moserEnd_natural (isOpen_OAK hA hF hS β) contDiff_lamCan.contDiffOn
    (contDiffOn_betaAK hA hF hS β) (isOpen_natDom hA hF hS α β) hTN hT hTinv hlamT hβT
    (isOpen_OAK hA hF hS α) contDiff_lamCan.contDiffOn (contDiffOn_betaAK hA hF hS α) hγ hγN'
  exact h

/-- The end point of a Moser curve staying over the overlap lies over the overlap. -/
theorem moserAK_mem_overlap (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α β : M}
    {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} {γ : ℝ → 𝔼 × (𝔼 →L[ℝ] ℝ)}
    (hγ : IsMoserCurve lamCan (radialPrim (sigmaAK (n := n) A F S α)) (OAK (n := n) A F S α) q γ)
    (hγN : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 ∈ overlap 𝔼 α β) :
    (moserAK (n := n) A F S α q).1 ∈ overlap 𝔼 α β := by
  rw [moserAK_eq hA hF hS hγ]
  exact hγN 1 ⟨zero_le_one, le_rfl⟩

/-- **Naturality of the Weinstein map**: `Ψ_β (cotLift τ q) = Ψ_α q` along Moser curves staying over the
overlap. -/
theorem PsiAK_natural (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α β : M}
    {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} {γ : ℝ → 𝔼 × (𝔼 →L[ℝ] ℝ)}
    (hγ : IsMoserCurve lamCan (radialPrim (sigmaAK (n := n) A F S α)) (OAK (n := n) A F S α) q γ)
    (hγN : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 ∈ overlap 𝔼 α β) :
    PsiAK (n := n) A F S β (cotLift (transition 𝔼 α β) q) = PsiAK (n := n) A F S α q := by
  have hm := moserAK_natural hA hF hS hγ hγN
  have h1 : (moserAK (n := n) A F S α q).1 ∈ overlap 𝔼 α β := moserAK_mem_overlap hA hF hS hγ hγN
  have hqd : q ∈ domAK (n := n) A F S α := ⟨γ, hγ⟩
  have h2 : moserAK (n := n) A F S α q ∈ dom0 (n := n) A F S α := moserAK_mem_dom0 hA hF hS hqd
  show Φ₀ (n := n) A F S β (moserAK (n := n) A F S β (cotLift (transition 𝔼 α β) q)) =
    Φ₀ (n := n) A F S α (moserAK (n := n) A F S α q)
  rw [hm, (Φ₀_natural hA hF h2 h1).2]

/-! ### Compatibility without assumptions on the Moser curves (Hausdorff `M`) -/

/-- If `M` is Hausdorff, `q ∈ domAK α` lies over the overlap and `cotLift τ q ∈ domAK β`, then the Moser curve
from `q` stays over the overlap (the argument of tier 1's `chartPsi_compat`, via `moserCurve_transfer`). -/
theorem exists_moserCurve_overlap [T2Space M] (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    (hS : S.IsSpray) {α β : M} {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hq : q ∈ domAK (n := n) A F S α)
    (hqo : q.1 ∈ overlap 𝔼 α β) (hq' : cotLift (transition 𝔼 α β) q ∈ domAK (n := n) A F S β) :
    ∃ γ : ℝ → 𝔼 × (𝔼 →L[ℝ] ℝ),
      IsMoserCurve lamCan (radialPrim (sigmaAK (n := n) A F S α)) (OAK (n := n) A F S α) q γ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 ∈ overlap 𝔼 α β := by
  obtain ⟨γ₁, h₁⟩ := hq
  obtain ⟨γ₂, h₂⟩ := hq'
  have hq0 : q ∈ OAK (n := n) A F S α := by
    have h := h₁.mem (t := 0) ⟨le_rfl, zero_le_one⟩
    rwa [h₁.start] at h
  have hqN : q ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β := ⟨hq0, hqo⟩
  have hTN : MapsTo (cotLift (transition 𝔼 α β)) (OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β)
      (OAK (n := n) A F S β) :=
    fun _ hp => cotLift_mem_OAK (β := β) hA hF hp.1 (mem_overlap_of_mem_natDom hp)
  have hT : ContDiffOn ℝ ∞ (cotLift (transition 𝔼 α β))
      (OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β) :=
    (contDiffOn_cotLift_transition α β).mono inter_subset_right
  have hTinv : ∀ p ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β,
      ∃ e : (𝔼 × (𝔼 →L[ℝ] ℝ)) ≃L[ℝ] (𝔼 × (𝔼 →L[ℝ] ℝ)),
        (e : (𝔼 × (𝔼 →L[ℝ] ℝ)) →L[ℝ] (𝔼 × (𝔼 →L[ℝ] ℝ))) = fderiv ℝ (cotLift (transition 𝔼 α β)) p :=
    fun _ hp => exists_equiv_fderiv_cotLift_transition (mem_overlap_of_mem_natDom hp)
  have hlamT : ∀ p ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β,
      lamCan p = pb1form (cotLift (transition 𝔼 α β)) lamCan p :=
    fun _ hp => lamCan_natural_transition (mem_overlap_of_mem_natDom hp)
  have hβT : ∀ p ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β,
      radialPrim (sigmaAK (n := n) A F S α) p =
        pb1form (cotLift (transition 𝔼 α β)) (radialPrim (sigmaAK (n := n) A F S β)) p :=
    fun _ hp => betaAK_natural hA hF hS hp.1 (mem_overlap_of_mem_natDom hp)
  -- the closure condition, from the Hausdorff property
  have hcl : ∀ t ∈ Ioc (0 : ℝ) 1, (∀ r ∈ Ico (0 : ℝ) t,
      γ₁ r ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β ∧
        γ₂ r = cotLift (transition 𝔼 α β) (γ₁ r)) →
      γ₁ t ∈ OAK (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β := by
    intro t ht hbefore
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have h1O : γ₁ t ∈ OAK (n := n) A F S α := h₁.mem htI
    have h1t : (γ₁ t).1 ∈ (chart 𝔼 α).target := (OAK_subset h1O).1
    have h2t : (γ₂ t).1 ∈ (chart 𝔼 β).target := (OAK_subset (h₂.mem htI)).1
    have : (𝓝[Ico 0 t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ico ht.1.ne]; exact right_mem_Icc.2 ht.1.le)
    have hsub : Ico (0 : ℝ) t ⊆ Icc 0 1 := fun r hr => ⟨hr.1, hr.2.le.trans ht.2⟩
    have hx₁ : ContinuousOn (fun r => (γ₁ r).1) (Icc 0 1) :=
      continuous_fst.comp_continuousOn h₁.continuousOn
    have hx₂ : ContinuousOn (fun r => (γ₂ r).1) (Icc 0 1) :=
      continuous_fst.comp_continuousOn h₂.continuousOn
    have hm₁ : MapsTo (fun r => (γ₁ r).1) (Icc 0 1) (chart 𝔼 α).target := fun r hr =>
      (OAK_subset (h₁.mem hr)).1
    have hm₂ : MapsTo (fun r => (γ₂ r).1) (Icc 0 1) (chart 𝔼 β).target := fun r hr =>
      (OAK_subset (h₂.mem hr)).1
    have hlim₁ : Tendsto (fun r => (chart 𝔼 α).symm (γ₁ r).1) (𝓝[Ico 0 t] t)
        (𝓝 ((chart 𝔼 α).symm (γ₁ t).1)) :=
      ((ContinuousWithinAt.comp (f := fun r => (γ₁ r).1) (x := t)
        (continuousOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) α _ h1t) (hx₁ t htI) hm₁).mono
        hsub).tendsto
    have hlim₂ : Tendsto (fun r => (chart 𝔼 β).symm (γ₂ r).1) (𝓝[Ico 0 t] t)
        (𝓝 ((chart 𝔼 β).symm (γ₂ t).1)) :=
      ((ContinuousWithinAt.comp (f := fun r => (γ₂ r).1) (x := t)
        (continuousOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) β _ h2t) (hx₂ t htI) hm₂).mono
        hsub).tendsto
    have heq : (chart 𝔼 α).symm (γ₁ t).1 = (chart 𝔼 β).symm (γ₂ t).1 := by
      refine tendsto_nhds_unique_of_eventuallyEq hlim₁ hlim₂
        (eventually_nhdsWithin_of_forall fun r hr => ?_)
      obtain ⟨hrN, hr2⟩ := hbefore r hr
      have hro : (γ₁ r).1 ∈ overlap 𝔼 α β := mem_overlap_of_mem_natDom hrN
      have hsrc : (chart 𝔼 α).symm (γ₁ r).1 ∈ (chart 𝔼 β).source := hro.2
      have hval : (chart 𝔼 β).symm (γ₂ r).1 = (chart 𝔼 α).symm (γ₁ r).1 := by
        rw [hr2, cotLift_fst, transition, Function.comp_apply, (chart 𝔼 β).left_inv hsrc]
      exact hval.symm
    have hov : (γ₁ t).1 ∈ overlap 𝔼 α β := by
      refine ⟨h1t, ?_⟩
      simp only [mem_preimage]
      rw [heq]
      exact (chart 𝔼 β).map_target h2t
    exact ⟨h1O, hov⟩
  have htr := moserCurve_transfer (isOpen_OAK hA hF hS β) contDiff_lamCan.contDiffOn
    (contDiffOn_betaAK hA hF hS β) (isOpen_natDom hA hF hS α β) hTN hT hTinv hlamT hβT hqN h₁ h₂ hcl
  exact ⟨γ₁, h₁, fun t ht => mem_overlap_of_mem_natDom (htr t ht).1⟩

/-- **Compatibility of the Moser maps** (Hausdorff `M`): wherever both sides are defined over the overlap,
`ψ_β (cotLift τ q) = cotLift τ (ψ_α q)`, and `ψ_α q` lies over the overlap. -/
theorem moserAK_compat [T2Space M] (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray)
    {α β : M} {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hq : q ∈ domAK (n := n) A F S α) (hqo : q.1 ∈ overlap 𝔼 α β)
    (hq' : cotLift (transition 𝔼 α β) q ∈ domAK (n := n) A F S β) :
    (moserAK (n := n) A F S α q).1 ∈ overlap 𝔼 α β ∧
      moserAK (n := n) A F S β (cotLift (transition 𝔼 α β) q) =
        cotLift (transition 𝔼 α β) (moserAK (n := n) A F S α q) := by
  obtain ⟨γ, hγ, hγN⟩ := exists_moserCurve_overlap hA hF hS hq hqo hq'
  exact ⟨moserAK_mem_overlap hA hF hS hγ hγN, moserAK_natural hA hF hS hγ hγN⟩

/-- **Compatibility of the Weinstein maps** (Hausdorff `M`): `Ψ_β ∘ cotLift τ = Ψ_α` wherever both sides are
defined over the overlap. -/
theorem PsiAK_compat [T2Space M] (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray)
    {α β : M} {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hq : q ∈ domAK (n := n) A F S α) (hqo : q.1 ∈ overlap 𝔼 α β)
    (hq' : cotLift (transition 𝔼 α β) q ∈ domAK (n := n) A F S β) :
    PsiAK (n := n) A F S β (cotLift (transition 𝔼 α β) q) = PsiAK (n := n) A F S α q := by
  obtain ⟨γ, hγ, hγN⟩ := exists_moserCurve_overlap hA hF hS hq hqo hq'
  exact PsiAK_natural hA hF hS hγ hγN

/-- info: 'CWFlow.AK.betaAK_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms betaAK_natural

/-- info: 'CWFlow.AK.moserAK_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms moserAK_natural

/-- info: 'CWFlow.AK.PsiAK_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PsiAK_natural

/-- info: 'CWFlow.AK.moserAK_compat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms moserAK_compat

/-- info: 'CWFlow.AK.PsiAK_compat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PsiAK_compat

end CWFlow.AK
