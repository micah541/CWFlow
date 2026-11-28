import CWFlow.AK.PullForm
import CWFlow.Weinstein.Radial

/-!
# The Moser step on the cotangent charts (tier 2, blueprint Prop. `prop:weinstein`, W5)

Setting of `AK/PullForm.lean`: `M` is charted on `𝔼 = EuclideanSpace ℝ (Fin n)`, `N` on `𝕍 = EuclideanSpace ℝ ι`,
`A` almost Kähler data in the charts of `N` (`IsAKMfd`), `F` a Lagrangian immersion (`IsLagImmAK`), `S` a spray.
On the cotangent chart of `α` we have the first guess `Φ₀ α` on `dom0 α` and the closed form `omPull α = Φ₀*ω`,
equal to `−ω_can` on the zero section (`neg_omPull_zero`, Weinstein convention `omegaCanVal`).

The Moser step is run on `𝔼 × 𝔼*` itself (target `V = 𝔼 × 𝔼*`, first guess `id`, target form `Ω = −omPull α`):

* `omCanForm = dλ_can` (a constant 2-form, `omCanForm_apply`: `omCanForm ![a, b] = omegaCanVal a b`), natural under
  cotangent lifts (`omegaCanVal_cotLift`, `pullback2_omCanForm_cotLift`);
* `sigmaAK α = −omPull α − ω_can`: smooth and closed on `dom0 α` (`contDiffOn_sigmaAK`, `extDeriv_sigmaAK`);
* `OAK α = starPart (dom0 α)` (open, fibrewise star-shaped, contains the zero section over the chart);
* `isLocalWeinstein_AK`: `moserAK α = weinsteinMap id (radialPrim (sigmaAK α)) (OAK α)` is a local Weinstein map
  for `−omPull α` on `domAK α`, which contains the zero section over the chart target;
* `PsiAK α = Φ₀ α ∘ moserAK α`, the Weinstein map into `N`: `PsiAK_zero` (it extends `F`), `moserAK_mem_OAK`,
  `contDiffOn_PsiAK` (smooth in the charts of `N`), and `pullback2_omPull_moserAK` (`moserAK*(Φ₀*ω) = ω_can`, blueprint
  convention `ω_can(a, b) = b₂ a₁ − a₂ b₁`).

Naturality under changes of chart of `M` is in `AK/MoserAKNatural.lean`.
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

/-! ### Generalities: constant forms, the identity pullback, the canonical form -/

section General

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A constant form is closed. -/
theorem extDeriv_const_form {k : ℕ} (c : W [⋀^Fin k]→L[ℝ] ℝ) (x : W) :
    extDeriv (fun _ : W => c) x = 0 := by
  first
    | rw [show extDeriv (fun _ : W => c) x =
          ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ W ℝ (fderiv ℝ (fun _ : W => c) x) from rfl,
        fderiv_const_apply, map_zero]
    | (ext v; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply])

/-- The pullback by the identity. -/
theorem pullback2_id (Ω : W → W [⋀^Fin 2]→L[ℝ] ℝ) (q : W) : pullback2 Ω id q = Ω q := by
  ext v
  rw [pullback2, fderiv_id, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  first
    | rfl
    | simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical symplectic form `ω_can = dλ_can` on `E × E*` (constant, since `λ_can` is linear), in the
convention of `Weinstein/Interface.lean`: `ω_can(a, b) = a₂ b₁ − b₂ a₁` (`omCanForm_apply`). -/
def omCanForm : (E × (E →L[ℝ] ℝ)) [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv (toAlt1 (lamCan (E := E))) 0

theorem omCanForm_apply (a b : E × (E →L[ℝ] ℝ)) : omCanForm (E := E) ![a, b] = omegaCanVal a b :=
  extDeriv_lamCan 0 a b

variable [FiniteDimensional ℝ E]

/-- **`ω_can` is natural under cotangent lifts** (from `λ_can = (cotLift τ)*λ_can` near `q`, by `d T* = T* d`). -/
theorem omegaCanVal_cotLift {τ : E → E} {S : Set E} (hS : IsOpen S) (hτ : ∀ y ∈ S, ContDiffAt ℝ ∞ τ y)
    (hτinv : ∀ y ∈ S, ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = fderiv ℝ τ y) {q : E × (E →L[ℝ] ℝ)}
    (hq : q.1 ∈ S) (a b : E × (E →L[ℝ] ℝ)) :
    omegaCanVal (fderiv ℝ (cotLift τ) q a) (fderiv ℝ (cotLift τ) q b) = omegaCanVal a b := by
  have hN : ∀ᶠ p in 𝓝 q, p.1 ∈ S := continuous_fst.continuousAt.preimage_mem_nhds (hS.mem_nhds hq)
  have hev : (lamCan (E := E)) =ᶠ[𝓝 q] pb1form (cotLift τ) lamCan := by
    filter_upwards [hN] with p hp
    obtain ⟨e, he⟩ := hτinv p.1 hp
    exact lamCan_natural (hτ p.1 hp) he
  obtain ⟨e, he⟩ := hτinv q.1 hq
  have hT2 : ContDiffAt ℝ 2 (cotLift τ) q :=
    (contDiffAt_cotLift (hτ q.1 hq) he).of_le (WithTop.coe_le_coe.2 le_top)
  have hl : DifferentiableAt ℝ (lamCan (E := E)) (cotLift τ q) :=
    contDiff_lamCan.differentiable (by simp) _
  have hfd : fderiv ℝ (lamCan (E := E)) q = fderiv ℝ (pb1form (cotLift τ) lamCan) q := hev.fderiv_eq
  calc omegaCanVal (fderiv ℝ (cotLift τ) q a) (fderiv ℝ (cotLift τ) q b)
      = dOne lamCan (cotLift τ q) (fderiv ℝ (cotLift τ) q a) (fderiv ℝ (cotLift τ) q b) :=
        (dOne_lamCan _ _ _).symm
    _ = dOne (pb1form (cotLift τ) lamCan) q a b := (dOne_pb1form (T := cotLift τ) hl hT2 a b).symm
    _ = dOne lamCan q a b := by
        simp only [dOne]
        rw [hfd]
    _ = omegaCanVal a b := dOne_lamCan q a b

/-- The same as a statement about the constant form: `(cotLift τ)*ω_can = ω_can` over `S`. -/
theorem pullback2_omCanForm_cotLift {τ : E → E} {S : Set E} (hS : IsOpen S)
    (hτ : ∀ y ∈ S, ContDiffAt ℝ ∞ τ y)
    (hτinv : ∀ y ∈ S, ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = fderiv ℝ τ y) {q : E × (E →L[ℝ] ℝ)}
    (hq : q.1 ∈ S) :
    pullback2 (fun _ => omCanForm (E := E)) (cotLift τ) q = omCanForm (E := E) := by
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv, pullback2_apply, omCanForm_apply, omCanForm_apply, omegaCanVal_cotLift hS hτ hτinv hq]

end General

/-! ### The form `σ_α`, the star-shaped domain, and the Moser map -/

section Maps

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

/-- `σ_α = Φ₀*Ω − ω_can` for `Ω = −Φ₀α*ω` on `V = 𝔼 × 𝔼*` with first guess `id`: `σ_α = −omPull α − ω_can`. -/
def sigmaAK (A : AKMfd ι N) (F : M → N) (S : Spray (EuclideanSpace ℝ ι) N) (α : M)
    (q : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :
    (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) [⋀^Fin 2]→L[ℝ] ℝ :=
  -(omPull (n := n) A F S α q) - omCanForm (E := EuclideanSpace ℝ (Fin n))

/-- The fibrewise star-shaped domain of the Moser step: the points whose whole fibre segment lies in `dom0 α`. -/
def OAK (A : AKMfd ι N) (F : M → N) (S : Spray (EuclideanSpace ℝ ι) N) (α : M) :
    Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :=
  starPart (dom0 (n := n) A F S α)

/-- The domain of the Moser map: starting points of Moser curves for `(λ_can, radialPrim σ_α)` in `OAK α`. -/
def domAK (A : AKMfd ι N) (F : M → N) (S : Spray (EuclideanSpace ℝ ι) N) (α : M) :
    Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :=
  moserDom lamCan (radialPrim (sigmaAK (n := n) A F S α)) (OAK (n := n) A F S α)

/-- The Moser map `ψ_α : domAK α → OAK α` on the cotangent chart (`ψ_α*(Φ₀*ω) = ω_can`). -/
def moserAK (A : AKMfd ι N) (F : M → N) (S : Spray (EuclideanSpace ℝ ι) N) (α : M) :
    EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →
      EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  weinsteinMap id (radialPrim (sigmaAK (n := n) A F S α)) (OAK (n := n) A F S α)

/-- **The Weinstein map of the chart `α`**, `Ψ_α = Φ₀α ∘ ψ_α : domAK α → N`. -/
def PsiAK (A : AKMfd ι N) (F : M → N) (S : Spray (EuclideanSpace ℝ ι) N) (α : M) :
    EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) → N :=
  Φ₀ (n := n) A F S α ∘ moserAK (n := n) A F S α

variable {A : AKMfd ι N} {F : M → N} {S : Spray (EuclideanSpace ℝ ι) N}

theorem sigmaAK_apply (α : M) (q a b : 𝔼 × (𝔼 →L[ℝ] ℝ)) :
    sigmaAK (n := n) A F S α q ![a, b] = -(omPull (n := n) A F S α q ![a, b]) - omegaCanVal a b := by
  rw [sigmaAK, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply, omCanForm_apply]

theorem sigmaAK_eq (α : M) :
    sigmaAK (n := n) A F S α =
      (-1 : ℝ) • (omPull (n := n) A F S α + fun _ => omCanForm (E := EuclideanSpace ℝ (Fin n))) := by
  funext q
  ext v
  show (-(omPull (n := n) A F S α q) - omCanForm (E := EuclideanSpace ℝ (Fin n))) v =
    ((-1 : ℝ) • (omPull (n := n) A F S α q + omCanForm (E := EuclideanSpace ℝ (Fin n)))) v
  rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul]
  ring

theorem OAK_subset {α : M} : OAK (n := n) A F S α ⊆ dom0 (n := n) A F S α := starPart_subset

theorem dil_mem_OAK {α : M} {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hq : q ∈ OAK (n := n) A F S α) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : dil s q ∈ OAK (n := n) A F S α :=
  dil_mem_starPart hq hs

theorem zero_mem_OAK (hS : S.IsSpray) {α : M} {y : 𝔼} (hy : y ∈ (chart 𝔼 α).target) :
    (y, (0 : 𝔼 →L[ℝ] ℝ)) ∈ OAK (n := n) A F S α :=
  zero_mem_starPart (zero_mem_dom0 (A := A) (F := F) hS hy)

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]

theorem isOpen_OAK (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) :
    IsOpen (OAK (n := n) A F S α) :=
  isOpen_starPart (isOpen_dom0 hA hF hS α)

theorem contDiffOn_sigmaAK (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) :
    ContDiffOn ℝ ∞ (sigmaAK (n := n) A F S α) (dom0 (n := n) A F S α) := by
  have h : ContDiffOn ℝ ∞
      (fun q => -(omPull (n := n) A F S α q) - omCanForm (E := EuclideanSpace ℝ (Fin n)))
      (dom0 (n := n) A F S α) :=
    (contDiffOn_omPull hA hF hS α).neg.sub contDiffOn_const
  exact h

/-- `σ_α` is closed on `dom0 α`. -/
theorem extDeriv_sigmaAK (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) :
    ∀ q ∈ dom0 (n := n) A F S α, extDeriv (sigmaAK (n := n) A F S α) q = 0 := by
  intro q hq
  have hd : DifferentiableAt ℝ (omPull (n := n) A F S α) q :=
    ((contDiffOn_omPull hA hF hS α).contDiffAt ((isOpen_dom0 hA hF hS α).mem_nhds hq)).differentiableAt
      (by simp)
  rw [sigmaAK_eq, extDeriv_smul,
    extDeriv_add hd (differentiableAt_const (omCanForm (E := EuclideanSpace ℝ (Fin n)))),
    extDeriv_omPull hA hF hS α q hq, extDeriv_const_form, add_zero, smul_zero]

/-- The radial primitive `β_α = radialPrim σ_α` is smooth on `OAK α`. -/
theorem contDiffOn_betaAK (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) :
    ContDiffOn ℝ ∞ (radialPrim (sigmaAK (n := n) A F S α)) (OAK (n := n) A F S α) :=
  contDiffOn_radialPrim (isOpen_OAK hA hF hS α) (fun _ hq _ hs => dil_mem_OAK hq hs)
    ((contDiffOn_sigmaAK hA hF hS α).mono OAK_subset)

/-- **The Moser step on the cotangent chart `α`** (blueprint Prop. `prop:weinstein`): `ψ_α = moserAK α` is a
local Weinstein map for `−Φ₀α*ω` (i.e. `ψ_α*(−Φ₀α*ω) = omegaCanVal`) extending the zero section, on the open set
`domAK α`, which contains the zero section over the chart target. -/
theorem isLocalWeinstein_AK (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) :
    IsLocalWeinstein (fun q => -(omPull (n := n) A F S α q)) (fun x : 𝔼 => (x, (0 : 𝔼 →L[ℝ] ℝ)))
        (domAK (n := n) A F S α) (moserAK (n := n) A F S α) ∧
      ∀ y ∈ (chart 𝔼 α).target, (y, (0 : 𝔼 →L[ℝ] ℝ)) ∈ domAK (n := n) A F S α := by
  have hO : IsOpen (OAK (n := n) A F S α) := isOpen_OAK hA hF hS α
  have hstar : ∀ q ∈ OAK (n := n) A F S α, ∀ s ∈ Icc (0 : ℝ) 1, dil s q ∈ OAK (n := n) A F S α :=
    fun _ hq _ hs => dil_mem_OAK hq hs
  have hΦ : ContDiffOn ℝ ∞ (id : 𝔼 × (𝔼 →L[ℝ] ℝ) → 𝔼 × (𝔼 →L[ℝ] ℝ)) (OAK (n := n) A F S α) :=
    contDiffOn_id
  have hΦF : ∀ x : 𝔼, (x, (0 : 𝔼 →L[ℝ] ℝ)) ∈ OAK (n := n) A F S α →
      (id : 𝔼 × (𝔼 →L[ℝ] ℝ) → 𝔼 × (𝔼 →L[ℝ] ℝ)) (x, 0) = (fun x : 𝔼 => (x, (0 : 𝔼 →L[ℝ] ℝ))) x :=
    fun _ _ => rfl
  have hσ : ContDiffOn ℝ ∞ (sigmaAK (n := n) A F S α) (OAK (n := n) A F S α) :=
    (contDiffOn_sigmaAK hA hF hS α).mono OAK_subset
  have hcl : ∀ q ∈ OAK (n := n) A F S α, extDeriv (sigmaAK (n := n) A F S α) q = 0 :=
    fun q hq => extDeriv_sigmaAK hA hF hS α q (OAK_subset hq)
  have hσdef : ∀ q ∈ OAK (n := n) A F S α, ∀ a b, sigmaAK (n := n) A F S α q ![a, b] =
      pullback2 (fun q => -(omPull (n := n) A F S α q)) id q ![a, b] - omegaCanVal a b := by
    intro q _ a b
    rw [sigmaAK_apply, pullback2_id, ContinuousAlternatingMap.neg_apply]
  have hsymp : ∀ x : 𝔼, (x, (0 : 𝔼 →L[ℝ] ℝ)) ∈ OAK (n := n) A F S α → ∀ a b,
      pullback2 (fun q => -(omPull (n := n) A F S α q)) id (x, 0) ![a, b] = omegaCanVal a b := by
    intro x hx a b
    have hx' : x ∈ (chart 𝔼 α).target := (OAK_subset hx).1
    rw [pullback2_id, ContinuousAlternatingMap.neg_apply]
    exact neg_omPull_zero hA hF hS hx' a b
  have h := isLocalWeinstein_weinsteinMap_radial hO hstar hΦ hΦF hσ hcl hσdef hsymp
  exact ⟨h.1, fun y hy => h.2 y (zero_mem_OAK hS hy)⟩

theorem isOpen_domAK (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) :
    IsOpen (domAK (n := n) A F S α) :=
  (isLocalWeinstein_AK hA hF hS α).1.isOpen

theorem zero_mem_domAK (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M} {y : 𝔼}
    (hy : y ∈ (chart 𝔼 α).target) : (y, (0 : 𝔼 →L[ℝ] ℝ)) ∈ domAK (n := n) A F S α :=
  (isLocalWeinstein_AK hA hF hS α).2 y hy

theorem contDiffOn_moserAK (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) :
    ContDiffOn ℝ ∞ (moserAK (n := n) A F S α) (domAK (n := n) A F S α) :=
  (isLocalWeinstein_AK hA hF hS α).1.contDiffOn

/-- The Moser map is the identity on the zero section. -/
theorem moserAK_zero (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M} {y : 𝔼}
    (hy : y ∈ (chart 𝔼 α).target) :
    moserAK (n := n) A F S α (y, 0) = (y, 0) :=
  (isLocalWeinstein_AK hA hF hS α).1.zero_section y (zero_mem_domAK hA hF hS hy)

/-- The Moser map takes values in `OAK α ⊆ dom0 α`, where the first guess is defined. -/
theorem moserAK_mem_OAK (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M}
    {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hq : q ∈ domAK (n := n) A F S α) :
    moserAK (n := n) A F S α q ∈ OAK (n := n) A F S α :=
  moserEnd_mem (isOpen_OAK hA hF hS α) contDiff_lamCan.contDiffOn (contDiffOn_betaAK hA hF hS α) hq

theorem moserAK_mem_dom0 (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M}
    {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hq : q ∈ domAK (n := n) A F S α) :
    moserAK (n := n) A F S α q ∈ dom0 (n := n) A F S α :=
  OAK_subset (moserAK_mem_OAK hA hF hS hq)

/-- The Moser map is the end point of the Moser curve. -/
theorem moserAK_eq (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M}
    {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} {γ : ℝ → 𝔼 × (𝔼 →L[ℝ] ℝ)}
    (hγ : IsMoserCurve lamCan (radialPrim (sigmaAK (n := n) A F S α)) (OAK (n := n) A F S α) q γ) :
    moserAK (n := n) A F S α q = γ 1 :=
  moserEnd_eq (isOpen_OAK hA hF hS α) contDiff_lamCan.contDiffOn (contDiffOn_betaAK hA hF hS α) hγ

/-- **`ψ_α*(Φ₀α*ω) = ω_can`** in the blueprint convention `ω_can(a, b) = b₂ a₁ − a₂ b₁`. -/
theorem pullback2_omPull_moserAK (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray)
    {α : M} {w : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hw : w ∈ domAK (n := n) A F S α) (a b : 𝔼 × (𝔼 →L[ℝ] ℝ)) :
    pullback2 (omPull (n := n) A F S α) (moserAK (n := n) A F S α) w ![a, b] = b.2 a.1 - a.2 b.1 := by
  have h := (isLocalWeinstein_AK hA hF hS α).1.symplectic w hw a b
  simp only [pullback2_apply, ContinuousAlternatingMap.neg_apply, omegaCanVal] at h
  rw [pullback2_apply]
  linarith

/-- (a) The Weinstein map extends `F` on the zero section. -/
theorem PsiAK_zero (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M} {y : 𝔼}
    (hy : y ∈ (chart 𝔼 α).target) :
    PsiAK (n := n) A F S α (y, 0) = F ((chart 𝔼 α).symm y) := by
  show Φ₀ (n := n) A F S α (moserAK (n := n) A F S α (y, 0)) = F ((chart 𝔼 α).symm y)
  rw [moserAK_zero hA hF hS hy, Φ₀_zero hS α y]

/-- (b) The Weinstein map is smooth in every chart of `N`. -/
theorem contDiffOn_PsiAK (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) (p : N) :
    ContDiffOn ℝ ∞ (chart 𝕍 p ∘ PsiAK (n := n) A F S α)
      {w | w ∈ domAK (n := n) A F S α ∧ PsiAK (n := n) A F S α w ∈ (chart 𝕍 p).source} := by
  have h1 : ContDiffOn ℝ ∞ (moserAK (n := n) A F S α)
      {w | w ∈ domAK (n := n) A F S α ∧ PsiAK (n := n) A F S α w ∈ (chart 𝕍 p).source} :=
    (contDiffOn_moserAK hA hF hS α).mono fun _ hw => hw.1
  have hmaps : MapsTo (moserAK (n := n) A F S α)
      {w | w ∈ domAK (n := n) A F S α ∧ PsiAK (n := n) A F S α w ∈ (chart 𝕍 p).source}
      {q | q ∈ dom0 (n := n) A F S α ∧ Φ₀ (n := n) A F S α q ∈ (chart 𝕍 p).source} :=
    fun _ hw => ⟨moserAK_mem_dom0 hA hF hS hw.1, hw.2⟩
  exact (contDiffOn_Φ₀ hA hF hS α p).comp h1 hmaps

end Maps

/-- info: 'CWFlow.AK.omegaCanVal_cotLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms omegaCanVal_cotLift

/-- info: 'CWFlow.AK.extDeriv_sigmaAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extDeriv_sigmaAK

/-- info: 'CWFlow.AK.isLocalWeinstein_AK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isLocalWeinstein_AK

/-- info: 'CWFlow.AK.pullback2_omPull_moserAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pullback2_omPull_moserAK

/-- info: 'CWFlow.AK.PsiAK_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PsiAK_zero

end CWFlow.AK
