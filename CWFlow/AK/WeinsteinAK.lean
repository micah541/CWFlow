import CWFlow.AK.WeinsteinAKData
import CWFlow.AK.MoserAKNatural

/-!
# The Weinstein step for an almost Kähler target (tier 2, blueprint Prop. `prop:weinstein`, W6)

Setting of `AK/MoserAK.lean`: `M` is charted on `𝔼 = EuclideanSpace ℝ (Fin n)`, `N` on `𝕍 = EuclideanSpace ℝ ι`, `A`
almost Kähler data in the charts of `N` (`IsAKMfd`), `F` a Lagrangian immersion (`IsLagImmAK`), `S` a spray on `N`.
The chart Weinstein maps `PsiAK α = Φ₀ α ∘ moserAK α : domAK α → N` (on `𝔼 × 𝔼*`) satisfy
`moserAK*(Φ₀*ω) = ω_can` (`pullback2_omPull_moserAK`) and are compatible under cotangent lifts (`PsiAK_compat`).
Read on `𝕎 = ℝⁿ × ℝⁿ` through `fromW`:

* `domW α = fromW ⁻¹' domAK α`, `PsiW α = PsiAK α ∘ fromW` (the maps `Ψ α` of `IsWeinsteinFamily`);
* `dataW α`: at `w`, the pullback `pullData (A.d p) (chart p ∘ PsiW α)` computed in the chart of `N` at
  `p = PsiW α w` (`cotDarbouxAK A F S` collects `domW`, `dataW`).

Main results:
* `pullback2_PsiW`, `om_pullData_PsiW`: `(chart r ∘ Ψ_α)*ω = ω_can` (`omCanW`) in every chart `r` of `N`;
  hence (`jacW_inv_PsiW`, using `#ι = 2n`) the Jacobian of `chart r ∘ Ψ_α` is invertible;
* `pbAt_dataW`, `isPullback_dataW`: `dataW α` is the pullback of `A.d r` by `chart r ∘ Ψ_α` in every chart `r`
  (chart independence from `IsAKMfd.compat`, `pbAt_change_chart`);
* `isDarboux_dataW`, `compat_dataW`, `isCotDarboux_AK`: the data are Darboux data on the cotangent charts;
* `isWeinsteinFamily_PsiW` and **`exists_weinstein_AK`**: `∃ D Ψ, IsCotDarboux D ∧ IsWeinsteinFamily A F D Ψ`;
  `exists_weinstein_AK_of_compact` (spray from `exists_spray`, `N` compact Hausdorff).

**The dimension hypothesis** `hdim : Fintype.card ι = n + n`. `IsLagImmAK` (through `IsLagH`) only says that the
chart expressions of `F` are isotropic immersions; "Lagrangian" in the blueprint (Def. `def:AKmfd`) includes
`dim N = 2 dim M`, which is not recorded in `IsLagH`. It is needed: without it the pullback of `(h, J, ω)` by the
`2n`-dimensional `Ψ_α` is not almost Kähler data (`J` need not preserve the image of `DΨ_α`), and
`IsPullback (D.d α) (A.d p) (chart p ∘ Ψ α)` fails. So it is stated as a hypothesis; this is not a weakening.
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
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

/-! ### The Weinstein maps and the pulled-back data on `𝕎` -/

/-- The domain of the Weinstein map of the chart `α`, on `𝕎`. -/
def domW (A : AKMfd ι N) (F : M → N) (S : Spray (EuclideanSpace ℝ ι) N) (α : M) :
    Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  fromW ⁻¹' domAK (n := n) A F S α

/-- **The Weinstein map of the chart `α`**, on `𝕎`: `Ψ_α = PsiAK α ∘ fromW`. -/
def PsiW (A : AKMfd ι N) (F : M → N) (S : Spray (EuclideanSpace ℝ ι) N) (α : M)
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : N :=
  PsiAK (n := n) A F S α (fromW w)

/-- The pulled-back data `Ψ_α*(h, J, ω)`, at `w` computed in the chart of `N` at `Ψ_α w` (any chart containing
`Ψ_α w` gives the same data: `pbAt_dataW`). -/
def dataW (A : AKMfd ι N) (F : M → N) (S : Spray (EuclideanSpace ℝ ι) N) (α : M) :
    AKData (Fin n ⊕ Fin n) where
  h w := (pullData (A.d (PsiW (n := n) A F S α w))
    (chart (EuclideanSpace ℝ ι) (PsiW (n := n) A F S α w) ∘ PsiW (n := n) A F S α)).h w
  J w := (pullData (A.d (PsiW (n := n) A F S α w))
    (chart (EuclideanSpace ℝ ι) (PsiW (n := n) A F S α w) ∘ PsiW (n := n) A F S α)).J w
  om w := (pullData (A.d (PsiW (n := n) A F S α w))
    (chart (EuclideanSpace ℝ ι) (PsiW (n := n) A F S α w) ∘ PsiW (n := n) A F S α)).om w

/-- The Darboux data on the cotangent charts of `M` produced by the Weinstein step. -/
def cotDarbouxAK (A : AKMfd ι N) (F : M → N) (S : Spray (EuclideanSpace ℝ ι) N) : CotDarboux n M where
  O := domW (n := n) A F S
  d := dataW (n := n) A F S

variable {A : AKMfd ι N} {F : M → N} {S : Spray (EuclideanSpace ℝ ι) N}

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

/-! ### Basic properties of `Ψ_α` -/

theorem isOpen_domW (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) :
    IsOpen (domW (n := n) A F S α) :=
  IsOpen.preimage (contDiff_fromW (n := n)).continuous (isOpen_domAK hA hF hS α)

theorem zero_mem_domW (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M} {y : 𝔼}
    (hy : y ∈ (chart 𝔼 α).target) : graphPt y 0 ∈ domW (n := n) A F S α := by
  have h : fromW (graphPt y (0 : 𝔼 →L[ℝ] ℝ)) = (y, (0 : 𝔼 →L[ℝ] ℝ)) := fromW_toW (y, 0)
  have h2 : fromW (graphPt y (0 : 𝔼 →L[ℝ] ℝ)) ∈ domAK (n := n) A F S α := by
    rw [h]
    exact zero_mem_domAK hA hF hS hy
  exact h2

/-- `Ψ_α` is `F` on the zero section. -/
theorem PsiW_zero (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M} {y : 𝔼}
    (hy : y ∈ (chart 𝔼 α).target) :
    PsiW (n := n) A F S α (graphPt y 0) = F ((chart 𝔼 α).symm y) := by
  have h : fromW (graphPt y (0 : 𝔼 →L[ℝ] ℝ)) = (y, (0 : 𝔼 →L[ℝ] ℝ)) := fromW_toW (y, 0)
  have e : PsiW (n := n) A F S α (graphPt y 0) = PsiAK (n := n) A F S α (fromW (graphPt y 0)) := rfl
  rw [e, h]
  exact PsiAK_zero hA hF hS hy

theorem continuousOn_PsiW (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) :
    ContinuousOn (PsiW (n := n) A F S α) (domW (n := n) A F S α) := by
  have h1 : ContinuousOn (Φ₀ (n := n) A F S α ∘ moserAK (n := n) A F S α) (domAK (n := n) A F S α) :=
    (continuousOn_Φ₀ hA hF hS α).comp (contDiffOn_moserAK hA hF hS α).continuousOn
      (fun _ hq => moserAK_mem_dom0 hA hF hS hq)
  have h2 : ContinuousOn ((Φ₀ (n := n) A F S α ∘ moserAK (n := n) A F S α) ∘ fromW)
      (fromW ⁻¹' domAK (n := n) A F S α) :=
    h1.comp (contDiff_fromW (n := n)).continuous.continuousOn (fun _ hw => hw)
  exact h2

/-- `Ψ_α` is smooth in every chart of `N`. -/
theorem contDiffOn_PsiW (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) (p : N) :
    ContDiffOn ℝ ∞ (chart 𝕍 p ∘ PsiW (n := n) A F S α)
      {w | w ∈ domW (n := n) A F S α ∧ PsiW (n := n) A F S α w ∈ (chart 𝕍 p).source} := by
  have h : ContDiffOn ℝ ∞ ((chart 𝕍 p ∘ PsiAK (n := n) A F S α) ∘ fromW)
      {w | w ∈ domW (n := n) A F S α ∧ PsiW (n := n) A F S α w ∈ (chart 𝕍 p).source} :=
    (contDiffOn_PsiAK hA hF hS α p).comp (contDiff_fromW (n := n)).contDiffOn
      (fun _ hw => ⟨hw.1, hw.2⟩)
  exact h

theorem isOpen_domWc (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) (p : N) :
    IsOpen {w | w ∈ domW (n := n) A F S α ∧ PsiW (n := n) A F S α w ∈ (chart 𝕍 p).source} :=
  (continuousOn_PsiW hA hF hS α).isOpen_inter_preimage (isOpen_domW hA hF hS α)
    (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p)

theorem differentiableAt_PsiW (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M}
    {p : N} {w : 𝕎} (hw : w ∈ domW (n := n) A F S α) (hp : PsiW (n := n) A F S α w ∈ (chart 𝕍 p).source) :
    DifferentiableAt ℝ (chart 𝕍 p ∘ PsiW (n := n) A F S α) w := by
  have hwp : w ∈ {w' | w' ∈ domW (n := n) A F S α ∧ PsiW (n := n) A F S α w' ∈ (chart 𝕍 p).source} :=
    ⟨hw, hp⟩
  exact ((contDiffOn_PsiW hA hF hS α p).contDiffAt
    ((isOpen_domWc hA hF hS α p).mem_nhds hwp)).differentiableAt (by simp)

/-! ### `Ψ_α` is symplectic, and its Jacobian is invertible -/

/-- **`Ψ_α*ω = ω_can`**, read in any chart `r` of `N` containing `Ψ_α w` (blueprint convention `omCanW`). -/
theorem pullback2_PsiW (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M} {r : N}
    {w : 𝕎} (hw : w ∈ domW (n := n) A F S α) (hr : PsiW (n := n) A F S α w ∈ (chart 𝕍 r).source)
    (u v : 𝕎) :
    pullback2 (omForm (A.d r)) (chart 𝕍 r ∘ PsiW (n := n) A F S α) w ![u, v] = omCanW u v := by
  have hq : fromW w ∈ domAK (n := n) A F S α := hw
  have hm0 : moserAK (n := n) A F S α (fromW w) ∈ dom0 (n := n) A F S α := moserAK_mem_dom0 hA hF hS hq
  have hmr : Φ₀ (n := n) A F S α (moserAK (n := n) A F S α (fromW w)) ∈ (chart 𝕍 r).source := hr
  have hG : chart 𝕍 r ∘ PsiW (n := n) A F S α =
      (chart 𝕍 r ∘ Φ₀ (n := n) A F S α) ∘ (moserAK (n := n) A F S α ∘ fromW) := rfl
  have hdf : DifferentiableAt ℝ (fromW (n := n)) w := (hasFDerivAt_fromW w).differentiableAt
  have hdm : DifferentiableAt ℝ (moserAK (n := n) A F S α) (fromW w) :=
    ((contDiffOn_moserAK hA hF hS α).contDiffAt
      ((isOpen_domAK hA hF hS α).mem_nhds hq)).differentiableAt (by simp)
  have hdΦ : DifferentiableAt ℝ (chart 𝕍 r ∘ Φ₀ (n := n) A F S α) (moserAK (n := n) A F S α (fromW w)) :=
    ((contDiffOn_Φ₀ hA hF hS α r).contDiffAt
      (mem_nhds_dom0_chart hA hF hS hm0 hmr)).differentiableAt (by simp)
  have e1 : pullback2 (omForm (A.d r))
      ((chart 𝕍 r ∘ Φ₀ (n := n) A F S α) ∘ (moserAK (n := n) A F S α ∘ fromW)) w =
      pullback2 (pullback2 (omForm (A.d r)) (chart 𝕍 r ∘ Φ₀ (n := n) A F S α))
        (moserAK (n := n) A F S α ∘ fromW) w :=
    pullback2_comp _ (hdm.comp w hdf) hdΦ
  have e2 : pullback2 (pullback2 (omForm (A.d r)) (chart 𝕍 r ∘ Φ₀ (n := n) A F S α))
        (moserAK (n := n) A F S α ∘ fromW) w =
      pullback2 (omPull (n := n) A F S α) (moserAK (n := n) A F S α ∘ fromW) w :=
    pullback2_congr_form (Ω := pullback2 (omForm (A.d r)) (chart 𝕍 r ∘ Φ₀ (n := n) A F S α))
      (Ω' := omPull (n := n) A F S α) (Φ := moserAK (n := n) A F S α ∘ fromW) (q := w)
      (omPull_eq_chart hA hF hS hm0 hmr).symm
  have e3 : pullback2 (omPull (n := n) A F S α) (moserAK (n := n) A F S α ∘ fromW) w =
      pullback2 (pullback2 (omPull (n := n) A F S α) (moserAK (n := n) A F S α)) fromW w :=
    pullback2_comp _ hdf hdm
  rw [hG, e1, e2, e3, pullback2_apply, (hasFDerivAt_fromW w).fderiv,
    pullback2_omPull_moserAK hA hF hS hq, fromWL'_apply, fromWL'_apply]
  exact omCanW_fromW u v

/-- `(chart r ∘ Ψ_α)*ω = ω_can` as matrices: `DGᵀ ω(G) DG = omegaCan n`, `G = chart r ∘ Ψ_α`. -/
theorem om_pullData_PsiW (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M}
    {r : N} {w : 𝕎} (hw : w ∈ domW (n := n) A F S α)
    (hr : PsiW (n := n) A F S α w ∈ (chart 𝕍 r).source) :
    (jacW (chart 𝕍 r ∘ PsiW (n := n) A F S α) w)ᵀ *
        (A.d r).om ((chart 𝕍 r ∘ PsiW (n := n) A F S α) w) *
        jacW (chart 𝕍 r ∘ PsiW (n := n) A F S α) w = omegaCan n := by
  have hy : (chart 𝕍 r ∘ PsiW (n := n) A F S α) w ∈ (chart 𝕍 r).target := (chart 𝕍 r).map_source hr
  have h : (pullData (A.d r) (chart 𝕍 r ∘ PsiW (n := n) A F S α)).om w = omegaCan n :=
    (om_eq_omegaCan_iff (T := chart 𝕍 r ∘ PsiW (n := n) A F S α) (hA.isAK r) hy).2 fun u v => by
      rw [omForm_pullData]
      exact pullback2_PsiW hA hF hS hw hr u v
  exact h

/-- The Jacobian of `chart r ∘ Ψ_α` is invertible (it is symplectic, and `dim N = 2n`). -/
theorem jacW_inv_PsiW (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    (hS : S.IsSpray) {α : M} {r : N} {w : 𝕎} (hw : w ∈ domW (n := n) A F S α)
    (hr : PsiW (n := n) A F S α w ∈ (chart 𝕍 r).source) :
    ∃ B : Matrix (Fin n ⊕ Fin n) ι ℝ, B * jacW (chart 𝕍 r ∘ PsiW (n := n) A F S α) w = 1 ∧
      jacW (chart 𝕍 r ∘ PsiW (n := n) A F S α) w * B = 1 :=
  inv_of_symp hdim (om_pullData_PsiW hA hF hS hw hr)

/-- In a fixed chart `r`, the pullback data are Darboux. -/
theorem isDarboux_pullData_PsiW (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) (r : N) :
    IsDarboux (pullData (A.d r) (chart 𝕍 r ∘ PsiW (n := n) A F S α))
      {w | w ∈ domW (n := n) A F S α ∧ PsiW (n := n) A F S α w ∈ (chart 𝕍 r).source} :=
  isDarboux_pullData (hA.isAK r) (isOpen_domWc hA hF hS α r) (contDiffOn_PsiW hA hF hS α r)
    (fun _ hw => (chart 𝕍 r).map_source hw.2) (fun _ hw => jacW_inv_PsiW hdim hA hF hS hw.1 hw.2)
    (fun _ hw => om_pullData_PsiW hA hF hS hw.1 hw.2)

/-! ### Chart independence of the pulled-back data -/

/-- A pullback of `A.d p` by `chart p ∘ Ψ_α` is also a pullback of `A.d r` by `chart r ∘ Ψ_α`
(`IsAKMfd.compat` along the transition `p → r`). -/
theorem pbAt_change_chart (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M}
    {p r : N} {w : 𝕎} {d : AKData (Fin n ⊕ Fin n)} (hw : w ∈ domW (n := n) A F S α)
    (hp : PsiW (n := n) A F S α w ∈ (chart 𝕍 p).source) (hr : PsiW (n := n) A F S α w ∈ (chart 𝕍 r).source)
    (h1 : PbAt d (A.d p) (chart 𝕍 p ∘ PsiW (n := n) A F S α) w) :
    PbAt d (A.d r) (chart 𝕍 r ∘ PsiW (n := n) A F S α) w := by
  have he : (chart 𝕍 p).symm (chart 𝕍 p (PsiW (n := n) A F S α w)) = PsiW (n := n) A F S α w :=
    (chart 𝕍 p).left_inv hp
  have hz2 : (chart 𝕍 p).symm (chart 𝕍 p (PsiW (n := n) A F S α w)) ∈ (chart 𝕍 r).source := by
    rw [he]
    exact hr
  have hz : (chart 𝕍 p ∘ PsiW (n := n) A F S α) w ∈ overlap 𝕍 p r :=
    ⟨(chart 𝕍 p).map_source hp, hz2⟩
  have h2 : PbAt (A.d p) (A.d r) (transition 𝕍 p r) ((chart 𝕍 p ∘ PsiW (n := n) A F S α) w) :=
    hA.compat p r _ hz
  have hT : DifferentiableAt ℝ (transition 𝕍 p r) ((chart 𝕍 p ∘ PsiW (n := n) A F S α) w) :=
    ((contDiffOn_transition (E := 𝕍) p r).contDiffAt
      ((isOpen_overlap (E := 𝕍) p r).mem_nhds hz)).differentiableAt (by simp)
  have h3 : PbAt d (A.d r) (transition 𝕍 p r ∘ (chart 𝕍 p ∘ PsiW (n := n) A F S α)) w :=
    pbAt_comp h1 h2 (differentiableAt_PsiW hA hF hS hw hp) hT
  have hwp : w ∈ {w' | w' ∈ domW (n := n) A F S α ∧ PsiW (n := n) A F S α w' ∈ (chart 𝕍 p).source} :=
    ⟨hw, hp⟩
  have hev : chart 𝕍 r ∘ PsiW (n := n) A F S α =ᶠ[𝓝 w]
      transition 𝕍 p r ∘ (chart 𝕍 p ∘ PsiW (n := n) A F S α) := by
    filter_upwards [(isOpen_domWc hA hF hS α p).mem_nhds hwp] with w' hw'
    have e' : (chart 𝕍 p).symm (chart 𝕍 p (PsiW (n := n) A F S α w')) = PsiW (n := n) A F S α w' :=
      (chart 𝕍 p).left_inv hw'.2
    show chart 𝕍 r (PsiW (n := n) A F S α w') =
      chart 𝕍 r ((chart 𝕍 p).symm (chart 𝕍 p (PsiW (n := n) A F S α w')))
    rw [e']
  exact pbAt_congr h3 hev

/-- **`dataW α` is the pullback of the ambient data in every chart of `N`.** -/
theorem pbAt_dataW (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    (hS : S.IsSpray) {α : M} {r : N} {w : 𝕎} (hw : w ∈ domW (n := n) A F S α)
    (hr : PsiW (n := n) A F S α w ∈ (chart 𝕍 r).source) :
    PbAt (dataW (n := n) A F S α) (A.d r) (chart 𝕍 r ∘ PsiW (n := n) A F S α) w := by
  have hpp : PsiW (n := n) A F S α w ∈ (chart 𝕍 (PsiW (n := n) A F S α w)).source :=
    mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _
  obtain ⟨B, hB1, hB2⟩ := jacW_inv_PsiW hdim hA hF hS hw hpp
  have h1 : PbAt (dataW (n := n) A F S α) (A.d (PsiW (n := n) A F S α w))
      (chart 𝕍 (PsiW (n := n) A F S α w) ∘ PsiW (n := n) A F S α) w :=
    pbAt_of_eq (pbAt_pullData hB1 hB2) ⟨rfl, rfl, rfl⟩
  exact pbAt_change_chart hA hF hS hw hpp hr h1

theorem isPullback_dataW (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    (hS : S.IsSpray) (α : M) (p : N) :
    IsPullback (dataW (n := n) A F S α) (A.d p) (chart 𝕍 p ∘ PsiW (n := n) A F S α)
      {w | w ∈ domW (n := n) A F S α ∧ PsiW (n := n) A F S α w ∈ (chart 𝕍 p).source} := by
  intro w hw
  exact pbAt_dataW hdim hA hF hS hw.1 hw.2

/-! ### The data are Darboux -/

theorem isDarboux_dataW_chart (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) (r : N) :
    IsDarboux (dataW (n := n) A F S α)
      {w | w ∈ domW (n := n) A F S α ∧ PsiW (n := n) A F S α w ∈ (chart 𝕍 r).source} := by
  refine isDarboux_of_eqOn (isDarboux_pullData_PsiW hdim hA hF hS α r) fun w hw => ?_
  obtain ⟨B, hB1, hB2⟩ := jacW_inv_PsiW hdim hA hF hS hw.1 hw.2
  exact pbAt_unique (pbAt_dataW hdim hA hF hS hw.1 hw.2) (pbAt_pullData hB1 hB2) hB1

/-- **The pulled-back data are Darboux data** on `domW α`. -/
theorem isDarboux_dataW (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    (hS : S.IsSpray) (α : M) :
    IsDarboux (dataW (n := n) A F S α) (domW (n := n) A F S α) := by
  refine isDarboux_of_local (isOpen_domW hA hF hS α) fun w hw => ?_
  have hpp : PsiW (n := n) A F S α w ∈ (chart 𝕍 (PsiW (n := n) A F S α w)).source :=
    mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _
  have hwp : w ∈ {w' | w' ∈ domW (n := n) A F S α ∧
      PsiW (n := n) A F S α w' ∈ (chart 𝕍 (PsiW (n := n) A F S α w)).source} := ⟨hw, hpp⟩
  exact ⟨_, isOpen_domWc hA hF hS α (PsiW (n := n) A F S α w), hwp,
    isDarboux_dataW_chart hdim hA hF hS α (PsiW (n := n) A F S α w)⟩

/-! ### Compatibility under the cotangent lifts of the changes of chart of `M` -/

/-- **`Ψ_β ∘ cotW α β = Ψ_α`** on `ovW` (from `PsiAK_compat`; `M` Hausdorff). -/
theorem PsiW_cotW [T2Space M] (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray)
    {α β : M} {w : 𝕎} (hw : w ∈ ovW (domW (n := n) A F S) α β) :
    PsiW (n := n) A F S β (cotW (n := n) α β w) = PsiW (n := n) A F S α w := by
  have hc : fromW (cotW (n := n) α β w) = cotLift (transition 𝔼 α β) (fromW w) :=
    fromW_toW (cotLift (transition 𝔼 α β) (fromW w))
  have hq : fromW w ∈ domAK (n := n) A F S α := hw.1
  have hq' : cotLift (transition 𝔼 α β) (fromW w) ∈ domAK (n := n) A F S β := by
    have h2 : fromW (cotW (n := n) α β w) ∈ domAK (n := n) A F S β := hw.2.2
    rw [hc] at h2
    exact h2
  have e1 : PsiW (n := n) A F S β (cotW (n := n) α β w) =
      PsiAK (n := n) A F S β (fromW (cotW (n := n) α β w)) := rfl
  have e2 : PsiW (n := n) A F S α w = PsiAK (n := n) A F S α (fromW w) := rfl
  rw [e1, e2, hc]
  exact PsiAK_compat hA hF hS hq hw.2.1 hq'

/-- **Compatibility of the Darboux data**: `dataW α = (cotW α β)* dataW β` on `ovW`. -/
theorem compat_dataW [T2Space M] (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α β : M) :
    IsPullback (dataW (n := n) A F S α) (dataW (n := n) A F S β) (cotW (n := n) α β)
      (ovW (domW (n := n) A F S) α β) := by
  intro w hw
  have hwα : w ∈ domW (n := n) A F S α := hw.1
  have hov : (fromW w).1 ∈ overlap 𝔼 α β := hw.2.1
  have hwβ : cotW (n := n) α β w ∈ domW (n := n) A F S β := hw.2.2
  have hΨ : PsiW (n := n) A F S β (cotW (n := n) α β w) = PsiW (n := n) A F S α w :=
    PsiW_cotW hA hF hS hw
  have hr : PsiW (n := n) A F S α w ∈ (chart 𝕍 (PsiW (n := n) A F S α w)).source :=
    mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _
  have hr' : PsiW (n := n) A F S β (cotW (n := n) α β w) ∈
      (chart 𝕍 (PsiW (n := n) A F S α w)).source := by
    rw [hΨ]
    exact hr
  have hPα : PbAt (dataW (n := n) A F S α) (A.d (PsiW (n := n) A F S α w))
      (chart 𝕍 (PsiW (n := n) A F S α w) ∘ PsiW (n := n) A F S α) w :=
    pbAt_dataW hdim hA hF hS hwα hr
  have hPβ : PbAt (dataW (n := n) A F S β) (A.d (PsiW (n := n) A F S α w))
      (chart 𝕍 (PsiW (n := n) A F S α w) ∘ PsiW (n := n) A F S β) (cotW (n := n) α β w) :=
    pbAt_dataW hdim hA hF hS hwβ hr'
  obtain ⟨e, he⟩ := exists_equiv_fderiv_cotW hov
  obtain ⟨Bc, hc1, hc2⟩ := cd_jacW_inv e he
  have hPc : PbAt (pullData (dataW (n := n) A F S β) (cotW (n := n) α β)) (dataW (n := n) A F S β)
      (cotW (n := n) α β) w :=
    pbAt_pullData hc1 hc2
  have hcd : DifferentiableAt ℝ (cotW (n := n) α β) w :=
    (contDiffAt_cotW hov).differentiableAt (by simp)
  have hGd : DifferentiableAt ℝ (chart 𝕍 (PsiW (n := n) A F S α w) ∘ PsiW (n := n) A F S β)
      (cotW (n := n) α β w) :=
    differentiableAt_PsiW hA hF hS hwβ hr'
  have hcomp : PbAt (pullData (dataW (n := n) A F S β) (cotW (n := n) α β))
      (A.d (PsiW (n := n) A F S α w))
      ((chart 𝕍 (PsiW (n := n) A F S α w) ∘ PsiW (n := n) A F S β) ∘ cotW (n := n) α β) w :=
    pbAt_comp hPc hPβ hcd hGd
  have hev : chart 𝕍 (PsiW (n := n) A F S α w) ∘ PsiW (n := n) A F S α =ᶠ[𝓝 w]
      (chart 𝕍 (PsiW (n := n) A F S α w) ∘ PsiW (n := n) A F S β) ∘ cotW (n := n) α β := by
    filter_upwards [(isOpen_ovW (O := domW (n := n) A F S) (fun γ => isOpen_domW hA hF hS γ) α β).mem_nhds
      hw] with w' hw'
    have h' : PsiW (n := n) A F S β (cotW (n := n) α β w') = PsiW (n := n) A F S α w' :=
      PsiW_cotW hA hF hS hw'
    show chart 𝕍 (PsiW (n := n) A F S α w) (PsiW (n := n) A F S α w') =
      chart 𝕍 (PsiW (n := n) A F S α w) (PsiW (n := n) A F S β (cotW (n := n) α β w'))
    rw [h']
  have hPα' : PbAt (pullData (dataW (n := n) A F S β) (cotW (n := n) α β))
      (A.d (PsiW (n := n) A F S α w))
      (chart 𝕍 (PsiW (n := n) A F S α w) ∘ PsiW (n := n) A F S α) w :=
    pbAt_congr hcomp hev
  obtain ⟨B, hB1, -⟩ := jacW_inv_PsiW hdim hA hF hS hwα hr
  exact pbAt_of_eq hPc (pbAt_unique hPα hPα' hB1)

/-! ### The output of the Weinstein step -/

/-- **The Weinstein data are Darboux data on the cotangent charts.** -/
theorem isCotDarboux_AK [T2Space M] (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) : IsCotDarboux (cotDarbouxAK (n := n) A F S) :=
  { darboux := fun α => isDarboux_dataW hdim hA hF hS α
    zero_mem := fun _ _ hy => zero_mem_domW hA hF hS hy
    compat := fun α β => compat_dataW hdim hA hF hS α β }

/-- **The Weinstein maps** `Ψ_α` form a Weinstein family for `F`. -/
theorem isWeinsteinFamily_PsiW [T2Space M] (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) :
    IsWeinsteinFamily A F (cotDarbouxAK (n := n) A F S) (PsiW (n := n) A F S) :=
  { continuousOn := fun α => continuousOn_PsiW hA hF hS α
    smooth := fun α p => contDiffOn_PsiW hA hF hS α p
    zero_section := fun _ _ hy => PsiW_zero hA hF hS hy
    pullback := fun α p => isPullback_dataW hdim hA hF hS α p
    compat := fun _ _ _ hw => PsiW_cotW hA hF hS hw }

/-- **The Weinstein step for an almost Kähler target** (blueprint Prop. `prop:weinstein`): for a Lagrangian
immersion `F : M → N` (`dim N = 2 dim M`, `hdim`) into an almost Kähler manifold, given in charts, and a spray on
`N`, there are Darboux data on the cotangent charts of `M` and a Weinstein family `Ψ` for `F` pulling the
ambient structure back to them. With `isChartOp_akOp` (`AK/ChartOp.lean`) this gives the scalar equation. -/
theorem exists_weinstein_AK [T2Space M] (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) :
    ∃ (D : CotDarboux n M) (Ψ : M → 𝕎 → N), IsCotDarboux D ∧ IsWeinsteinFamily A F D Ψ :=
  ⟨cotDarbouxAK (n := n) A F S, PsiW (n := n) A F S, isCotDarboux_AK hdim hA hF hS,
    isWeinsteinFamily_PsiW hdim hA hF hS⟩

/-- The Weinstein step for a compact (Hausdorff) almost Kähler target: the spray is provided by
`exists_spray`. -/
theorem exists_weinstein_AK_of_compact [T2Space M] [CompactSpace N] [T2Space N]
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) :
    ∃ (D : CotDarboux n M) (Ψ : M → 𝕎 → N), IsCotDarboux D ∧ IsWeinsteinFamily A F D Ψ := by
  obtain ⟨S', hS'⟩ := exists_spray (EuclideanSpace ℝ ι) N
  exact exists_weinstein_AK (S := S') hdim hA hF hS'

end CWFlow.AK

/-- info: 'CWFlow.AK.pullback2_PsiW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.pullback2_PsiW

/-- info: 'CWFlow.AK.pbAt_dataW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.pbAt_dataW

/-- info: 'CWFlow.AK.compat_dataW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.compat_dataW

/-- info: 'CWFlow.AK.exists_weinstein_AK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.exists_weinstein_AK

/-- info: 'CWFlow.AK.exists_weinstein_AK_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.exists_weinstein_AK_of_compact
