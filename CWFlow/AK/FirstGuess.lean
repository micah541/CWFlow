import CWFlow.AK.FibW
import CWFlow.AK.SprayCoef

/-!
# The first guess `Φ₀` on the cotangent charts of `M` (tier 2, blueprint Prop. `prop:weinstein` (i))

Setting: `M` is charted on `𝔼 = EuclideanSpace ℝ (Fin n)`, `N` on `𝕍 = EuclideanSpace ℝ ι`, `A` is an almost Kähler
structure on `N` given in charts (`IsAKMfd`), `F : M → N` a Lagrangian immersion (`IsLagImmAK`) and `S` a spray
on `N` (`Spray.IsSpray`). Cotangent coordinates over the chart `α` of `M` are `(y, ξ) ∈ 𝔼 × 𝔼*`.

* `fibW d X y ξ = J(X y) · DX(y)(g⁻¹ ξ)` for an immersion `X : 𝔼 → 𝕍` and data `d` (`g = gH d X y`), and
  `fibVec A F α p y = fibW (A.d p) (chartMap F α p) y`: linear in `ξ` (it is a continuous linear map), smooth in
  `(y, ξ)` (`contDiffOn_fibVec`), mapped by the derivative of the change of chart of `N` (`fibVec_transition`) and
  intrinsic under changes of chart of `M` with the cotangent lift (`fibVec_natural`).
* **Chart independent coefficients.** The coefficients `S.coefIn p y` of a spray are not unique (the fields
  `Xp p i y` span but need not be independent), and `Spray.IsSpray` does not say how `coefIn` changes with the
  chart. We use instead the least-squares coefficients `coefLS S p y v = Xᵀ (X Xᵀ)⁻¹ v`, where `X` is the matrix of
  the fields read in the chart `p`. They are built from `Xp` alone, satisfy `∑ i, coefLS S p y v i • Xp p i y = v`
  (`coefLS_sum`), are smooth in the chart (`contDiffOn_coefLS`) and are chart independent
  (`coefLS_transition`: `coefLS S q y (Dτ v) = coefLS S p y v`).
* `Φ₀ A F S α (y, ξ) = S.e (F x) (coefLS S (F x) (F x) (fibVec A F α (F x) y ξ))`, `x = (chart α)⁻¹ y`, using the
  chart of `N` at `F x` itself; by chart independence any chart containing `F x` gives the same value
  (`coefChart_eq`). `dom0 α`: points over the chart target whose coefficient vector lies in `ball 0 S.δ`.
* Properties: `isOpen_dom0`, `zero_mem_dom0`, (a) `Φ₀_zero`, (b) `continuousOn_Φ₀`, `contDiffOn_Φ₀`,
  (c) `hasFDerivAt_Φ₀` (`D(chart p ∘ Φ₀)(y, 0)(a, η) = DX(y) a + fibVec η`), (d) `Φ₀_natural`,
  (e) `om_dX_fibVec`, `om_fibVec_fibVec`, `om_dX_dX` (so `Φ₀*ω = ω_can` on the zero section, with
  `ω_can((a, ξ), (b, η)) = η a − ξ b`).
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


/-! ### The fibre vector of `F` in charts, and the first guess -/

section Maps

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

/-- The fibre vector `J_p(X y) · DX(y)(g⁻¹ ξ)` with `X = chartMap F α p` and `g = gH (A.d p) X y`. -/
def fibVec (A : AKMfd ι N) (F : M → N) (α : M) (p : N) (y : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
  fibW (A.d p) (chartMap (n := n) (ι := ι) F α p) y

/-- The coefficient vector of the first guess at `q = (y, ξ)`, computed in the chart of `N` at `F x`,
`x = (chart α)⁻¹ y`. -/
def coefF (A : AKMfd ι N) (F : M → N) (S : Spray (EuclideanSpace ℝ ι) N) (α : M)
    (q : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) : S.K → ℝ :=
  coefLS S (F ((chart 𝔼 α).symm q.1)) (F ((chart 𝔼 α).symm q.1))
    (fibVec (n := n) A F α (F ((chart 𝔼 α).symm q.1)) q.1 q.2)

/-- **The first guess** `Φ₀(y, ξ) = e(F x, coef(J DF g⁻¹ ξ))` on the cotangent chart of `α`. -/
def Φ₀ (A : AKMfd ι N) (F : M → N) (S : Spray (EuclideanSpace ℝ ι) N) (α : M)
    (q : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) : N :=
  S.e (F ((chart 𝔼 α).symm q.1)) (coefF (n := n) A F S α q)

/-- The domain of the first guess: points over the chart target with coefficients in `ball 0 δ`. -/
def dom0 (A : AKMfd ι N) (F : M → N) (S : Spray (EuclideanSpace ℝ ι) N) (α : M) :
    Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :=
  {q | q.1 ∈ (chart 𝔼 α).target ∧ coefF (n := n) A F S α q ∈ Metric.ball (0 : S.K → ℝ) S.δ}

/-- The coefficient vector computed in a fixed chart `r` of `N` (equal to `coefF` where defined,
`coefChart_eq`). -/
def coefChart (A : AKMfd ι N) (F : M → N) (S : Spray (EuclideanSpace ℝ ι) N) (α : M) (r : N)
    (q : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) : S.K → ℝ :=
  coefLS S r ((chart 𝕍 r).symm (chartMap (n := n) (ι := ι) F α r q.1)) (fibVec (n := n) A F α r q.1 q.2)

variable {A : AKMfd ι N} {F : M → N} {S : Spray (EuclideanSpace ℝ ι) N}

theorem chartMap_mem_target {α : M} {p : N} {y : 𝔼} (hy : y ∈ chartDomF (n := n) (ι := ι) F α p) :
    chartMap (n := n) (ι := ι) F α p y ∈ (chart 𝕍 p).target :=
  (chart 𝕍 p).map_source hy.2

theorem chart_symm_chartMap {α : M} {p : N} {y : 𝔼} (hy : y ∈ chartDomF (n := n) (ι := ι) F α p) :
    (chart 𝕍 p).symm (chartMap (n := n) (ι := ι) F α p y) = F ((chart 𝔼 α).symm y) :=
  (chart 𝕍 p).left_inv hy.2

theorem mem_chartDomF_self {α : M} {y : 𝔼} (hy : y ∈ (chart 𝔼 α).target) :
    y ∈ chartDomF (n := n) (ι := ι) F α (F ((chart 𝔼 α).symm y)) :=
  ⟨hy, mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _⟩

/-- The fibre vector is smooth in `(y, ξ)`. -/
theorem contDiffOn_fibVec (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (α : M) (p : N) :
    ContDiffOn ℝ ∞ (fun z : 𝔼 × (𝔼 →L[ℝ] ℝ) => fibVec (n := n) A F α p z.1 z.2) (chartDomF (n := n) (ι := ι) F α p ×ˢ univ) :=
  contDiffOn_fibW (hA.isAK p) (hF.lag α p) (fun _ hx => chartMap_mem_target hx)

/-- (e) `ω(∂ₐX, fibVec η) = η(eₐ)`, read in the chart `p` (`ω(u, w) = uᵀ om w`). -/
theorem om_dX_fibVec (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) {α : M} {p : N} {y : 𝔼}
    (hy : y ∈ chartDomF (n := n) (ι := ι) F α p) (a : Fin n) (η : 𝔼 →L[ℝ] ℝ) :
    ∑ k, ∑ l, (A.d p).om (chartMap (n := n) (ι := ι) F α p y) k l * dXi (chartMap (n := n) (ι := ι) F α p) y a k *
      fibVec (n := n) A F α p y η l = η (ebn a) :=
  om_dX_fibW (hA.isAK p) (hF.lag α p) (fun _ hx => chartMap_mem_target hx) hy a η

/-- (e) `ω(fibVec η, fibVec η') = 0`. -/
theorem om_fibVec_fibVec (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) {α : M} {p : N} {y : 𝔼}
    (hy : y ∈ chartDomF (n := n) (ι := ι) F α p) (η η' : 𝔼 →L[ℝ] ℝ) :
    ∑ k, ∑ l, (A.d p).om (chartMap (n := n) (ι := ι) F α p y) k l * fibVec (n := n) A F α p y η k * fibVec (n := n) A F α p y η' l = 0 :=
  om_fibW_fibW (hA.isAK p) (hF.lag α p) (fun _ hx => chartMap_mem_target hx) hy η η'

/-- (e) `ω(∂ₐX, ∂_bX) = 0`. -/
theorem om_dX_dX (hF : IsLagImmAK (n := n) A F) {α : M} {p : N} {y : 𝔼} (hy : y ∈ chartDomF (n := n) (ι := ι) F α p)
    (a b : Fin n) :
    ∑ k, ∑ l, (A.d p).om (chartMap (n := n) (ι := ι) F α p y) k l * dXi (chartMap (n := n) (ι := ι) F α p) y a k *
      dXi (chartMap (n := n) (ι := ι) F α p) y b l = 0 :=
  (hF.lag α p).lag y hy a b

theorem coefF_zero {α : M} (y : 𝔼) : coefF (n := n) A F S α (y, 0) = 0 := by
  simp [coefF]

/-- (a) The first guess is `F` on the zero section. -/
theorem Φ₀_zero (hS : S.IsSpray) (α : M) (y : 𝔼) :
    Φ₀ (n := n) A F S α (y, 0) = F ((chart 𝔼 α).symm y) := by
  simp only [Φ₀, coefF_zero, hS.zero]

/-- The zero section over the chart target lies in `dom0`. -/
theorem zero_mem_dom0 (hS : S.IsSpray) {α : M} {y : 𝔼} (hy : y ∈ (chart 𝔼 α).target) :
    (y, (0 : 𝔼 →L[ℝ] ℝ)) ∈ dom0 (n := n) A F S α :=
  ⟨hy, by rw [coefF_zero]; exact Metric.mem_ball_self hS.pos⟩

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]

/-- The fibre vector transforms by the derivative of the change of chart of `N`. -/
theorem fibVec_transition (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) {α : M} {p q : N} {y : 𝔼}
    (hp : y ∈ chartDomF (n := n) (ι := ι) F α p) (hq : y ∈ chartDomF (n := n) (ι := ι) F α q) (ξ : 𝔼 →L[ℝ] ℝ) :
    fibVec (n := n) A F α q y ξ = fderiv ℝ (transition 𝕍 p q) (chartMap (n := n) (ι := ι) F α p y) (fibVec (n := n) A F α p y ξ) := by
  have hΩ : IsOpen (chartDomF (n := n) (ι := ι) F α p ∩ chartDomF (n := n) (ι := ι) F α q) := (hF.lag α p).isOpen.inter (hF.lag α q).isOpen
  have hXO : ∀ x ∈ chartDomF (n := n) (ι := ι) F α p ∩ chartDomF (n := n) (ι := ι) F α q, chartMap (n := n) (ι := ι) F α p x ∈ overlap 𝕍 p q := fun x hx =>
    ⟨chartMap_mem_target hx.1, by
      show (chart 𝕍 p).symm (chartMap (n := n) (ι := ι) F α p x) ∈ (chart 𝕍 q).source
      rw [chart_symm_chartMap hx.1]; exact hx.2.2⟩
  have heq : chartMap (n := n) (ι := ι) F α q =ᶠ[𝓝 y] transition 𝕍 p q ∘ chartMap (n := n) (ι := ι) F α p := by
    filter_upwards [hΩ.mem_nhds ⟨hp, hq⟩] with x hx
    show chart 𝕍 q (F ((chart 𝔼 α).symm x)) = chart 𝕍 q ((chart 𝕍 p).symm (chartMap (n := n) (ι := ι) F α p x))
    rw [chart_symm_chartMap hx.1]
  unfold fibVec
  rw [fibW_congr heq]
  exact fibW_target (isOpen_overlap p q) (contDiffOn_transition p q) (hA.compat p q) hΩ
    ((hF.lag α p).smooth.mono inter_subset_left) hXO ⟨hp, hq⟩ ξ

/-- **Chart independence of the first guess**: `coefF` may be computed in any chart of `N` containing `F x`. -/
theorem coefChart_eq (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M} {r : N}
    {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hq : q.1 ∈ chartDomF (n := n) (ι := ι) F α r) :
    coefF (n := n) A F S α q = coefChart (n := n) A F S α r q := by
  have hp₀ := mem_chartDomF_self (ι := ι) (F := F) hq.1
  rw [coefChart, chart_symm_chartMap hq, coefF, fibVec_transition hA hF hp₀ hq]
  exact (coefLS_transition hS (mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _) hq.2 _).symm

/-- The same statement for two arbitrary charts containing `F x`. -/
theorem coefChart_eq_coefChart (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M}
    {p r : N} {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hp : q.1 ∈ chartDomF (n := n) (ι := ι) F α p) (hr : q.1 ∈ chartDomF (n := n) (ι := ι) F α r) :
    coefChart (n := n) A F S α p q = coefChart (n := n) A F S α r q := by
  rw [← coefChart_eq hA hF hS hp, ← coefChart_eq hA hF hS hr]

theorem contDiffOn_coefChart (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) (r : N) :
    ContDiffOn ℝ ∞ (coefChart (n := n) A F S α r) (chartDomF (n := n) (ι := ι) F α r ×ˢ univ) := by
  have hH : ContDiffOn ℝ ∞ (fun q : 𝔼 × (𝔼 →L[ℝ] ℝ) => (chartMap (n := n) (ι := ι) F α r q.1, fibVec (n := n) A F α r q.1 q.2))
      (chartDomF (n := n) (ι := ι) F α r ×ˢ univ) :=
    ((hF.lag α r).smooth.comp contDiff_fst.contDiffOn (fun q hq => hq.1)).prodMk
      (contDiffOn_fibVec hA hF α r)
  refine ((contDiffOn_coefLS hS r).comp hH
    (fun q hq => ⟨chartMap_mem_target hq.1, mem_univ _⟩)).congr fun q _ => ?_
  rfl

theorem continuousAt_coefF (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M}
    {q₀ : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hq₀ : q₀.1 ∈ (chart 𝔼 α).target) : ContinuousAt (coefF (n := n) A F S α) q₀ := by
  have hr := mem_chartDomF_self (ι := ι) (F := F) hq₀
  have hU : chartDomF (n := n) (ι := ι) F α (F ((chart 𝔼 α).symm q₀.1)) ×ˢ (univ : Set (𝔼 →L[ℝ] ℝ)) ∈ 𝓝 q₀ :=
    ((hF.lag α _).isOpen.prod isOpen_univ).mem_nhds ⟨hr, mem_univ _⟩
  refine (((contDiffOn_coefChart hA hF hS α _).continuousOn).continuousAt hU).congr ?_
  filter_upwards [hU] with q hq
  exact (coefChart_eq hA hF hS hq.1).symm

theorem isOpen_dom0 (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) :
    IsOpen (dom0 (n := n) A F S α) := by
  rw [isOpen_iff_mem_nhds]
  intro q₀ hq₀
  have hr := mem_chartDomF_self (ι := ι) (F := F) hq₀.1
  have hU : IsOpen (chartDomF (n := n) (ι := ι) F α (F ((chart 𝔼 α).symm q₀.1)) ×ˢ (univ : Set (𝔼 →L[ℝ] ℝ))) :=
    (hF.lag α _).isOpen.prod isOpen_univ
  have hV := (contDiffOn_coefChart hA hF hS α _).continuousOn.isOpen_inter_preimage hU
    (Metric.isOpen_ball (x := (0 : S.K → ℝ)) (ε := S.δ))
  refine Filter.mem_of_superset (hV.mem_nhds ⟨⟨hr, mem_univ _⟩, ?_⟩) ?_
  · show coefChart (n := n) A F S α _ q₀ ∈ Metric.ball (0 : S.K → ℝ) S.δ
    rw [← coefChart_eq hA hF hS hr]; exact hq₀.2
  · rintro q ⟨hq, hqb⟩
    exact ⟨hq.1.1, by rw [coefChart_eq hA hF hS hq.1]; exact hqb⟩

/-- (b) The first guess is continuous on its domain. -/
theorem continuousOn_Φ₀ (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) :
    ContinuousOn (Φ₀ (n := n) A F S α) (dom0 (n := n) A F S α) := by
  have hb : ContinuousOn (fun q : 𝔼 × (𝔼 →L[ℝ] ℝ) => F ((chart 𝔼 α).symm q.1)) (dom0 (n := n) A F S α) :=
    hF.continuous.comp_continuousOn ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) α).comp
      continuous_fst.continuousOn (fun q hq => hq.1))
  have hc : ContinuousOn (coefF (n := n) A F S α) (dom0 (n := n) A F S α) := fun q hq =>
    (continuousAt_coefF hA hF hS hq.1).continuousWithinAt
  exact hS.smooth.continuousOn.comp (hb.prodMk hc) (fun q hq => ⟨mem_univ _, hq.2⟩)

/-- (b) The first guess is smooth in every chart of `N`. -/
theorem contDiffOn_Φ₀ (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) (p : N) :
    ContDiffOn ℝ ∞ (chart 𝕍 p ∘ Φ₀ (n := n) A F S α)
      {q | q ∈ dom0 (n := n) A F S α ∧ Φ₀ (n := n) A F S α q ∈ (chart 𝕍 p).source} := by
  rintro q₀ ⟨hq₀, hq₀p⟩
  have hr := mem_chartDomF_self (ι := ι) (F := F) hq₀.1
  have hU : chartDomF (n := n) (ι := ι) F α (F ((chart 𝔼 α).symm q₀.1)) ×ˢ (univ : Set (𝔼 →L[ℝ] ℝ)) ∈ 𝓝 q₀ :=
    ((hF.lag α _).isOpen.prod isOpen_univ).mem_nhds ⟨hr, mem_univ _⟩
  have hH : ContDiffOn ℝ ∞ (fun q : 𝔼 × (𝔼 →L[ℝ] ℝ) =>
      (chartMap (n := n) (ι := ι) F α (F ((chart 𝔼 α).symm q₀.1)) q.1, coefChart (n := n) A F S α (F ((chart 𝔼 α).symm q₀.1)) q))
      (chartDomF (n := n) (ι := ι) F α (F ((chart 𝔼 α).symm q₀.1)) ×ˢ univ) :=
    ((hF.lag α _).smooth.comp contDiff_fst.contDiffOn (fun q hq => hq.1)).prodMk
      (contDiffOn_coefChart hA hF hS α _)
  have hval : ∀ q ∈ chartDomF (n := n) (ι := ι) F α (F ((chart 𝔼 α).symm q₀.1)) ×ˢ (univ : Set (𝔼 →L[ℝ] ℝ)),
      chart 𝕍 p (Φ₀ (n := n) A F S α q) = chart 𝕍 p (S.e ((chart 𝕍 (F ((chart 𝔼 α).symm q₀.1))).symm
        (chartMap (n := n) (ι := ι) F α (F ((chart 𝔼 α).symm q₀.1)) q.1)) (coefChart (n := n) A F S α (F ((chart 𝔼 α).symm q₀.1)) q)) := by
    intro q hq
    rw [chart_symm_chartMap hq.1, ← coefChart_eq hA hF hS hq.1]
    rfl
  have hmaps : MapsTo (fun q : 𝔼 × (𝔼 →L[ℝ] ℝ) =>
      (chartMap (n := n) (ι := ι) F α (F ((chart 𝔼 α).symm q₀.1)) q.1, coefChart (n := n) A F S α (F ((chart 𝔼 α).symm q₀.1)) q))
      ({q | q ∈ dom0 (n := n) A F S α ∧ Φ₀ (n := n) A F S α q ∈ (chart 𝕍 p).source} ∩
        chartDomF (n := n) (ι := ι) F α (F ((chart 𝔼 α).symm q₀.1)) ×ˢ univ)
      {z : 𝕍 × (S.K → ℝ) | z.1 ∈ (chart 𝕍 (F ((chart 𝔼 α).symm q₀.1))).target ∧
        z.2 ∈ Metric.ball 0 S.δ ∧
        S.e ((chart 𝕍 (F ((chart 𝔼 α).symm q₀.1))).symm z.1) z.2 ∈ (chart 𝕍 p).source} := by
    rintro q ⟨⟨hqd, hqp⟩, hqU⟩
    refine ⟨chartMap_mem_target hqU.1, ?_, ?_⟩
    · show coefChart (n := n) A F S α _ q ∈ Metric.ball (0 : S.K → ℝ) S.δ
      rw [← coefChart_eq hA hF hS hqU.1]; exact hqd.2
    · show S.e ((chart 𝕍 _).symm (chartMap (n := n) (ι := ι) F α _ q.1)) (coefChart (n := n) A F S α _ q) ∈ (chart 𝕍 p).source
      rw [chart_symm_chartMap hqU.1, ← coefChart_eq hA hF hS hqU.1]; exact hqp
  have h1 : ContDiffWithinAt ℝ ∞ (chart 𝕍 p ∘ Φ₀ (n := n) A F S α)
      ({q | q ∈ dom0 (n := n) A F S α ∧ Φ₀ (n := n) A F S α q ∈ (chart 𝕍 p).source} ∩
        chartDomF (n := n) (ι := ι) F α (F ((chart 𝔼 α).symm q₀.1)) ×ˢ univ) q₀ :=
    (((hS.contDiffOn_chart p _).comp (hH.mono inter_subset_right) hmaps) q₀
      ⟨⟨hq₀, hq₀p⟩, mem_of_mem_nhds hU⟩).congr (fun q hq => hval q hq.2) (hval q₀ (mem_of_mem_nhds hU))
  exact (contDiffWithinAt_inter hU).1 h1

/-- (c) **The derivative of the first guess at the zero section**, read in the chart `p`:
`D(chart p ∘ Φ₀)(y, 0)(a, η) = DX(y) a + fibVec η`, `X = chartMap F α p`. -/
theorem hasFDerivAt_Φ₀ (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M} {p : N}
    {y : 𝔼} (hy : y ∈ chartDomF (n := n) (ι := ι) F α p) :
    HasFDerivAt (chart 𝕍 p ∘ Φ₀ (n := n) A F S α)
      ((fderiv ℝ (chartMap (n := n) (ι := ι) F α p) y).comp (ContinuousLinearMap.fst ℝ 𝔼 (𝔼 →L[ℝ] ℝ)) +
        (fibVec (n := n) A F α p y).comp (ContinuousLinearMap.snd ℝ 𝔼 (𝔼 →L[ℝ] ℝ))) (y, 0) := by
  have hsymm := chart_symm_chartMap hy
  have hz₀ := chartMap_mem_target hy
  have hFx : F ((chart 𝔼 α).symm y) ∈ (chart 𝕍 p).source := hy.2
  -- the spray in the chart `p`
  have hGc : ContinuousOn (fun z : 𝕍 × (S.K → ℝ) => S.e ((chart 𝕍 p).symm z.1) z.2)
      ((chart 𝕍 p).target ×ˢ Metric.ball 0 S.δ) :=
    hS.smooth.continuousOn.comp (((continuousOn_extChartAt_symm (I := 𝓘(ℝ, 𝕍)) p).comp
      continuous_fst.continuousOn (fun z hz => hz.1)).prodMk continuous_snd.continuousOn)
      (fun z hz => ⟨mem_univ _, hz.2⟩)
  have hO := hGc.isOpen_inter_preimage ((isOpen_extChartAt_target (I := 𝓘(ℝ, 𝕍)) p).prod Metric.isOpen_ball)
    (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p)
  have hmem : ((chartMap (n := n) (ι := ι) F α p y, 0) : 𝕍 × (S.K → ℝ)) ∈ ((chart 𝕍 p).target ×ˢ Metric.ball 0 S.δ) ∩
      (fun z : 𝕍 × (S.K → ℝ) => S.e ((chart 𝕍 p).symm z.1) z.2) ⁻¹' (chart 𝕍 p).source := by
    refine ⟨⟨hz₀, Metric.mem_ball_self hS.pos⟩, ?_⟩
    show S.e ((chart 𝕍 p).symm (chartMap (n := n) (ι := ι) F α p y)) 0 ∈ (chart 𝕍 p).source
    rw [hsymm, hS.zero]; exact hFx
  have hGd : DifferentiableAt ℝ (fun z : 𝕍 × (S.K → ℝ) => chart 𝕍 p (S.e ((chart 𝕍 p).symm z.1) z.2))
      (chartMap (n := n) (ι := ι) F α p y, 0) := by
    refine ((hS.contDiffOn_chart p p).contDiffAt (Filter.mem_of_superset (hO.mem_nhds hmem) ?_)).differentiableAt
      (by simp)
    rintro z ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  have hG1 : HasFDerivAt (fun z : 𝕍 => chart 𝕍 p (S.e ((chart 𝕍 p).symm (z, (0 : S.K → ℝ)).1)
      (z, (0 : S.K → ℝ)).2)) (ContinuousLinearMap.id ℝ 𝕍) (chartMap (n := n) (ι := ι) F α p y) := by
    refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, 𝕍)) p).mem_nhds hz₀] with z hz
    simp only [hS.zero, id]
    exact (chart 𝕍 p).right_inv hz
  have hG2 : HasFDerivAt (fun c : S.K → ℝ => chart 𝕍 p (S.e ((chart 𝕍 p).symm (chartMap (n := n) (ι := ι) F α p y, c).1)
      (chartMap (n := n) (ι := ι) F α p y, c).2))
      (∑ i, (ContinuousLinearMap.proj i : (S.K → ℝ) →L[ℝ] ℝ).smulRight (S.Xp p i (F ((chart 𝔼 α).symm y))))
      0 := by
    simp only [hsymm]
    exact hS.hasFDerivAt p _ hFx
  have hGf := hasFDerivAt_of_partials hGd hG1 hG2
  -- the map `q ↦ (X q.1, coefficients)`
  have hU : chartDomF (n := n) (ι := ι) F α p ×ˢ (univ : Set (𝔼 →L[ℝ] ℝ)) ∈ 𝓝 (y, (0 : 𝔼 →L[ℝ] ℝ)) :=
    ((hF.lag α p).isOpen.prod isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩
  have hXd : HasFDerivAt (chartMap (n := n) (ι := ι) F α p) (fderiv ℝ (chartMap (n := n) (ι := ι) F α p) y) y :=
    (((hF.lag α p).smooth.contDiffAt ((hF.lag α p).isOpen.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
  have hcd : DifferentiableAt ℝ (coefChart (n := n) A F S α p) (y, 0) :=
    ((contDiffOn_coefChart hA hF hS α p).contDiffAt hU).differentiableAt (by simp)
  have hc1 : HasFDerivAt (fun y' : 𝔼 => coefChart (n := n) A F S α p (y', 0)) (0 : 𝔼 →L[ℝ] (S.K → ℝ)) y := by
    have : (fun y' : 𝔼 => coefChart (n := n) A F S α p (y', 0)) = fun _ => 0 := by
      funext y'; simp [coefChart]
    rw [this]; exact hasFDerivAt_const 0 y
  have hc2 : HasFDerivAt (fun ξ : 𝔼 →L[ℝ] ℝ => coefChart (n := n) A F S α p (y, ξ))
      ((coefLS S p (F ((chart 𝔼 α).symm y))).comp (fibVec (n := n) A F α p y)) 0 := by
    have : (fun ξ : 𝔼 →L[ℝ] ℝ => coefChart (n := n) A F S α p (y, ξ)) =
        (coefLS S p (F ((chart 𝔼 α).symm y))).comp (fibVec (n := n) A F α p y) := by
      funext ξ
      simp only [coefChart, hsymm]
      rfl
    rw [this]; exact ContinuousLinearMap.hasFDerivAt _
  have hHf := (hXd.comp (y, (0 : 𝔼 →L[ℝ] ℝ)) hasFDerivAt_fst).prodMk (hasFDerivAt_of_partials hcd hc1 hc2)
  have hH0 : ((chartMap (n := n) (ι := ι) F α p (y, (0 : 𝔼 →L[ℝ] ℝ)).1, coefChart (n := n) A F S α p (y, 0)) : 𝕍 × (S.K → ℝ)) =
      (chartMap (n := n) (ι := ι) F α p y, 0) := Prod.ext rfl (by simp [coefChart])
  rw [← hH0] at hGf
  have hcomp := hGf.comp (y, (0 : 𝔼 →L[ℝ] ℝ)) hHf
  have hev : chart 𝕍 p ∘ Φ₀ (n := n) A F S α =ᶠ[𝓝 (y, 0)]
      (fun z : 𝕍 × (S.K → ℝ) => chart 𝕍 p (S.e ((chart 𝕍 p).symm z.1) z.2)) ∘
        (fun q : 𝔼 × (𝔼 →L[ℝ] ℝ) => (chartMap (n := n) (ι := ι) F α p q.1, coefChart (n := n) A F S α p q)) := by
    filter_upwards [hU] with q hq
    show chart 𝕍 p (Φ₀ (n := n) A F S α q) = chart 𝕍 p (S.e ((chart 𝕍 p).symm (chartMap (n := n) (ι := ι) F α p q.1))
      (coefChart (n := n) A F S α p q))
    rw [chart_symm_chartMap hq.1, ← coefChart_eq hA hF hS hq.1]
    rfl
  refine (hcomp.congr_of_eventuallyEq hev).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply, zero_add,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  rw [coefLS_sum hS hFx]

/-! ### Naturality under the cotangent lifts of the changes of chart of `M` -/

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

/-- **The fibre vector is intrinsic**: under the change of chart `τ = transition α β` of `M` and the cotangent
lift `ξ ↦ ξ ∘ (Dτ)⁻¹`, it does not change. -/
theorem fibVec_natural (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) {α β : M} {p : N} {y : 𝔼}
    (hy : y ∈ chartDomF (n := n) (ι := ι) F α p) (hyo : y ∈ overlap 𝔼 α β) (ξ : 𝔼 →L[ℝ] ℝ) :
    fibVec (n := n) A F β p (transition 𝔼 α β y)
        (ξ.comp (ContinuousLinearMap.inverse (fderiv ℝ (transition 𝔼 α β) y))) =
      fibVec (n := n) A F α p y ξ := by
  have hN : IsOpen (overlap 𝔼 α β ∩ chartDomF (n := n) (ι := ι) F α p) := (isOpen_overlap α β).inter (hF.lag α p).isOpen
  have hsymm : ∀ z ∈ overlap 𝔼 α β, (chart 𝔼 β).symm (transition 𝔼 α β z) = (chart 𝔼 α).symm z :=
    fun z hz => (chart 𝔼 β).left_inv hz.2
  have hmaps : ∀ z ∈ overlap 𝔼 α β ∩ chartDomF (n := n) (ι := ι) F α p, transition 𝔼 α β z ∈ chartDomF (n := n) (ι := ι) F β p :=
    fun z hz => by
      refine ⟨mapsTo_transition α β hz.1, ?_⟩
      show F ((chart 𝔼 β).symm (transition 𝔼 α β z)) ∈ (chart 𝕍 p).source
      rw [hsymm z hz.1]
      exact hz.2.2
  have heq : chartMap (n := n) (ι := ι) F α p =ᶠ[𝓝 y] chartMap (n := n) (ι := ι) F β p ∘ transition 𝔼 α β := by
    filter_upwards [hN.mem_nhds ⟨hyo, hy⟩] with z hz
    show chart 𝕍 p (F ((chart 𝔼 α).symm z)) = chart 𝕍 p (F ((chart 𝔼 β).symm (transition 𝔼 α β z)))
    rw [hsymm z hz.1]
  obtain ⟨e, he⟩ := exists_equiv_fderiv_transition hyo
  have hdet : IsUnit (jacW (transition 𝔼 α β) y).det := by
    rw [iv_det_jac]; exact isUnit_iff_ne_zero.2 (cd_det_ne_zero e he)
  have hξ : xiV ξ = (jacW (transition 𝔼 α β) y)ᵀ *ᵥ
      xiV (ξ.comp (ContinuousLinearMap.inverse (fderiv ℝ (transition 𝔼 α β) y))) := by
    funext b
    simp only [xiV, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← he, ContinuousLinearMap.inverse_equiv]
    have h1 : ξ (ebn b) = (ξ.comp (e.symm : 𝔼 →L[ℝ] 𝔼)) (e (ebn b)) := by simp
    rw [h1, iv_lin_expand (ξ.comp (e.symm : 𝔼 →L[ℝ] 𝔼)) (e (ebn b))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    congr 1
    show (e (ebn b)) i = fderiv ℝ (transition 𝔼 α β) y (ebW b) i
    rw [← he]
    rfl
  unfold fibVec
  rw [fibW_congr heq]
  exact (fibW_comp (hF.lag β p).isOpen (hF.lag β p).smooth hN
    ((contDiffOn_transition α β).mono inter_subset_left) hmaps ⟨hyo, hy⟩ hdet ξ _ hξ).symm

theorem coefF_cotLift (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) {α β : M} {q : 𝔼 × (𝔼 →L[ℝ] ℝ)}
    (hqo : q.1 ∈ overlap 𝔼 α β) :
    coefF (n := n) A F S β (cotLift (transition 𝔼 α β) q) = coefF (n := n) A F S α q := by
  have hx : (chart 𝔼 β).symm (transition 𝔼 α β q.1) = (chart 𝔼 α).symm q.1 := (chart 𝔼 β).left_inv hqo.2
  have hy := mem_chartDomF_self (ι := ι) (F := F) hqo.1
  simp only [coefF, cotLift_fst, hx]
  rw [show (cotLift (transition 𝔼 α β) q).2 =
      q.2.comp (ContinuousLinearMap.inverse (fderiv ℝ (transition 𝔼 α β) q.1)) from rfl,
    fibVec_natural hA hF hy hqo]

/-- (d) **Naturality of the first guess** under the cotangent lifts of the changes of chart of `M`. -/
theorem Φ₀_natural (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) {α β : M} {q : 𝔼 × (𝔼 →L[ℝ] ℝ)}
    (hq : q ∈ dom0 (n := n) A F S α) (hqo : q.1 ∈ overlap 𝔼 α β) :
    cotLift (transition 𝔼 α β) q ∈ dom0 (n := n) A F S β ∧
      Φ₀ (n := n) A F S β (cotLift (transition 𝔼 α β) q) = Φ₀ (n := n) A F S α q := by
  have hx : (chart 𝔼 β).symm (transition 𝔼 α β q.1) = (chart 𝔼 α).symm q.1 := (chart 𝔼 β).left_inv hqo.2
  refine ⟨⟨mapsTo_transition α β hqo, ?_⟩, ?_⟩
  · rw [coefF_cotLift hA hF hqo]; exact hq.2
  · simp only [Φ₀, cotLift_fst, hx, coefF_cotLift hA hF hqo]

end Maps

/-- info: 'CWFlow.AK.Φ₀_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Φ₀_natural

/-- info: 'CWFlow.AK.hasFDerivAt_Φ₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasFDerivAt_Φ₀

end CWFlow.AK
