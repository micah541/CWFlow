import CWFlow.AK.GraphOp
import CWFlow.AK.InvarianceTarget
import CWFlow.AK.InvarianceDiv
import CWFlow.Weinstein.Glue
import CWFlow.Weinstein.Global

/-!
# Darboux data on the cotangent charts of a manifold (blueprint §3, the scalar equation)

After the Weinstein pullback, the ambient almost Kähler manifold enters the scalar equation only through Darboux
data on the cotangent charts of the source manifold `M`: for each chart `α` of `M`, the pullback
`Ψ_α*(h, J, ω)` of the ambient structure by the Weinstein map `Ψ_α` of the chart, on a neighbourhood `O α` of the
zero section in `T*(chart α) ≅ ℝⁿ × ℝⁿ`. Since `Ψ_β ∘ cotLift τ_{αβ} = Ψ_α` on overlaps, these data are compatible
under the cotangent lifts of the changes of chart.

* `toW (y, ξ) = (y, ξ(e_·)) = graphPt y ξ` identifies cotangent coordinates `𝔼 × 𝔼*` with `𝕎 = ℝⁿ × ℝⁿ`
  (`toWL`, a continuous linear equivalence, inverse `fromW`).
* `cotW α β = toW ∘ cotLift (transition α β) ∘ fromW`, the cotangent lift of the change of chart, on `𝕎`;
  `ovW O α β` the open set where it relates `O α` to `O β`.
* `CotDarboux`, `IsCotDarboux`: the data and their axioms.
* The graph `graphH f_α` of the chart representative `f_α` of a function `f : M → ℝ` is mapped by `cotW α β` to
  `graphH f_β ∘ τ` (`cotW_graphH`); hence (`potH_graphH_transition`, `gH_graphH_transition`) the potential of the
  graph is independent of the chart, and the induced metric transforms as `g_α = Aᵀ g_β A`, `A = Dτ`.
* Locality: `potH_congr`, `gH_congr` (the geometry of `X` at `x` depends only on the germ of `X` at `x`).

Helpers are prefixed `cd_`.
-/

open Set Filter
open scoped ContDiff Matrix Topology Manifold

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-! ### Locality of the geometry of an immersion -/

section congr

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : AKData ι}
  {X X' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ (Fin n)}

theorem dXi_congr (h : X =ᶠ[𝓝 x] X') : dXi X x = dXi X' x := by
  funext a i
  simp only [dXi, h.fderiv_eq]

theorem ddXi_congr (h : X =ᶠ[𝓝 x] X') : ddXi X x = ddXi X' x := by
  funext a b i
  simp only [ddXi, h.fderiv.fderiv_eq]

theorem gH_congr (h : X =ᶠ[𝓝 x] X') : gH d X x = gH d X' x := by
  funext a b
  simp only [gH, h.eq_of_nhds, dXi_congr h]

theorem BH_congr (h : X =ᶠ[𝓝 x] X') : BH d X x = BH d X' x := by
  funext a b k
  simp only [BH, h.eq_of_nhds, dXi_congr h, ddXi_congr h]

theorem CH_congr (h : X =ᶠ[𝓝 x] X') : CH d X x = CH d X' x := by
  funext a b c
  simp only [CH, h.eq_of_nhds, dXi_congr h, BH_congr h]

theorem muH_congr (h : X =ᶠ[𝓝 x] X') : muH d X x = muH d X' x := by
  funext c
  simp only [muH, gH_congr h, CH_congr h]

theorem volH_congr (h : X =ᶠ[𝓝 x] X') : volH d X x = volH d X' x := by
  simp only [volH, gH_congr h]

/-- **Locality**: the potential of `X` at `x` depends only on the germ of `X` at `x`. -/
theorem potH_congr (h : X =ᶠ[𝓝 x] X') : potH d X x = potH d X' x := by
  unfold potH
  rw [volH_congr h]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hev : (fun x' => volH d X x' * ∑ b, (gH d X x')⁻¹ a b * muH d X x' b) =ᶠ[𝓝 x]
      fun x' => volH d X' x' * ∑ b, (gH d X' x')⁻¹ a b * muH d X' x' b := by
    filter_upwards [h.eventuallyEq_nhds] with x' hx'
    rw [volH_congr hx', gH_congr hx', muH_congr hx']
  rw [hev.fderiv_eq]

end congr

/-! ### Restriction of almost Kähler data, invertible Jacobians -/

theorem cd_isAK_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {d : AKData ι}
    {O O' : Set (EuclideanSpace ℝ ι)} (hd : IsAK d O) (hO' : IsOpen O') (hsub : O' ⊆ O) : IsAK d O' where
  isOpen := hO'
  smooth_h i j := (hd.smooth_h i j).mono hsub
  smooth_J i j := (hd.smooth_J i j).mono hsub
  smooth_om i j := (hd.smooth_om i j).mono hsub
  h_symm y hy := hd.h_symm y (hsub hy)
  h_pos y hy := hd.h_pos y (hsub hy)
  J_sq y hy := hd.J_sq y (hsub hy)
  h_J y hy := hd.h_J y (hsub hy)
  om_eq y hy := hd.om_eq y (hsub hy)
  closed y hy := hd.closed y (hsub hy)

/-- A map whose derivative is invertible has an invertible Jacobian matrix. -/
theorem cd_jacW_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    (e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (he : (e : _ →L[ℝ] _) = fderiv ℝ T y) :
    ∃ B : Matrix ι ι ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1 := by
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  have hM : ∀ L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
      LinearMap.toMatrix b b (L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = fun j i => L (ebW i) j := by
    intro L
    ext j i
    simp [LinearMap.toMatrix_apply, b]
  have hJ : jacW T y = LinearMap.toMatrix b b
      (((e : _ →L[ℝ] _) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →ₗ[ℝ] _) := by
    rw [hM, he]
    rfl
  refine ⟨LinearMap.toMatrix b b
    (((e.symm : _ →L[ℝ] _) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →ₗ[ℝ] _),
    ?_, ?_⟩
  · rw [hJ, ← LinearMap.toMatrix_mul]
    convert LinearMap.toMatrix_one b
    ext v
    simp
  · rw [hJ, ← LinearMap.toMatrix_mul]
    convert LinearMap.toMatrix_one b
    ext v
    simp

theorem cd_det_ne_zero {τ : 𝔼 → 𝔼} {y : 𝔼} (e : 𝔼 ≃L[ℝ] 𝔼) (he : (e : 𝔼 →L[ℝ] 𝔼) = fderiv ℝ τ y) :
    (fderiv ℝ τ y).det ≠ 0 := by
  rw [← he]
  exact (LinearEquiv.isUnit_det' (e : 𝔼 ≃L[ℝ] 𝔼).toLinearEquiv).ne_zero

/-! ### Cotangent coordinates as points of `𝕎` -/

/-- Cotangent coordinates `(y, ξ) ∈ 𝔼 × 𝔼*` as the point `(y, ξ(e_·))` of `𝕎 = ℝⁿ × ℝⁿ`. -/
noncomputable def toW (q : 𝔼 × (𝔼 →L[ℝ] ℝ)) : 𝕎 := graphPt q.1 q.2

/-- The inverse of `toW`: `(y, η) ↦ (y, Σₐ ηₐ dxᵃ)`. -/
noncomputable def fromW (w : 𝕎) : 𝔼 × (𝔼 →L[ℝ] ℝ) :=
  (WithLp.toLp 2 (fun a => w (Sum.inl a)), ∑ a, w (Sum.inr a) • EuclideanSpace.proj a)

theorem graphH_eq_toW (φ : 𝔼 → ℝ) (x : 𝔼) : graphH φ x = toW (x, fderiv ℝ φ x) := rfl

theorem cd_expand (v : 𝔼) : v = ∑ a, v a • ebn a := by
  ext j
  simp [Pi.single_apply]

theorem fromW_toW (q : 𝔼 × (𝔼 →L[ℝ] ℝ)) : fromW (toW q) = q := by
  obtain ⟨y, ξ⟩ := q
  refine Prod.ext ?_ ?_
  · ext a
    simp [fromW, toW, graphPt]
  · ext v
    simp only [fromW, toW, graphPt]
    conv_rhs => rw [cd_expand v]
    simp [map_sum, map_smul, mul_comm]

theorem toW_fromW (w : 𝕎) : toW (fromW w) = w := by
  ext (i | i) <;> simp [fromW, toW, graphPt, PiLp.single_apply]

/-- `toW` as a continuous linear map. -/
noncomputable def toWL' : (𝔼 × (𝔼 →L[ℝ] ℝ)) →L[ℝ] 𝕎 := horL.coprod vertL

theorem toWL'_apply (q : 𝔼 × (𝔼 →L[ℝ] ℝ)) : toWL' q = toW q := by
  simp [toWL', toW, graphPt_eq]

/-- `fromW` as a continuous linear map. -/
noncomputable def fromWL' : 𝕎 →L[ℝ] (𝔼 × (𝔼 →L[ℝ] ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fromW
      map_add' := fun w w' => by
        refine Prod.ext ?_ ?_
        · ext a
          simp [fromW]
        · simp [fromW, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        refine Prod.ext ?_ ?_
        · ext a
          simp [fromW]
        · simp [fromW, Finset.smul_sum, smul_smul] }

theorem fromWL'_apply (w : 𝕎) : fromWL' w = fromW w := rfl

/-- `toW` as a continuous linear equivalence. -/
noncomputable def toWL : (𝔼 × (𝔼 →L[ℝ] ℝ)) ≃L[ℝ] 𝕎 :=
  ContinuousLinearEquiv.equivOfInverse toWL' fromWL'
    (fun q => by rw [toWL'_apply, fromWL'_apply, fromW_toW])
    (fun w => by rw [fromWL'_apply, toWL'_apply, toW_fromW])

@[simp] theorem toWL_apply (q : 𝔼 × (𝔼 →L[ℝ] ℝ)) : toWL q = toW q := toWL'_apply q

@[simp] theorem toWL_symm_apply (w : 𝕎) : toWL.symm w = fromW w := rfl

theorem contDiff_toW : ContDiff ℝ ∞ (toW (n := n)) := by
  have h : (toW (n := n)) = ⇑(toWL (n := n)) := funext fun q => (toWL_apply q).symm
  rw [h]
  exact toWL.contDiff

theorem contDiff_fromW : ContDiff ℝ ∞ (fromW (n := n)) := by
  have h : (fromW (n := n)) = ⇑(toWL (n := n)).symm := funext fun w => (toWL_symm_apply w).symm
  rw [h]
  exact toWL.symm.contDiff

/-! ### The cotangent lift of a change of chart, on `𝕎` -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The cotangent lift `(y, ξ) ↦ (τ y, ξ ∘ (Dτ y)⁻¹)` of the change of chart `τ = transition α β`, read on `𝕎`. -/
noncomputable def cotW (α β : M) : 𝕎 → 𝕎 := toW ∘ cotLift (transition 𝔼 α β) ∘ fromW

/-- The set of points of `O α` over the overlap of the charts that `cotW α β` maps into `O β`. -/
def ovW (O : M → Set 𝕎) (α β : M) : Set 𝕎 :=
  {w | w ∈ O α ∧ (fromW w).1 ∈ overlap 𝔼 α β ∧ cotW α β w ∈ O β}

variable (n M) in
/-- Darboux data on the cotangent charts of `M`: for each chart `α`, an open set `O α ⊆ 𝕎 ≅ T*(chart α)` and
almost Kähler data `d α` on it. -/
structure CotDarboux where
  /-- the domain of the data in the cotangent chart at `α`, a neighbourhood of the zero section -/
  O : M → Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))
  /-- the almost Kähler data in the cotangent chart at `α` -/
  d : M → AKData (Fin n ⊕ Fin n)

/-- The axioms of Darboux data on the cotangent charts. Geometrically, `d α = Ψ_α*(h, J, ω)` is the pullback of
the ambient almost Kähler structure by the Weinstein map `Ψ_α : O α → X` of the chart `α` (a symplectic local
diffeomorphism with `Ψ_α(y, 0) = F(chart α⁻¹ y)`, defined near the zero section), read through `toW`:
* `darboux`: `Ψ_α` is symplectic, so `Ψ_α*ω = ω_can`, and the pullback is almost Kähler, i.e. Darboux data;
* `zero_mem`: `O α` contains the zero section over the chart;
* `compat`: the Weinstein maps are natural, `Ψ_β ∘ cotLift τ_{αβ} = Ψ_α` where both sides are defined, so
  `d α = (cotW α β)* (d β)` on `ovW O α β`. -/
structure IsCotDarboux (D : CotDarboux n M) : Prop where
  darboux : ∀ α, IsDarboux (D.d α) (D.O α)
  zero_mem : ∀ α, ∀ y ∈ (chart 𝔼 α).target, graphPt y 0 ∈ D.O α
  compat : ∀ α β, IsPullback (D.d α) (D.d β) (cotW α β) (ovW D.O α β)

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

theorem cd_contDiffAt_transition {α β : M} {y : 𝔼} (hy : y ∈ overlap 𝔼 α β) :
    ContDiffAt ℝ ∞ (transition 𝔼 α β) y :=
  (contDiffOn_transition (E := 𝔼) α β).contDiffAt ((isOpen_overlap (E := 𝔼) α β).mem_nhds hy)

theorem contDiffAt_cotW {α β : M} {w : 𝕎} (hw : (fromW w).1 ∈ overlap 𝔼 α β) :
    ContDiffAt ℝ ∞ (cotW α β) w := by
  obtain ⟨e, he⟩ := exists_equiv_fderiv_transition hw
  have hc := contDiffAt_cotLift (q := fromW w) (cd_contDiffAt_transition hw) he
  exact contDiff_toW.contDiffAt.comp w (hc.comp w contDiff_fromW.contDiffAt)

theorem exists_equiv_fderiv_cotW {α β : M} {w : 𝕎} (hw : (fromW w).1 ∈ overlap 𝔼 α β) :
    ∃ e : 𝕎 ≃L[ℝ] 𝕎, (e : 𝕎 →L[ℝ] 𝕎) = fderiv ℝ (cotW α β) w := by
  obtain ⟨e, he⟩ := exists_equiv_fderiv_transition hw
  have hτ := cd_contDiffAt_transition hw
  obtain ⟨e', he'⟩ := exists_equiv_fderiv_cotLift (q := fromW w) hτ he
  have hc : HasFDerivAt (cotLift (transition 𝔼 α β)) (fderiv ℝ (cotLift (transition 𝔼 α β)) (fromW w))
      (toWL.symm w) :=
    ((contDiffAt_cotLift (q := fromW w) hτ he).differentiableAt (by simp)).hasFDerivAt
  have h := (toWL.hasFDerivAt (x := cotLift (transition 𝔼 α β) (toWL.symm w))).comp w
    (hc.comp w toWL.symm.hasFDerivAt)
  have hf : (⇑toWL ∘ cotLift (transition 𝔼 α β) ∘ ⇑toWL.symm) = cotW (n := n) α β := by
    funext v
    simp [cotW]
  rw [hf] at h
  refine ⟨(toWL.symm.trans e').trans toWL, ?_⟩
  rw [h.fderiv, ← he']
  ext v
  simp

theorem isOpen_ovW {O : M → Set 𝕎} (hO : ∀ α, IsOpen (O α)) (α β : M) : IsOpen (ovW O α β) := by
  have hS : IsOpen (O α ∩ fromW ⁻¹' {q | q.1 ∈ overlap 𝔼 α β}) :=
    (hO α).inter ((isOpen_overlap (E := 𝔼) α β).preimage (continuous_fst.comp contDiff_fromW.continuous))
  have hc : ContinuousOn (cotW α β) (O α ∩ fromW ⁻¹' {q | q.1 ∈ overlap 𝔼 α β}) :=
    fun w hw => (contDiffAt_cotW hw.2).continuousAt.continuousWithinAt
  have h := hc.isOpen_inter_preimage hS (hO β)
  have he : ovW O α β = (O α ∩ fromW ⁻¹' {q | q.1 ∈ overlap 𝔼 α β}) ∩ cotW α β ⁻¹' O β := by
    ext w
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [he]
  exact h

/-! ### The graph of a function under a change of chart -/

theorem contDiffOn_graphH {U : Set 𝔼} (hU : IsOpen U) {φ : 𝔼 → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) :
    ContDiffOn ℝ ∞ (graphH φ) U :=
  fun x hx => (go_cd_graph (hφ.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt

theorem cd_cotLift_fderiv {τ : 𝔼 → 𝔼} {φ ψ : 𝔼 → ℝ} {w : 𝔼} (hτd : DifferentiableAt ℝ τ w)
    (e : 𝔼 ≃L[ℝ] 𝔼) (he : (e : 𝔼 →L[ℝ] 𝔼) = fderiv ℝ τ w) (hψ : DifferentiableAt ℝ ψ (τ w))
    (hφ : φ =ᶠ[𝓝 w] ψ ∘ τ) : cotLift τ (w, fderiv ℝ φ w) = (τ w, fderiv ℝ ψ (τ w)) := by
  have hD : fderiv ℝ φ w = (fderiv ℝ ψ (τ w)).comp (fderiv ℝ τ w) := by
    rw [hφ.fderiv_eq, fderiv_comp w hψ hτd]
  simp only [cotLift]
  rw [hD, ← he, ContinuousLinearMap.inverse_equiv]
  refine Prod.ext rfl ?_
  ext v
  simp

/-- The cotangent lift of the change of chart maps the graph of `f_α` to the graph of `f_β`:
`cotW α β (graphH f_α w) = graphH f_β (τ w)`, since `f_α = f_β ∘ τ` on the overlap. -/
theorem cotW_graphH {f : M → ℝ} (hf : ∀ α, ContDiffOn ℝ ∞ (chartRep 𝔼 f α) (chart 𝔼 α).target)
    {α β : M} {w : 𝔼} (hw : w ∈ overlap 𝔼 α β) :
    cotW α β (graphH (chartRep 𝔼 f α) w) = graphH (chartRep 𝔼 f β) (transition 𝔼 α β w) := by
  obtain ⟨e, he⟩ := exists_equiv_fderiv_transition hw
  have hτd : DifferentiableAt ℝ (transition 𝔼 α β) w :=
    (cd_contDiffAt_transition hw).differentiableAt (by simp)
  have hψ : DifferentiableAt ℝ (chartRep 𝔼 f β) (transition 𝔼 α β w) :=
    ((hf β).contDiffAt ((isOpen_chart_target (E := 𝔼) β).mem_nhds
      (mapsTo_transition (E := 𝔼) α β hw))).differentiableAt (by simp)
  have hφ : chartRep 𝔼 f α =ᶠ[𝓝 w] chartRep 𝔼 f β ∘ transition 𝔼 α β := by
    filter_upwards [(isOpen_overlap (E := 𝔼) α β).mem_nhds hw] with z hz
    exact chartRep_transition f hz
  simp only [cotW, Function.comp_apply, graphH_eq_toW, fromW_toW]
  rw [cd_cotLift_fderiv hτd e he hψ hφ]

theorem cotW_graphH_eventually {f : M → ℝ} (hf : ∀ α, ContDiffOn ℝ ∞ (chartRep 𝔼 f α) (chart 𝔼 α).target)
    {α β : M} {y : 𝔼} (hy : y ∈ overlap 𝔼 α β) :
    cotW α β ∘ graphH (chartRep 𝔼 f α) =ᶠ[𝓝 y] graphH (chartRep 𝔼 f β) ∘ transition 𝔼 α β := by
  filter_upwards [(isOpen_overlap (E := 𝔼) α β).mem_nhds hy] with w hw
  exact cotW_graphH hf hw

section transition

variable {D : CotDarboux n M} (hD : IsCotDarboux D) {f : M → ℝ}
  (hf : ∀ α, ContDiffOn ℝ ∞ (chartRep (EuclideanSpace ℝ (Fin n)) f α)
    (chart (EuclideanSpace ℝ (Fin n)) α).target)
include hD hf

/-- The open set of the chart at `β` where the graph of `f_β` lies in `O β`. -/
theorem cd_isOpen_U (β : M) :
    IsOpen ((chart 𝔼 β).target ∩ graphH (chartRep 𝔼 f β) ⁻¹' D.O β) :=
  (contDiffOn_graphH (isOpen_chart_target (E := 𝔼) β) (hf β)).continuousOn.isOpen_inter_preimage
    (isOpen_chart_target (E := 𝔼) β) (hD.darboux β).isOpen

/-- A neighbourhood of `y` in the overlap on which everything is defined. -/
theorem cd_exists_nbhd {α β : M} {y : 𝔼} (hy : y ∈ overlap 𝔼 α β)
    (hα : graphH (chartRep 𝔼 f α) y ∈ D.O α)
    (hβ : graphH (chartRep 𝔼 f β) (transition 𝔼 α β y) ∈ D.O β) :
    ∃ N : Set 𝔼, IsOpen N ∧ y ∈ N ∧ N ⊆ overlap 𝔼 α β ∧
      MapsTo (transition 𝔼 α β) N ((chart 𝔼 β).target ∩ graphH (chartRep 𝔼 f β) ⁻¹' D.O β) ∧
      ∀ w ∈ N, graphH (chartRep 𝔼 f α) w ∈ ovW D.O α β := by
  have hN1 : IsOpen (overlap 𝔼 α β ∩ transition 𝔼 α β ⁻¹'
      ((chart 𝔼 β).target ∩ graphH (chartRep 𝔼 f β) ⁻¹' D.O β)) :=
    (contDiffOn_transition (E := 𝔼) α β).continuousOn.isOpen_inter_preimage
      (isOpen_overlap (E := 𝔼) α β) (cd_isOpen_U hD hf β)
  have hgc : ContinuousOn (graphH (chartRep 𝔼 f α)) (overlap 𝔼 α β ∩ transition 𝔼 α β ⁻¹'
      ((chart 𝔼 β).target ∩ graphH (chartRep 𝔼 f β) ⁻¹' D.O β)) :=
    ((contDiffOn_graphH (isOpen_chart_target (E := 𝔼) α) (hf α)).continuousOn).mono
      fun w hw => overlap_subset (E := 𝔼) α β hw.1
  refine ⟨_, hgc.isOpen_inter_preimage hN1 (hD.darboux α).isOpen,
    ⟨⟨hy, mapsTo_transition (E := 𝔼) α β hy, hβ⟩, hα⟩, fun w hw => hw.1.1, fun w hw => hw.1.2, ?_⟩
  intro w hw
  refine ⟨hw.2, ?_, ?_⟩
  · rw [graphH_eq_toW, fromW_toW]
    exact hw.1.1
  · rw [cotW_graphH hf hw.1.1]
    exact hw.1.2.2

/-- **The potential of the graph of a function does not depend on the chart.** -/
theorem potH_graphH_transition {α β : M} {y : 𝔼} (hy : y ∈ overlap 𝔼 α β)
    (hα : graphH (chartRep 𝔼 f α) y ∈ D.O α)
    (hβ : graphH (chartRep 𝔼 f β) (transition 𝔼 α β y) ∈ D.O β) :
    potH (D.d α) (graphH (chartRep 𝔼 f α)) y =
      potH (D.d β) (graphH (chartRep 𝔼 f β)) (transition 𝔼 α β y) := by
  obtain ⟨N, hN, hyN, hNov, hmaps, hNW⟩ := cd_exists_nbhd hD hf hy hα hβ
  have hNt : N ⊆ (chart 𝔼 α).target := fun w hw => overlap_subset (E := 𝔼) α β (hNov hw)
  have hdα : IsAK (D.d α) (ovW D.O α β) :=
    cd_isAK_mono (hD.darboux α).toIsAK (isOpen_ovW (fun γ => (hD.darboux γ).isOpen) α β)
      fun w hw => hw.1
  have hT : ContDiffOn ℝ ∞ (cotW α β) (ovW D.O α β) :=
    fun w hw => (contDiffAt_cotW hw.2.1).contDiffWithinAt
  have hinv : ∀ w ∈ ovW D.O α β, ∃ B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      B * jacW (cotW α β) w = 1 ∧ jacW (cotW α β) w * B = 1 := by
    intro w hw
    obtain ⟨e, he⟩ := exists_equiv_fderiv_cotW hw.2.1
    exact cd_jacW_inv e he
  have hXα : IsLagH (D.d α) (graphH (chartRep 𝔼 f α)) N :=
    isLagH_graphH (hD.darboux α) hN ((hf α).mono hNt) fun w hw => (hNW w hw).1
  have hU := cd_isOpen_U hD hf β
  have hXβ : IsLagH (D.d β) (graphH (chartRep 𝔼 f β))
      ((chart 𝔼 β).target ∩ graphH (chartRep 𝔼 f β) ⁻¹' D.O β) :=
    isLagH_graphH (hD.darboux β) hU ((hf β).mono inter_subset_left) fun w hw => hw.2
  have h1 := potH_target hdα (hD.darboux β).toIsAK hT (fun w hw => hw.2.2) (hD.compat α β) hinv hXα hNW hyN
  have h2 := potH_congr (d := D.d β) (cotW_graphH_eventually hf hy)
  have h3 := potH_comp (hD.darboux β).toIsAK hXβ (fun w hw => hw.2) hN
    ((contDiffOn_transition (E := 𝔼) α β).mono hNov) hmaps
    (fun z hz => by
      obtain ⟨e, he⟩ := exists_equiv_fderiv_transition (hNov hz)
      exact cd_det_ne_zero e he) hyN
  rw [← h1, h2, h3]

/-- **The induced metric of the graph of a function transforms as a metric:** `g_α = Aᵀ g_β A`, `A = Dτ`. -/
theorem gH_graphH_transition {α β : M} {y : 𝔼} (hy : y ∈ overlap 𝔼 α β)
    (hα : graphH (chartRep 𝔼 f α) y ∈ D.O α)
    (hβ : graphH (chartRep 𝔼 f β) (transition 𝔼 α β y) ∈ D.O β) :
    gH (D.d α) (graphH (chartRep 𝔼 f α)) y =
      (jacW (transition 𝔼 α β) y)ᵀ * gH (D.d β) (graphH (chartRep 𝔼 f β)) (transition 𝔼 α β y) *
        jacW (transition 𝔼 α β) y := by
  obtain ⟨N, hN, hyN, hNov, hmaps, hNW⟩ := cd_exists_nbhd hD hf hy hα hβ
  have hNt : N ⊆ (chart 𝔼 α).target := fun w hw => overlap_subset (E := 𝔼) α β (hNov hw)
  have hT : ContDiffOn ℝ ∞ (cotW α β) (ovW D.O α β) :=
    fun w hw => (contDiffAt_cotW hw.2.1).contDiffWithinAt
  have hU := cd_isOpen_U hD hf β
  have h1 := gH_target (isOpen_ovW (fun γ => (hD.darboux γ).isOpen) α β) hT (hD.compat α β) hN
    (contDiffOn_graphH hN ((hf α).mono hNt)) hNW hyN
  have h2 := gH_congr (d := D.d β) (cotW_graphH_eventually hf hy)
  have h3 := gH_comp (D.d β) hU (contDiffOn_graphH hU ((hf β).mono inter_subset_left)) hN
    ((contDiffOn_transition (E := 𝔼) α β).mono hNov) hmaps hyN
  rw [← h1, h2, h3]

end transition

/-! ### The metric and cometric of a graph -/

theorem gH_graphH_eq_gD (d : AKData (Fin n ⊕ Fin n)) {φ : 𝔼 → ℝ} {x : 𝔼} (hφ : ContDiffAt ℝ ∞ φ x) :
    gH d (graphH φ) x = gD d (x, fderiv ℝ φ x, iteratedFDeriv ℝ 2 φ x) := by
  rw [pj_gH_eq]
  unfold jet2
  rw [iter1_graphH hφ]
  rfl

/-- Matrix algebra for the transformation of the cometric: if `A gα⁻¹ Aᵀ = gβ⁻¹` (`A = Dτ`), then
`Dτ (gα⁻¹ (η ∘ Dτ)) = gβ⁻¹ η`. -/
theorem cd_cometric_alg (τ : 𝔼 → 𝔼) (y : 𝔼) (gα gβ : Matrix (Fin n) (Fin n) ℝ)
    (hk : ∀ a' b', ∑ a, ∑ b, jacW τ y a' a * gα⁻¹ a b * jacW τ y b' b = gβ⁻¹ a' b') (η : 𝔼 →L[ℝ] ℝ) :
    fderiv ℝ τ y (∑ a, ∑ b, (gα⁻¹ a b * (η.comp (fderiv ℝ τ y)) (ebn b)) • ebn a) =
      ∑ a', ∑ b', (gβ⁻¹ a' b' * η (ebn b')) • ebn a' := by
  have hη : ∀ b, η (fderiv ℝ τ y (ebn b)) = ∑ b', jacW τ y b' b * η (ebn b') := by
    intro b
    conv_lhs => rw [cd_expand (fderiv ℝ τ y (ebn b))]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  have hc : ∀ (c : Fin n → ℝ) (k : Fin n), (∑ a', c a' • ebn a') k = c k := by
    intro c k
    simp [Pi.single_apply]
  ext k
  have hL : (fderiv ℝ τ y (∑ a, ∑ b, (gα⁻¹ a b * (η.comp (fderiv ℝ τ y)) (ebn b)) • ebn a)) k =
      ∑ a, ∑ b, gα⁻¹ a b * (∑ b', jacW τ y b' b * η (ebn b')) * jacW τ y k a := by
    show EuclideanSpace.proj k (fderiv ℝ τ y (∑ a, ∑ b, (gα⁻¹ a b * (η.comp (fderiv ℝ τ y)) (ebn b)) •
      ebn a)) = _
    simp only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply, hη]
    rfl
  have hR : (∑ a', ∑ b', (gβ⁻¹ a' b' * η (ebn b')) • ebn a') k = ∑ b', gβ⁻¹ k b' * η (ebn b') := by
    rw [show (∑ a', ∑ b', (gβ⁻¹ a' b' * η (ebn b')) • ebn a') =
        ∑ a', (∑ b', gβ⁻¹ a' b' * η (ebn b')) • ebn a' from
      Finset.sum_congr rfl fun a' _ => (Finset.sum_smul ..).symm]
    exact hc _ k
  rw [hL, hR]
  simp only [← hk, Finset.sum_mul, Finset.mul_sum]
  rw [iv_s312]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end CWFlow.AK
