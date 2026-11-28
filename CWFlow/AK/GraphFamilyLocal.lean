import CWFlow.AK.ChartOp
import CWFlow.AK.Manifold
import CWFlow.AK.WeinsteinAKData
import CWFlow.AK.Decomp

/-!
# The graph of an exact form in the Weinstein charts, as a map into `N` (tier 2, blueprint §`s:sec3`, E2)

Let `Ψ` be a Weinstein family (`IsWeinsteinFamily A F D Ψ`, `AK/Manifold.lean`) over Darboux data `D` on the
cotangent charts of `M`, and `f : M → ℝ` smooth. The chart `α` *covers* `x` (`CoversAK D f α x`) if `x` is in the
chart and the graph point `graphH f_α (chart α x)` of `d f` lies in `D.O α`. Then

* `graphMapAK D Ψ f x = Ψ α (graphH f_α (chart α x))` for a covering chart (and for `α = x` if none covers):
  by `graphMapAK_eq`, this does not depend on the covering chart (`hΨ.compat` and the cotangent lift
  `cotW_graphH`);
* `graphMapAK_zero`: `graphMapAK D Ψ 0 = F` (`hΨ.zero_section`);
* `gf_local`: in charts `α` of `M` and `p` of `N`, near `y`, the chart expression of `graphMapAK D Ψ f` is
  `((chart p ∘ Ψ β) ∘ graphH f_β) ∘ τ_{αβ}` for a chart `β` covering `(chart α)⁻¹ y`;
* `isLagImmAK_graphMapAK`: if every point is covered and `graphMapAK D Ψ f` is continuous, it is a Lagrangian
  immersion (graphs of `dφ` are Lagrangian in Darboux data, `gf_isLagH_target`, `gf_isLagH_comp`);
* `gf_vel_static`: the image under `D(chart p ∘ Ψ β)` of the vertical vector `(0, d pot)` of the graph is `velH`
  of the chart expression plus a tangent vector (`vertL_eq_velH_add`, `velH_target`, `velH_comp`).

Coordinate lemmas: `gf_isLagH_target` (an isotropic immersion stays isotropic under a pullback of the data, with
injective Jacobian), `gf_isLagH_comp` (and under a reparametrization), `gf_isLagH_of_local`, `gf_velH_congr`.

Helpers are prefixed `gf_`.
-/

open Set Filter
open scoped ContDiff Matrix Topology Manifold

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-! ### Coordinate lemmas -/

section coord

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- A map whose Jacobian matrix has a left inverse has injective derivative. -/
theorem gf_inj_of_linv {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι'} {y : EuclideanSpace ℝ ι}
    {B : Matrix ι ι' ℝ} (hB : B * jacW T y = 1) : Function.Injective (fderiv ℝ T y) := by
  have h : ∀ v : EuclideanSpace ℝ ι, WithLp.ofLp v = B *ᵥ WithLp.ofLp (fderiv ℝ T y v) := by
    intro v
    rw [jacW_mulVec (T := T), Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
  intro v w hvw
  have hv := h v
  rw [hvw, ← h w] at hv
  exact PiLp.ext fun i => congrFun hv i

/-- **Isotropic immersions under a change of target**: if `d` is the pullback of `d'` by `T` (with injective
Jacobian), then `T ∘ X` is a Lagrangian immersion for `d'` whenever `X` is one for `d`. -/
theorem gf_isLagH_target {d : AKData ι} {d' : AKData ι'} {O : Set (EuclideanSpace ℝ ι)}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι'} {X : 𝔼 → EuclideanSpace ℝ ι} {Ω : Set 𝔼}
    (hO : IsOpen O) (hT : ContDiffOn ℝ ∞ T O) (hpb : IsPullback d d' T O)
    (hinv : ∀ y ∈ O, ∃ B : Matrix ι ι' ℝ, B * jacW T y = 1)
    (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) : IsLagH d' (T ∘ X) Ω where
  isOpen := hX.isOpen
  smooth := hT.comp hX.smooth hXO
  inj x hx := by
    have hTd : DifferentiableAt ℝ T (X x) :=
      (hT.contDiffAt (hO.mem_nhds (hXO x hx))).differentiableAt (by simp)
    have hXd : DifferentiableAt ℝ X x :=
      (hX.smooth.contDiffAt (hX.isOpen.mem_nhds hx)).differentiableAt (by simp)
    rw [fderiv_comp x hTd hXd, ContinuousLinearMap.coe_comp]
    obtain ⟨B, hB⟩ := hinv _ (hXO x hx)
    exact (gf_inj_of_linv hB).comp (hX.inj x hx)
  lag x hx a b := by
    simp only [Function.comp_apply, dXi_target hO hT hX.isOpen hX.smooth hXO hx]
    rw [iv_quad, ← (hpb _ (hXO x hx)).2.2]
    exact hX.lag x hx a b

/-- **Isotropic immersions under a reparametrization** with injective derivative. -/
theorem gf_isLagH_comp {d : AKData ι} {X : 𝔼 → EuclideanSpace ℝ ι} {Ω N : Set 𝔼} {τ : 𝔼 → 𝔼}
    (hX : IsLagH d X Ω) (hN : IsOpen N) (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω)
    (hτi : ∀ z ∈ N, Function.Injective (fderiv ℝ τ z)) : IsLagH d (X ∘ τ) N where
  isOpen := hN
  smooth := hX.smooth.comp hτ hmaps
  inj z hz := by
    have hXd : DifferentiableAt ℝ X (τ z) :=
      (hX.smooth.contDiffAt (hX.isOpen.mem_nhds (hmaps z hz))).differentiableAt (by simp)
    have hτd : DifferentiableAt ℝ τ z := (hτ.contDiffAt (hN.mem_nhds hz)).differentiableAt (by simp)
    rw [fderiv_comp z hXd hτd, ContinuousLinearMap.coe_comp]
    exact (hX.inj _ (hmaps z hz)).comp (hτi z hz)
  lag z hz a b := by
    simp only [Function.comp_apply, dXi_comp hX.isOpen hX.smooth hN hτ hmaps hz]
    calc ∑ k, ∑ l, d.om (X (τ z)) k l * (∑ c, jacW τ z c a * dXi X (τ z) c k) *
          (∑ c, jacW τ z c b * dXi X (τ z) c l)
        = ∑ c', ∑ c, jacW τ z c a * jacW τ z c' b *
            ∑ k, ∑ l, d.om (X (τ z)) k l * dXi X (τ z) c k * dXi X (τ z) c' l := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [iv_swap22]
          refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          ring
      _ = 0 := by simp [hX.lag (τ z) (hmaps z hz)]

/-- Being a Lagrangian immersion is local. -/
theorem gf_isLagH_of_local {d : AKData ι} {X : 𝔼 → EuclideanSpace ℝ ι} {U : Set 𝔼} (hU : IsOpen U)
    (h : ∀ y ∈ U, ∃ X' : 𝔼 → EuclideanSpace ℝ ι, ∃ V : Set 𝔼, IsLagH d X' V ∧ y ∈ V ∧ X =ᶠ[𝓝 y] X') :
    IsLagH d X U where
  isOpen := hU
  smooth y hy := by
    obtain ⟨X', V, hX', hyV, he⟩ := h y hy
    exact ((hX'.smooth.contDiffAt (hX'.isOpen.mem_nhds hyV)).congr_of_eventuallyEq he).contDiffWithinAt
  inj y hy := by
    obtain ⟨X', V, hX', hyV, he⟩ := h y hy
    rw [he.fderiv_eq]
    exact hX'.inj y hyV
  lag y hy a b := by
    obtain ⟨X', V, hX', hyV, he⟩ := h y hy
    rw [dXi_congr he, he.eq_of_nhds]
    exact hX'.lag y hyV a b

/-- The velocity at `x` depends only on the germ of `X` at `x`. -/
theorem gf_velH_congr {d : AKData ι} {X X' : 𝔼 → EuclideanSpace ℝ ι} {x : 𝔼} (h : X =ᶠ[𝓝 x] X') :
    velH d X x = velH d X' x := by
  have hp : potH d X =ᶠ[𝓝 x] potH d X' := h.eventuallyEq_nhds.mono fun z hz => potH_congr hz
  unfold velH
  rw [h.eq_of_nhds, dXi_congr h, gH_congr h, hp.fderiv_eq]

end coord

/-! ### The graph map -/

section static

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

local notation "𝕍" => EuclideanSpace ℝ ι

/-- The chart `α` covers `x` for `f`: `x` is in the chart and the graph point of `d f` at `x` lies in `D.O α`. -/
def CoversAK (D : CotDarboux n M) (f : M → ℝ) (α x : M) : Prop :=
  x ∈ (chart 𝔼 α).source ∧ graphH (chartRep 𝔼 f α) (chart 𝔼 α x) ∈ D.O α

open Classical in
/-- **The graph of `d f` in the Weinstein charts**: `Ψ α (x, d f_α(x))` in a chart `α` covering `x` (any covering
chart gives the same point, `graphMapAK_eq`); in the chart at `x` if no chart covers `x`. -/
noncomputable def graphMapAK (D : CotDarboux n M) (Ψ : M → 𝕎 → N) (f : M → ℝ) (x : M) : N :=
  if h : ∃ α, CoversAK D f α x then
    Ψ h.choose (graphH (chartRep 𝔼 f h.choose) (chart 𝔼 h.choose x))
  else Ψ x (graphH (chartRep 𝔼 f x) (chart 𝔼 x x))

/-- The open set of `D.O β` that `Ψ β` maps into the chart source of `p`. -/
def obW (D : CotDarboux n M) (Ψ : M → 𝕎 → N) (β : M) (p : N) : Set 𝕎 :=
  {w | w ∈ D.O β ∧ Ψ β w ∈ (chart 𝕍 p).source}

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
variable {A : AKMfd ι N} {F : M → N} {D : CotDarboux n M}
  {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N}


/-- **Chart independence**: `graphMapAK D Ψ f x` is `Ψ α (graphH f_α (chart α x))` in every covering chart `α`. -/
theorem graphMapAK_eq (hΨ : IsWeinsteinFamily A F D Ψ) {f : M → ℝ}
    (hf : ∀ α, ContDiffOn ℝ ∞ (chartRep 𝔼 f α) (chart 𝔼 α).target) {α x : M} (h : CoversAK D f α x) :
    graphMapAK D Ψ f x = Ψ α (graphH (chartRep 𝔼 f α) (chart 𝔼 α x)) := by
  have hex : ∃ β, CoversAK D f β x := ⟨α, h⟩
  rw [graphMapAK, dif_pos hex]
  have hβ : CoversAK D f hex.choose x := hex.choose_spec
  have hov := cd_overlap hβ.1 h.1
  have hτ := cd_transition_chart (β := α) hβ.1
  have hw : graphH (chartRep 𝔼 f hex.choose) (chart 𝔼 hex.choose x) ∈ ovW D.O hex.choose α := by
    refine ⟨hβ.2, ?_, ?_⟩
    · rw [graphH_eq_toW, fromW_toW]
      exact hov
    · rw [cotW_graphH hf hov, hτ]
      exact h.2
  rw [← hΨ.compat _ α _ hw, cotW_graphH hf hov, hτ]

/-- The graph of `d0` is the immersion itself. -/
theorem graphMapAK_zero (hΨ : IsWeinsteinFamily A F D Ψ) : graphMapAK D Ψ (0 : M → ℝ) = F := by
  have key : ∀ β x, x ∈ (chart 𝔼 β).source →
      Ψ β (graphH (chartRep 𝔼 (0 : M → ℝ) β) (chart 𝔼 β x)) = F x := by
    intro β x hx
    have h0 : fderiv ℝ (chartRep 𝔼 (0 : M → ℝ) β) (chart 𝔼 β x) = 0 := fderiv_const_apply (0 : ℝ)
    rw [graphH_eq_graphPt, h0, hΨ.zero_section β _ ((chart 𝔼 β).map_source hx),
      (chart 𝔼 β).left_inv hx]
  funext x
  rw [graphMapAK]
  split_ifs with h
  · exact key _ x h.choose_spec.1
  · exact key x x (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x)

theorem isOpen_obW (hD : IsCotDarboux D) (hΨ : IsWeinsteinFamily A F D Ψ) (β : M) (p : N) :
    IsOpen (obW (ι := ι) D Ψ β p) :=
  (hΨ.continuousOn β).isOpen_inter_preimage (hD.darboux β).isOpen
    (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p)

/-- The Jacobian of `chart p ∘ Ψ β` is invertible: it pulls `ω` back to `ω_can`, and `dim N = 2n`. -/
theorem jac_inv_obW (hdim : Fintype.card ι = n + n) (hD : IsCotDarboux D) (hΨ : IsWeinsteinFamily A F D Ψ)
    {β : M} {p : N} {w : 𝕎} (hw : w ∈ obW (ι := ι) D Ψ β p) :
    ∃ B : Matrix (Fin n ⊕ Fin n) ι ℝ, B * jacW (chart 𝕍 p ∘ Ψ β) w = 1 ∧
      jacW (chart 𝕍 p ∘ Ψ β) w * B = 1 :=
  inv_of_symp hdim (((hΨ.pullback β p w hw).2.2).symm.trans ((hD.darboux β).om_can w hw.1))

/-- The graph of `d f_β`, and its image `(chart p ∘ Ψ β) ∘ graphH f_β`, are Lagrangian immersions. -/
theorem gf_isLagH_TX (hdim : Fintype.card ι = n + n) (hD : IsCotDarboux D) (hΨ : IsWeinsteinFamily A F D Ψ)
    {f : M → ℝ} (hf : ∀ α, ContDiffOn ℝ ∞ (chartRep 𝔼 f α) (chart 𝔼 α).target) (β : M) (p : N) :
    IsOpen ((chart 𝔼 β).target ∩ graphH (chartRep 𝔼 f β) ⁻¹' obW (ι := ι) D Ψ β p) ∧
    IsLagH (D.d β) (graphH (chartRep 𝔼 f β))
      ((chart 𝔼 β).target ∩ graphH (chartRep 𝔼 f β) ⁻¹' obW (ι := ι) D Ψ β p) ∧
    IsLagH (A.d p) ((chart 𝕍 p ∘ Ψ β) ∘ graphH (chartRep 𝔼 f β))
      ((chart 𝔼 β).target ∩ graphH (chartRep 𝔼 f β) ⁻¹' obW (ι := ι) D Ψ β p) := by
  have hΩ : IsOpen ((chart 𝔼 β).target ∩ graphH (chartRep 𝔼 f β) ⁻¹' obW (ι := ι) D Ψ β p) :=
    (contDiffOn_graphH (isOpen_chart_target (E := 𝔼) β) (hf β)).continuousOn.isOpen_inter_preimage
      (isOpen_chart_target (E := 𝔼) β) (isOpen_obW hD hΨ β p)
  have hX : IsLagH (D.d β) (graphH (chartRep 𝔼 f β))
      ((chart 𝔼 β).target ∩ graphH (chartRep 𝔼 f β) ⁻¹' obW (ι := ι) D Ψ β p) :=
    isLagH_graphH (hD.darboux β) hΩ ((hf β).mono inter_subset_left) fun w hw => hw.2.1
  exact ⟨hΩ, hX, gf_isLagH_target (isOpen_obW hD hΨ β p) (hΨ.smooth β p) (hΨ.pullback β p)
    (fun w hw => (jac_inv_obW hdim hD hΨ hw).imp fun B hB => hB.1) hX fun w hw => hw.2⟩

/-- **The graph map in charts**: near `y`, the chart expression of `graphMapAK D Ψ f` in the charts `α`, `p` is
`((chart p ∘ Ψ β) ∘ graphH f_β) ∘ τ_{αβ}`, for any chart `β` covering `(chart α)⁻¹ y`. -/
theorem gf_local (hD : IsCotDarboux D) (hΨ : IsWeinsteinFamily A F D Ψ) {f : M → ℝ}
    (hf : ∀ α, ContDiffOn ℝ ∞ (chartRep 𝔼 f α) (chart 𝔼 α).target) {α β : M} {p : N} {y : 𝔼}
    (hy : y ∈ chartDomF (n := n) (ι := ι) (graphMapAK D Ψ f) α p)
    (hβ : CoversAK D f β ((chart 𝔼 α).symm y)) :
    y ∈ overlap 𝔼 α β ∧
      transition 𝔼 α β y ∈ (chart 𝔼 β).target ∩ graphH (chartRep 𝔼 f β) ⁻¹' obW (ι := ι) D Ψ β p ∧
      chartMap (n := n) (ι := ι) (graphMapAK D Ψ f) α p =ᶠ[𝓝 y]
        ((chart 𝕍 p ∘ Ψ β) ∘ graphH (chartRep 𝔼 f β)) ∘ transition 𝔼 α β := by
  have hov : y ∈ overlap 𝔼 α β := ⟨hy.1, hβ.1⟩
  have hU : IsOpen (overlap 𝔼 α β ∩ transition 𝔼 α β ⁻¹'
      ((chart 𝔼 β).target ∩ graphH (chartRep 𝔼 f β) ⁻¹' D.O β)) :=
    (contDiffOn_transition (E := 𝔼) α β).continuousOn.isOpen_inter_preimage
      (isOpen_overlap (E := 𝔼) α β) (cd_isOpen_U hD hf β)
  have hyU : y ∈ overlap 𝔼 α β ∩ transition 𝔼 α β ⁻¹'
      ((chart 𝔼 β).target ∩ graphH (chartRep 𝔼 f β) ⁻¹' D.O β) :=
    ⟨hov, mapsTo_transition (E := 𝔼) α β hov, hβ.2⟩
  refine ⟨hov, ⟨mapsTo_transition (E := 𝔼) α β hov, hβ.2, ?_⟩, ?_⟩
  · have h2 : graphMapAK D Ψ f ((chart 𝔼 α).symm y) ∈ (chart 𝕍 p).source := hy.2
    rw [graphMapAK_eq hΨ hf hβ] at h2
    exact h2
  · filter_upwards [hU.mem_nhds hyU] with z hz
    exact congrArg (chart 𝕍 p) (graphMapAK_eq hΨ hf (α := β) (x := (chart 𝔼 α).symm z) ⟨hz.1.2, hz.2.2⟩)

/-- **The graph map is a Lagrangian immersion** if it is continuous and every point is covered. -/
theorem isLagImmAK_graphMapAK (hdim : Fintype.card ι = n + n) (hD : IsCotDarboux D)
    (hΨ : IsWeinsteinFamily A F D Ψ) {f : M → ℝ}
    (hf : ∀ α, ContDiffOn ℝ ∞ (chartRep 𝔼 f α) (chart 𝔼 α).target)
    (hcont : Continuous (graphMapAK D Ψ f)) (hcov : ∀ x, ∃ β, CoversAK D f β x) :
    IsLagImmAK (n := n) A (graphMapAK D Ψ f) where
  continuous := hcont
  lag α p := by
    have hopen : IsOpen (chartDomF (n := n) (ι := ι) (graphMapAK D Ψ f) α p) :=
      (continuousOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) α).isOpen_inter_preimage
        (isOpen_chart_target (E := 𝔼) α) ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p).preimage hcont)
    refine gf_isLagH_of_local hopen fun y hy => ?_
    obtain ⟨β, hβ⟩ := hcov ((chart 𝔼 α).symm y)
    obtain ⟨hov, hτy, hloc⟩ := gf_local hD hΨ hf hy hβ
    obtain ⟨hΩ, -, hL⟩ := gf_isLagH_TX hdim hD hΨ hf β p
    have hN : IsOpen (overlap 𝔼 α β ∩ transition 𝔼 α β ⁻¹'
        ((chart 𝔼 β).target ∩ graphH (chartRep 𝔼 f β) ⁻¹' obW (ι := ι) D Ψ β p)) :=
      (contDiffOn_transition (E := 𝔼) α β).continuousOn.isOpen_inter_preimage
        (isOpen_overlap (E := 𝔼) α β) hΩ
    refine ⟨_, _, gf_isLagH_comp hL hN ((contDiffOn_transition (E := 𝔼) α β).mono inter_subset_left)
      (fun z hz => hz.2) (fun z hz => ?_), ⟨hov, hτy⟩, hloc⟩
    obtain ⟨e, he⟩ := exists_equiv_fderiv_transition (E := 𝔼) hz.1
    rw [← he]
    exact e.injective

/-- **The velocity of a graph, pushed to `N`**: the image under `D(chart p ∘ Ψ β)` of the vertical vector
`(0, d pot)` of the graph of `d f_β` is `velH` of the chart expression of `graphMapAK D Ψ f` (in the charts
`α`, `p`) plus a tangent vector. -/
theorem gf_vel_static (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hD : IsCotDarboux D)
    (hΨ : IsWeinsteinFamily A F D Ψ) {f : M → ℝ}
    (hf : ∀ α, ContDiffOn ℝ ∞ (chartRep 𝔼 f α) (chart 𝔼 α).target) {α β : M} {p : N} {y : 𝔼}
    (hy : y ∈ chartDomF (n := n) (ι := ι) (graphMapAK D Ψ f) α p)
    (hβ : CoversAK D f β ((chart 𝔼 α).symm y)) :
    ∃ c : 𝔼, fderiv ℝ (chart 𝕍 p ∘ Ψ β) (graphH (chartRep 𝔼 f β) (transition 𝔼 α β y))
        (vertL (fderiv ℝ (potH (D.d β) (graphH (chartRep 𝔼 f β))) (transition 𝔼 α β y))) =
      velH (A.d p) (chartMap (n := n) (ι := ι) (graphMapAK D Ψ f) α p) y +
        fderiv ℝ (chartMap (n := n) (ι := ι) (graphMapAK D Ψ f) α p) y c := by
  obtain ⟨hov, hτy, hloc⟩ := gf_local hD hΨ hf hy hβ
  obtain ⟨hΩ, hX, hL⟩ := gf_isLagH_TX hdim hD hΨ hf β p
  have hzU : transition 𝔼 α β y ∈ (chart 𝔼 β).target ∩ graphH (chartRep 𝔼 f β) ⁻¹' D.O β :=
    ⟨hτy.1, hτy.2.1⟩
  have hV := vertL_eq_velH_add (hD.darboux β) (cd_isOpen_U hD hf β) ((hf β).mono inter_subset_left)
    (fun w hw => hw.2) hzU rfl
  have hObp := isOpen_obW hD hΨ β p
  have hdO : IsAK (D.d β) (obW (ι := ι) D Ψ β p) :=
    cd_isAK_mono (hD.darboux β).toIsAK hObp fun w hw => hw.1
  have hvt := velH_target hdO (hA.isAK p) (hΨ.smooth β p) (fun w hw => (chart 𝕍 p).map_source hw.2)
    (hΨ.pullback β p) (fun w hw => jac_inv_obW hdim hD hΨ hw) hX (fun w hw => hw.2) hτy
  have hT'd : DifferentiableAt ℝ (chart 𝕍 p ∘ Ψ β) (graphH (chartRep 𝔼 f β) (transition 𝔼 α β y)) :=
    ((hΨ.smooth β p).contDiffAt (hObp.mem_nhds hτy.2)).differentiableAt (by simp)
  have hX₀d : DifferentiableAt ℝ (graphH (chartRep 𝔼 f β)) (transition 𝔼 α β y) :=
    (hX.smooth.contDiffAt (hΩ.mem_nhds hτy)).differentiableAt (by simp)
  have hN : IsOpen (overlap 𝔼 α β ∩ transition 𝔼 α β ⁻¹'
      ((chart 𝔼 β).target ∩ graphH (chartRep 𝔼 f β) ⁻¹' obW (ι := ι) D Ψ β p)) :=
    (contDiffOn_transition (E := 𝔼) α β).continuousOn.isOpen_inter_preimage
      (isOpen_overlap (E := 𝔼) α β) hΩ
  have hvc := velH_comp (hA.isAK p) hL (fun w hw => (chart 𝕍 p).map_source hw.2.2) hN
    ((contDiffOn_transition (E := 𝔼) α β).mono inter_subset_left) (fun w hw => hw.2)
    (fun w hw => by
      obtain ⟨e, he⟩ := exists_equiv_fderiv_transition (E := 𝔼) hw.1
      exact cd_det_ne_zero e he) ⟨hov, hτy⟩
  obtain ⟨e, he⟩ := exists_equiv_fderiv_transition (E := 𝔼) hov
  refine ⟨e.symm (tanCoef (D.d β) (graphH (chartRep 𝔼 f β)) (transition 𝔼 α β y)
    (vertL (fderiv ℝ (potH (D.d β) (graphH (chartRep 𝔼 f β))) (transition 𝔼 α β y)))), ?_⟩
  have hτd : DifferentiableAt ℝ (transition 𝔼 α β) y :=
    (cd_contDiffAt_transition hov).differentiableAt (by simp)
  have hTXd : DifferentiableAt ℝ ((chart 𝕍 p ∘ Ψ β) ∘ graphH (chartRep 𝔼 f β)) (transition 𝔼 α β y) :=
    hT'd.comp _ hX₀d
  rw [gf_velH_congr hloc, hvc, hloc.fderiv_eq, fderiv_comp y hTXd hτd, ContinuousLinearMap.comp_apply,
    ← he, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, hvt,
    fderiv_comp _ hT'd hX₀d, ContinuousLinearMap.comp_apply, ← map_add, ← hV]

end static

/-- info: 'CWFlow.AK.isLagImmAK_graphMapAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isLagImmAK_graphMapAK

/-- info: 'CWFlow.AK.gf_vel_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gf_vel_static

end CWFlow.AK
