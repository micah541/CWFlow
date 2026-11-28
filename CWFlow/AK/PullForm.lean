import CWFlow.AK.FirstGuess
import CWFlow.AK.PullbackData

/-!
# The pulled-back symplectic form `Φ₀*ω` on the cotangent charts (tier 2, blueprint Prop. `prop:weinstein`)

Setting of `AK/FirstGuess.lean`: `M` is charted on `𝔼 = EuclideanSpace ℝ (Fin n)`, `N` on `𝕍 = EuclideanSpace ℝ ι`,
`A` almost Kähler data in the charts of `N` (`IsAKMfd`), `F` a Lagrangian immersion (`IsLagImmAK`), `S` a spray.

* `omPull A F S α q = Φ₀*ω` at `q`, computed in the chart of `N` at `Φ₀ q` (`omForm` of `AK/PullbackData.lean`,
  `pullback2` of `Weinstein/Interface.lean`).
* `omPull_eq_chart`: any chart of `N` containing `Φ₀ q` computes the same form (from `IsAKMfd.compat` through
  `omForm_of_isPullback`, and the chain rule `pullback2_comp`).
* `contDiffOn_omPull`: smooth on `dom0 α`. The joint smoothness of `(ω, L) ↦ ω ∘ (L × L)` is not in Mathlib; for
  forms given by a matrix it follows from `pullback2_omForm` (a finite sum of wedges of the 1-forms `e^k ∘ DΦ`) and the
  continuous bilinear wedge `wedge1` (`contDiffOn_wedge1`).
* `extDeriv_omPull`: closed (Mathlib's `extDeriv_pullback` and `extDeriv_omForm`).
* `omPull_zero`: on the zero section `omPull (y, 0) (a, b) = b.2 a.1 − a.2 b.1` (blueprint `ω_can`; this is
  `−omegaCanVal a b`, `neg_omPull_zero`).
* `omPull_natural`: `(cotLift τ)*(omPull β) = omPull α` for `τ = transition α β`.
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

/-! ### Pullbacks of 2-forms: germs and the chain rule -/

section General

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- The pullback at `q` depends only on the germ of the map at `q`. -/
theorem pullback2_congr (Ω : V → V [⋀^Fin 2]→L[ℝ] ℝ) {Φ Ψ : W → V} {q : W} (h : Φ =ᶠ[𝓝 q] Ψ) :
    pullback2 Ω Φ q = pullback2 Ω Ψ q := by
  simp only [pullback2]
  rw [h.fderiv_eq (𝕜 := ℝ), h.eq_of_nhds]

/-- Chain rule for the pullback: `(T ∘ Φ)*Ω = Φ*(T*Ω)`. -/
theorem pullback2_comp (Ω : V → V [⋀^Fin 2]→L[ℝ] ℝ) {T : V' → V} {Φ : W → V'} {q : W}
    (hΦ : DifferentiableAt ℝ Φ q) (hT : DifferentiableAt ℝ T (Φ q)) :
    pullback2 Ω (T ∘ Φ) q = pullback2 (pullback2 Ω T) Φ q := by
  simp only [pullback2]
  rw [fderiv_comp q hT hΦ]
  ext w
  rfl

/-- The wedge `φ ∧ ψ` of two 1-forms, `(u, v) ↦ φ u ψ v − φ v ψ u`. -/
def wedge1 (φ ψ : W →L[ℝ] ℝ) : W [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (φ.smulRight (ContinuousAlternatingMap.ofSubsingleton ℝ W ℝ (0 : Fin 1) ψ))

theorem wedge1_apply (φ ψ : W →L[ℝ] ℝ) (w : Fin 2 → W) :
    wedge1 φ ψ w = φ (w 0) * ψ (w 1) - φ (w 1) * ψ (w 0) := by
  simp only [wedge1, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp [Fin.removeNth_apply] <;> ring

/-- The wedge is jointly smooth. -/
theorem contDiffOn_wedge1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {φ ψ : X → W →L[ℝ] ℝ}
    {s : Set X} (hφ : ContDiffOn ℝ ∞ φ s) (hψ : ContDiffOn ℝ ∞ ψ s) :
    ContDiffOn ℝ ∞ (fun x => wedge1 (φ x) (ψ x)) s := by
  have h2 : ContDiffOn ℝ ∞
      (fun x => ContinuousAlternatingMap.ofSubsingleton ℝ W ℝ (0 : Fin 1) (ψ x)) s :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ) (0 : Fin 1)).contDiff.comp_contDiffOn hψ
  have h3 : ContDiffOn ℝ ∞
      (fun x => (φ x).smulRight (ContinuousAlternatingMap.ofSubsingleton ℝ W ℝ (0 : Fin 1) (ψ x))) s :=
    hφ.smulRight h2
  exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ W ℝ).contDiff.comp_contDiffOn h3).congr
    fun x _ => rfl

end General

/-! ### The 2-form of a matrix field: transformation and smoothness of pullbacks -/

section MatrixForm

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- If `d` is the pullback of `d'` by `T`, then `omForm d = T*(omForm d')` on `O`. -/
theorem omForm_of_isPullback {d d' : AKData ι} {T : 𝕍 → 𝕍} {O : Set 𝕍} (h : IsPullback d d' T O)
    {y : 𝕍} (hy : y ∈ O) : omForm d y = pullback2 (omForm d') T y := by
  rw [pullback2, ← omForm_pullData d' T y]
  have hom : d.om y = (pullData d' T).om y := (h y hy).2.2
  simp only [omForm, hom]

/-- `Φ*(omForm d) = Σ_{k,l} (ω_{kl}(Φ)/2) (e^k ∘ DΦ) ∧ (e^l ∘ DΦ)`. -/
theorem pullback2_omForm (d : AKData ι) (Φ : W → 𝕍) (q : W) :
    pullback2 (omForm d) Φ q = ∑ k, ∑ l, (d.om (Φ q) k l / 2) •
      wedge1 ((EuclideanSpace.proj (𝕜 := ℝ) k : 𝕍 →L[ℝ] ℝ).comp (fderiv ℝ Φ q))
        ((EuclideanSpace.proj (𝕜 := ℝ) l : 𝕍 →L[ℝ] ℝ).comp (fderiv ℝ Φ q)) := by
  have hpr : ∀ (k : ι) (v : 𝕍), (EuclideanSpace.proj (𝕜 := ℝ) k : 𝕍 →L[ℝ] ℝ) v = v k :=
    fun _ _ => rfl
  ext w
  rw [pullback2, ContinuousAlternatingMap.compContinuousLinearMap_apply, omForm_apply']
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, wedge1_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply, smul_eq_mul, cw, hpr]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The pullback of `omForm d` by a smooth map into the set where `ω` is smooth is smooth. -/
theorem contDiffOn_pullback2_omForm {d : AKData ι} {U : Set 𝕍}
    (hsm : ∀ k l, ContDiffOn ℝ ∞ (fun y => d.om y k l) U) {Φ : W → 𝕍} {s : Set W} (hs : IsOpen s)
    (hΦ : ContDiffOn ℝ ∞ Φ s) (hΦU : MapsTo Φ s U) :
    ContDiffOn ℝ ∞ (pullback2 (omForm d) Φ) s := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ Φ) s := hΦ.fderiv_of_isOpen hs (m := ∞) (by simp)
  have hP : ∀ k : ι, ContDiffOn ℝ ∞
      (fun x => (EuclideanSpace.proj (𝕜 := ℝ) k : 𝕍 →L[ℝ] ℝ).comp (fderiv ℝ Φ x)) s :=
    fun k => (contDiffOn_const (c := (EuclideanSpace.proj (𝕜 := ℝ) k : 𝕍 →L[ℝ] ℝ))).clm_comp hD
  have h : ContDiffOn ℝ ∞ (fun x => ∑ k, ∑ l, (d.om (Φ x) k l / 2) •
      wedge1 ((EuclideanSpace.proj (𝕜 := ℝ) k : 𝕍 →L[ℝ] ℝ).comp (fderiv ℝ Φ x))
        ((EuclideanSpace.proj (𝕜 := ℝ) l : 𝕍 →L[ℝ] ℝ).comp (fderiv ℝ Φ x))) s :=
    ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
      (((hsm k l).comp hΦ hΦU).div_const 2).smul (contDiffOn_wedge1 (hP k) (hP l))
  exact h.congr fun x _ => pullback2_omForm d Φ x

/-! ### Bilinear algebra of `bilW` -/

theorem bilW_add_left (M : Matrix ι ι ℝ) (u u' v : 𝕍) :
    bilW M (u + u') v = bilW M u v + bilW M u' v := by
  simp only [bilW, PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem bilW_add_right (M : Matrix ι ι ℝ) (u v v' : 𝕍) :
    bilW M u (v + v') = bilW M u v + bilW M u v' := by
  simp only [bilW, PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Expansion of `DX(y) u` in the basis: `ω(DX u, w) = Σ_c u_c ω(∂_c X, w)`. -/
theorem bilW_fderiv_left (M : Matrix ι ι ℝ) (X : 𝔼 → 𝕍) (y u : 𝔼) (w : 𝕍) :
    bilW M (fderiv ℝ X y u) w = ∑ c, u c * bilW M (fderiv ℝ X y (ebn c)) w := by
  have e : ∀ c : Fin n, bilW M (fderiv ℝ X y (ebn c)) w = ∑ k, ∑ l, M k l * jacW X y k c * w l :=
    fun _ => rfl
  have hu : ∀ k : ι, fderiv ℝ X y u k = ∑ c, jacW X y k c * u c := fun k => iv_jac_apply X y u k
  simp only [e]
  unfold bilW
  simp only [hu]
  calc ∑ k, ∑ l, M k l * (∑ c, jacW X y k c * u c) * w l
      = ∑ k, ∑ l, ∑ c, u c * (M k l * jacW X y k c * w l) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ k, ∑ c, ∑ l, u c * (M k l * jacW X y k c * w l) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ c, ∑ k, ∑ l, u c * (M k l * jacW X y k c * w l) := Finset.sum_comm
    _ = ∑ c, u c * ∑ k, ∑ l, M k l * jacW X y k c * w l := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]

end MatrixForm

/-! ### The pulled-back form on the cotangent charts -/

section Maps

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

/-- `Ω_α = Φ₀α*ω` on the cotangent chart of `α`, computed in the chart of `N` at `Φ₀ q`. -/
def omPull (A : AKMfd ι N) (F : M → N) (S : Spray (EuclideanSpace ℝ ι) N) (α : M)
    (q : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :
    (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) [⋀^Fin 2]→L[ℝ] ℝ :=
  pullback2 (omForm (A.d (Φ₀ (n := n) A F S α q)))
    (chart (EuclideanSpace ℝ ι) (Φ₀ (n := n) A F S α q) ∘ Φ₀ (n := n) A F S α) q

variable {A : AKMfd ι N} {F : M → N} {S : Spray (EuclideanSpace ℝ ι) N}

/-- (e) on the zero section: `ω(DX a + fibVec ξ, DX b + fibVec η) = η a − ξ b`. -/
theorem bilW_dPhi0_zero (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) {α : M} {p : N} {y : 𝔼}
    (hy : y ∈ chartDomF (n := n) (ι := ι) F α p) (a b : 𝔼 × (𝔼 →L[ℝ] ℝ)) :
    bilW ((A.d p).om (chartMap (n := n) (ι := ι) F α p y))
        (fderiv ℝ (chartMap (n := n) (ι := ι) F α p) y a.1 + fibVec (n := n) A F α p y a.2)
        (fderiv ℝ (chartMap (n := n) (ι := ι) F α p) y b.1 + fibVec (n := n) A F α p y b.2) =
      b.2 a.1 - a.2 b.1 := by
  have hanti : ((A.d p).om (chartMap (n := n) (ι := ι) F α p y))ᵀ =
      -(A.d p).om (chartMap (n := n) (ι := ι) F α p y) :=
    (hA.isAK p).om_antisymm (chartMap_mem_target hy)
  have hdd : ∀ c e : Fin n, bilW ((A.d p).om (chartMap (n := n) (ι := ι) F α p y))
      (fderiv ℝ (chartMap (n := n) (ι := ι) F α p) y (ebn c))
      (fderiv ℝ (chartMap (n := n) (ι := ι) F α p) y (ebn e)) = 0 :=
    fun c e => om_dX_dX hF hy c e
  have hdv : ∀ (c : Fin n) (η : 𝔼 →L[ℝ] ℝ), bilW ((A.d p).om (chartMap (n := n) (ι := ι) F α p y))
      (fderiv ℝ (chartMap (n := n) (ι := ι) F α p) y (ebn c)) (fibVec (n := n) A F α p y η) = η (ebn c) :=
    fun c η => om_dX_fibVec hA hF hy c η
  have hvv : ∀ η η' : 𝔼 →L[ℝ] ℝ, bilW ((A.d p).om (chartMap (n := n) (ι := ι) F α p y))
      (fibVec (n := n) A F α p y η) (fibVec (n := n) A F α p y η') = 0 :=
    fun η η' => om_fibVec_fibVec hA hF hy η η'
  have hDD : ∀ u v : 𝔼, bilW ((A.d p).om (chartMap (n := n) (ι := ι) F α p y))
      (fderiv ℝ (chartMap (n := n) (ι := ι) F α p) y u)
      (fderiv ℝ (chartMap (n := n) (ι := ι) F α p) y v) = 0 := by
    intro u v
    rw [bilW_fderiv_left]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [bilW_swap_of_antisymm hanti (fderiv ℝ (chartMap (n := n) (ι := ι) F α p) y v)
      (fderiv ℝ (chartMap (n := n) (ι := ι) F α p) y (ebn c)), bilW_fderiv_left]
    simp only [hdd, mul_zero, Finset.sum_const_zero, neg_zero]
  have hDV : ∀ (u : 𝔼) (η : 𝔼 →L[ℝ] ℝ), bilW ((A.d p).om (chartMap (n := n) (ι := ι) F α p y))
      (fderiv ℝ (chartMap (n := n) (ι := ι) F α p) y u) (fibVec (n := n) A F α p y η) = η u := by
    intro u η
    rw [bilW_fderiv_left, iv_lin_expand η u]
    exact Finset.sum_congr rfl fun c _ => by rw [hdv c η, smul_eq_mul]
  rw [bilW_add_left, bilW_add_right, bilW_add_right, hDD, hDV, hvv,
    bilW_swap_of_antisymm hanti (fderiv ℝ (chartMap (n := n) (ι := ι) F α p) y b.1)
      (fibVec (n := n) A F α p y a.2), hDV]
  ring

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]

theorem isOpen_dom0_chart (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M)
    (p : N) :
    IsOpen {q | q ∈ dom0 (n := n) A F S α ∧ Φ₀ (n := n) A F S α q ∈ (chart 𝕍 p).source} :=
  (continuousOn_Φ₀ hA hF hS α).isOpen_inter_preimage (isOpen_dom0 hA hF hS α)
    (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p)

theorem mem_nhds_dom0_chart (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M}
    {p : N} {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hq : q ∈ dom0 (n := n) A F S α)
    (hqp : Φ₀ (n := n) A F S α q ∈ (chart 𝕍 p).source) :
    {q' | q' ∈ dom0 (n := n) A F S α ∧ Φ₀ (n := n) A F S α q' ∈ (chart 𝕍 p).source} ∈ 𝓝 q :=
  (isOpen_dom0_chart hA hF hS α p).mem_nhds ⟨hq, hqp⟩

/-- Two charts of `N` containing `Φ₀ q` compute the same pulled-back form. -/
theorem pullChart_eq (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M}
    {p r : N} {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hq : q ∈ dom0 (n := n) A F S α)
    (hqp : Φ₀ (n := n) A F S α q ∈ (chart 𝕍 p).source) (hqr : Φ₀ (n := n) A F S α q ∈ (chart 𝕍 r).source) :
    pullback2 (omForm (A.d r)) (chart 𝕍 r ∘ Φ₀ (n := n) A F S α) q =
      pullback2 (omForm (A.d p)) (chart 𝕍 p ∘ Φ₀ (n := n) A F S α) q := by
  have hU := mem_nhds_dom0_chart hA hF hS hq hqp
  have hev : chart 𝕍 r ∘ Φ₀ (n := n) A F S α =ᶠ[𝓝 q]
      transition 𝕍 p r ∘ (chart 𝕍 p ∘ Φ₀ (n := n) A F S α) := by
    filter_upwards [hU] with q' hq'
    show chart 𝕍 r (Φ₀ (n := n) A F S α q') =
      chart 𝕍 r ((chart 𝕍 p).symm (chart 𝕍 p (Φ₀ (n := n) A F S α q')))
    rw [(chart 𝕍 p).left_inv hq'.2]
  have hz : chart 𝕍 p (Φ₀ (n := n) A F S α q) ∈ overlap 𝕍 p r :=
    ⟨(chart 𝕍 p).map_source hqp, by
      show (chart 𝕍 p).symm (chart 𝕍 p (Φ₀ (n := n) A F S α q)) ∈ (chart 𝕍 r).source
      rw [(chart 𝕍 p).left_inv hqp]
      exact hqr⟩
  have hT : DifferentiableAt ℝ (transition 𝕍 p r) ((chart 𝕍 p ∘ Φ₀ (n := n) A F S α) q) :=
    ((contDiffOn_transition p r).contDiffAt ((isOpen_overlap p r).mem_nhds hz)).differentiableAt
      (by simp)
  have hG : DifferentiableAt ℝ (chart 𝕍 p ∘ Φ₀ (n := n) A F S α) q :=
    ((contDiffOn_Φ₀ hA hF hS α p).contDiffAt hU).differentiableAt (by simp)
  rw [pullback2_congr _ hev, pullback2_comp _ hG hT]
  show (pullback2 (omForm (A.d r)) (transition 𝕍 p r) (chart 𝕍 p (Φ₀ (n := n) A F S α q))).compContinuousLinearMap
      (fderiv ℝ (chart 𝕍 p ∘ Φ₀ (n := n) A F S α) q) =
    (omForm (A.d p) (chart 𝕍 p (Φ₀ (n := n) A F S α q))).compContinuousLinearMap
      (fderiv ℝ (chart 𝕍 p ∘ Φ₀ (n := n) A F S α) q)
  rw [← omForm_of_isPullback (hA.compat p r) hz]

/-- (1) `omPull` may be computed in any chart of `N` containing `Φ₀ q`. -/
theorem omPull_eq_chart (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M}
    {p : N} {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hq : q ∈ dom0 (n := n) A F S α)
    (hqp : Φ₀ (n := n) A F S α q ∈ (chart 𝕍 p).source) :
    omPull (n := n) A F S α q = pullback2 (omForm (A.d p)) (chart 𝕍 p ∘ Φ₀ (n := n) A F S α) q :=
  pullChart_eq (r := Φ₀ (n := n) A F S α q) hA hF hS hq hqp (mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _)

theorem omPull_eventuallyEq (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M}
    {p : N} {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hq : q ∈ dom0 (n := n) A F S α)
    (hqp : Φ₀ (n := n) A F S α q ∈ (chart 𝕍 p).source) :
    omPull (n := n) A F S α =ᶠ[𝓝 q] pullback2 (omForm (A.d p)) (chart 𝕍 p ∘ Φ₀ (n := n) A F S α) := by
  filter_upwards [mem_nhds_dom0_chart hA hF hS hq hqp] with q' hq'
  exact omPull_eq_chart hA hF hS hq'.1 hq'.2

theorem contDiffOn_pullChart (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M)
    (p : N) :
    ContDiffOn ℝ ∞ (pullback2 (omForm (A.d p)) (chart 𝕍 p ∘ Φ₀ (n := n) A F S α))
      {q | q ∈ dom0 (n := n) A F S α ∧ Φ₀ (n := n) A F S α q ∈ (chart 𝕍 p).source} :=
  contDiffOn_pullback2_omForm (hA.isAK p).smooth_om (isOpen_dom0_chart hA hF hS α p)
    (contDiffOn_Φ₀ hA hF hS α p) (fun _ hq => (chart 𝕍 p).map_source hq.2)

theorem extDeriv_pullChart (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M)
    (p : N) {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hq : q ∈ dom0 (n := n) A F S α)
    (hqp : Φ₀ (n := n) A F S α q ∈ (chart 𝕍 p).source) :
    extDeriv (pullback2 (omForm (A.d p)) (chart 𝕍 p ∘ Φ₀ (n := n) A F S α)) q = 0 := by
  have hG : ContDiffAt ℝ ∞ (chart 𝕍 p ∘ Φ₀ (n := n) A F S α) q :=
    (contDiffOn_Φ₀ hA hF hS α p).contDiffAt (mem_nhds_dom0_chart hA hF hS hq hqp)
  have hGq : (chart 𝕍 p ∘ Φ₀ (n := n) A F S α) q ∈ (chart 𝕍 p).target := (chart 𝕍 p).map_source hqp
  have hω : DifferentiableAt ℝ (omForm (A.d p)) ((chart 𝕍 p ∘ Φ₀ (n := n) A F S α) q) :=
    differentiableAt_omForm (hA.isAK p).isOpen (hA.isAK p).smooth_om hGq
  have hfun : pullback2 (omForm (A.d p)) (chart 𝕍 p ∘ Φ₀ (n := n) A F S α) =
      fun x => (omForm (A.d p) ((chart 𝕍 p ∘ Φ₀ (n := n) A F S α) x)).compContinuousLinearMap
        (fderiv ℝ (chart 𝕍 p ∘ Φ₀ (n := n) A F S α) x) := rfl
  rw [hfun, extDeriv_pullback (r := ∞) hω hG
      (by rw [minSmoothness_of_isRCLikeNormedField, ← one_add_one_eq_two]; exact iv_one_add_one_le),
    extDeriv_omForm (hA.isAK p) _ hGq]
  ext v
  simp

/-- (2) `Φ₀*ω` is smooth on the domain of the first guess. -/
theorem contDiffOn_omPull (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) :
    ContDiffOn ℝ ∞ (omPull (n := n) A F S α) (dom0 (n := n) A F S α) := by
  intro q hq
  have hqp : Φ₀ (n := n) A F S α q ∈ (chart 𝕍 (Φ₀ (n := n) A F S α q)).source :=
    mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _
  exact (((contDiffOn_pullChart hA hF hS α (Φ₀ (n := n) A F S α q)).contDiffAt
    (mem_nhds_dom0_chart hA hF hS hq hqp)).congr_of_eventuallyEq
      (omPull_eventuallyEq hA hF hS hq hqp)).contDiffWithinAt

/-- (3) `Φ₀*ω` is closed. -/
theorem extDeriv_omPull (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) (α : M) :
    ∀ q ∈ dom0 (n := n) A F S α, extDeriv (omPull (n := n) A F S α) q = 0 := by
  intro q hq
  have hqp : Φ₀ (n := n) A F S α q ∈ (chart 𝕍 (Φ₀ (n := n) A F S α q)).source :=
    mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _
  rw [(omPull_eventuallyEq hA hF hS hq hqp).extDeriv_eq]
  exact extDeriv_pullChart hA hF hS α _ hq hqp

/-- (4) **On the zero section `Φ₀*ω = ω_can`**: `Φ₀*ω((a, ξ), (b, η)) = η a − ξ b` (blueprint convention). -/
theorem omPull_zero (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M} {y : 𝔼}
    (hy : y ∈ (chart 𝔼 α).target) (a b : 𝔼 × (𝔼 →L[ℝ] ℝ)) :
    omPull (n := n) A F S α (y, 0) ![a, b] = b.2 a.1 - a.2 b.1 := by
  have hy' := mem_chartDomF_self (ι := ι) (F := F) hy
  have hsrc : Φ₀ (n := n) A F S α (y, 0) ∈ (chart 𝕍 (F ((chart 𝔼 α).symm y))).source := by
    rw [Φ₀_zero hS α y]; exact mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _
  have hanti : ((A.d (F ((chart 𝔼 α).symm y))).om
      (chartMap (n := n) (ι := ι) F α (F ((chart 𝔼 α).symm y)) y))ᵀ =
      -(A.d (F ((chart 𝔼 α).symm y))).om (chartMap (n := n) (ι := ι) F α (F ((chart 𝔼 α).symm y)) y) :=
    (hA.isAK _).om_antisymm (chartMap_mem_target hy')
  have hpt : (chart 𝕍 (F ((chart 𝔼 α).symm y)) ∘ Φ₀ (n := n) A F S α) (y, 0) =
      chartMap (n := n) (ι := ι) F α (F ((chart 𝔼 α).symm y)) y := by
    show chart 𝕍 (F ((chart 𝔼 α).symm y)) (Φ₀ (n := n) A F S α (y, 0)) =
      chart 𝕍 (F ((chart 𝔼 α).symm y)) (F ((chart 𝔼 α).symm y))
    rw [Φ₀_zero hS α y]
  rw [omPull_eq_chart hA hF hS (zero_mem_dom0 hS hy) hsrc, pullback2_apply,
    (hasFDerivAt_Φ₀ hA hF hS hy').fderiv, hpt, omForm_apply_of_antisymm hanti]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  exact bilW_dPhi0_zero hA hF hy' a b

/-- The same in the convention of `Weinstein/Interface.lean`: `−Φ₀*ω = omegaCanVal` on the zero section. -/
theorem neg_omPull_zero (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α : M}
    {y : 𝔼} (hy : y ∈ (chart 𝔼 α).target) (a b : 𝔼 × (𝔼 →L[ℝ] ℝ)) :
    -(omPull (n := n) A F S α (y, 0) ![a, b]) = omegaCanVal a b := by
  rw [omPull_zero hA hF hS hy a b, omegaCanVal]
  ring

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

/-- (5) **Naturality**: under the cotangent lift of a change of chart of `M`, `omPull β` pulls back to
`omPull α`. -/
theorem omPull_natural (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) {α β : M}
    {q : 𝔼 × (𝔼 →L[ℝ] ℝ)} (hq : q ∈ dom0 (n := n) A F S α) (hqo : q.1 ∈ overlap 𝔼 α β) :
    pullback2 (omPull (n := n) A F S β) (cotLift (transition 𝔼 α β)) q = omPull (n := n) A F S α q := by
  obtain ⟨hTq, hΦq⟩ := Φ₀_natural hA hF hq hqo
  obtain ⟨e, he⟩ := exists_equiv_fderiv_transition hqo
  have hτ : ContDiffAt ℝ ∞ (transition 𝔼 α β) q.1 :=
    (contDiffOn_transition α β).contDiffAt ((isOpen_overlap α β).mem_nhds hqo)
  have hT : DifferentiableAt ℝ (cotLift (transition 𝔼 α β)) q :=
    (contDiffAt_cotLift (q := q) hτ he).differentiableAt (by simp)
  have hsrc : Φ₀ (n := n) A F S β (cotLift (transition 𝔼 α β) q) ∈
      (chart 𝕍 (Φ₀ (n := n) A F S α q)).source := by
    rw [hΦq]; exact mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _
  have hG : DifferentiableAt ℝ (chart 𝕍 (Φ₀ (n := n) A F S α q) ∘ Φ₀ (n := n) A F S β)
      (cotLift (transition 𝔼 α β) q) :=
    ((contDiffOn_Φ₀ hA hF hS β (Φ₀ (n := n) A F S α q)).contDiffAt
      (mem_nhds_dom0_chart hA hF hS hTq hsrc)).differentiableAt (by simp)
  have hU : IsOpen (dom0 (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β) :=
    (isOpen_dom0 hA hF hS α).inter ((isOpen_overlap α β).preimage continuous_fst)
  have hUq : dom0 (n := n) A F S α ∩ Prod.fst ⁻¹' overlap 𝔼 α β ∈ 𝓝 q := hU.mem_nhds ⟨hq, hqo⟩
  have hev : (chart 𝕍 (Φ₀ (n := n) A F S α q) ∘ Φ₀ (n := n) A F S β) ∘ cotLift (transition 𝔼 α β)
      =ᶠ[𝓝 q] chart 𝕍 (Φ₀ (n := n) A F S α q) ∘ Φ₀ (n := n) A F S α := by
    filter_upwards [hUq] with q' hq'
    show chart 𝕍 (Φ₀ (n := n) A F S α q) (Φ₀ (n := n) A F S β (cotLift (transition 𝔼 α β) q')) =
      chart 𝕍 (Φ₀ (n := n) A F S α q) (Φ₀ (n := n) A F S α q')
    rw [(Φ₀_natural (β := β) hA hF hq'.1 hq'.2).2]
  calc pullback2 (omPull (n := n) A F S β) (cotLift (transition 𝔼 α β)) q
      = pullback2 (pullback2 (omForm (A.d (Φ₀ (n := n) A F S α q)))
          (chart 𝕍 (Φ₀ (n := n) A F S α q) ∘ Φ₀ (n := n) A F S β)) (cotLift (transition 𝔼 α β)) q := by
        show (omPull (n := n) A F S β (cotLift (transition 𝔼 α β) q)).compContinuousLinearMap
            (fderiv ℝ (cotLift (transition 𝔼 α β)) q) =
          (pullback2 (omForm (A.d (Φ₀ (n := n) A F S α q)))
            (chart 𝕍 (Φ₀ (n := n) A F S α q) ∘ Φ₀ (n := n) A F S β)
              (cotLift (transition 𝔼 α β) q)).compContinuousLinearMap
            (fderiv ℝ (cotLift (transition 𝔼 α β)) q)
        rw [omPull_eq_chart hA hF hS hTq hsrc]
    _ = pullback2 (omForm (A.d (Φ₀ (n := n) A F S α q)))
          ((chart 𝕍 (Φ₀ (n := n) A F S α q) ∘ Φ₀ (n := n) A F S β) ∘ cotLift (transition 𝔼 α β)) q :=
        (pullback2_comp _ hT hG).symm
    _ = pullback2 (omForm (A.d (Φ₀ (n := n) A F S α q)))
          (chart 𝕍 (Φ₀ (n := n) A F S α q) ∘ Φ₀ (n := n) A F S α) q := pullback2_congr _ hev
    _ = omPull (n := n) A F S α q := rfl

end Maps

/-- info: 'CWFlow.AK.contDiffOn_omPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contDiffOn_omPull

/-- info: 'CWFlow.AK.extDeriv_omPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extDeriv_omPull

/-- info: 'CWFlow.AK.omPull_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms omPull_zero

/-- info: 'CWFlow.AK.omPull_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms omPull_natural

end CWFlow.AK
