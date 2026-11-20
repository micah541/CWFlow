import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import CWFlow.AK.Defs

/-!
# Graphs in Darboux data (blueprint §`ss:graphs`, Proposition `prop:scalar`)

For `φ : ℝⁿ → ℝ` the graph `graphH φ x = (x, Dφ(x))` is a Lagrangian immersion into Darboux data, with

* `dXi_graphH_inl`, `dXi_graphH_inr`: `∂_a X_φ = (e_a, ∂_a ∇φ)`;
* `isLagH_graphH`: `X_φ` is a Lagrangian immersion on an open set where `φ` is smooth and the graph lies in `O`
  (symmetry of `D²φ`);
* `CH_graphH`: `C_{abc} = φ_{abc} + ω_can(e_c, Γ(e_a, e_b))` (blueprint (b));
* `vertical_sub_tangent`: for a Lagrangian immersion whose derivative has `inl`-part the identity (as for a graph),
  the vertical vector `(0, ξ)` differs from `J DX(g⁻¹ ξ)` by a tangent vector (blueprint (d)). For a *general*
  Lagrangian immersion the statement is false (see `vertical_sub_tangent` docstring), so the hypothesis `hinl` is
  needed; `vertical_sub_tangent_graphH` is the version for graphs.

Helpers are prefixed `gr_`.
-/

open scoped ContDiff Matrix
open Filter Topology

namespace CWFlow.AK

variable {n : ℕ}

/-! ### Calculus helpers -/

theorem gr_fderiv_proj {ι : Type*} [Fintype ι] {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g x) (v : EuclideanSpace ℝ (Fin n)) (j : ι) :
    fderiv ℝ g x v j = fderiv ℝ (fun x' => g x' j) x v := by
  have h := ((EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt).comp x hg.hasFDerivAt
  exact (congrArg (fun L => L v) h.fderiv).symm

theorem gr_fderiv_clm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] F)} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun x' => f x' w) x v = fderiv ℝ f x v w := by
  have h := (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp x hf.hasFDerivAt
  exact congrArg (fun L => L v) h.fderiv

theorem gr_contDiff_graph {m : WithTop ℕ∞} {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ (m + 1) φ x) : ContDiffAt ℝ m (graphH φ) x := by
  refine contDiffAt_piLp' (p := 2) fun i => ?_
  rcases i with i | i
  · simp only [graphH]
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt
  · simp only [graphH]
    exact (hφ.fderiv_right le_rfl).clm_apply contDiffAt_const

theorem gr_diff_graph {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) : DifferentiableAt ℝ (graphH φ) x :=
  (gr_contDiff_graph (m := 1) (by rw [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num]; exact hφ)).differentiableAt one_ne_zero

theorem gr_fderiv_graph_inl {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ (graphH φ) x v (Sum.inl i) = v i := by
  rw [gr_fderiv_proj (gr_diff_graph hφ)]
  have : (fun x' => graphH φ x' (Sum.inl i)) =
      ⇑(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    funext x'; simp [graphH]
  rw [this, ContinuousLinearMap.fderiv]
  simp

theorem gr_fderiv_graph_inr {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    fderiv ℝ (graphH φ) x v (Sum.inr j) = fderiv ℝ (fderiv ℝ φ) x v (ebn j) := by
  rw [gr_fderiv_proj (gr_diff_graph hφ)]
  have : (fun x' => graphH φ x' (Sum.inr j)) = fun x' => fderiv ℝ φ x' (ebn j) := by
    funext x'; simp [graphH]
  rw [this]
  exact gr_fderiv_clm_apply ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero) v _

/-- The derivative of the graph: `∂_a X_φ = (e_a, ∂_a ∇φ)`. -/
theorem dXi_graphH_inl {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) (a i : Fin n) : dXi (graphH φ) x a (Sum.inl i) = if a = i then 1 else 0 := by
  unfold dXi
  rw [gr_fderiv_graph_inl hφ]
  simp [eq_comm]

theorem dXi_graphH_inr {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) (a i : Fin n) :
    dXi (graphH φ) x a (Sum.inr i) = fderiv ℝ (fun x' => fderiv ℝ φ x' (ebn i)) x (ebn a) := by
  unfold dXi
  rw [gr_fderiv_graph_inr hφ]
  exact (gr_fderiv_clm_apply ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero) _ _).symm

theorem gr_ddiff {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) : DifferentiableAt ℝ (fderiv ℝ φ) x :=
  (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

theorem gr_dd {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) (v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun x' => fderiv ℝ φ x' w) x v = fderiv ℝ (fderiv ℝ φ) x v w :=
  gr_fderiv_clm_apply (gr_ddiff hφ) v w

/-! ### Graphs are Lagrangian immersions -/

theorem gr_symm {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) (a b : Fin n) :
    fderiv ℝ (fderiv ℝ φ) x (ebn a) (ebn b) = fderiv ℝ (fderiv ℝ φ) x (ebn b) (ebn a) :=
  (hφ.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) (ebn a) (ebn b)

/-- Graphs are Lagrangian immersions (`D²φ` symmetric). -/
theorem isLagH_graphH {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hd : IsDarboux d O) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) (hO : ∀ x ∈ U, graphH φ x ∈ O) :
    IsLagH d (graphH φ) U := by
  have hcd : ∀ x ∈ U, ContDiffAt ℝ 2 φ x := fun x hx =>
    ((hφ.contDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top))
  refine ⟨hU, ?_, ?_, ?_⟩
  · refine contDiffOn_piLp' (p := 2) fun i => ?_
    rcases i with i | i
    · simp only [graphH]
      exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffOn
    · simp only [graphH]
      exact (hφ.fderiv_of_isOpen hU (m := ∞) (by exact_mod_cast le_rfl)).clm_apply contDiffOn_const
  · intro x hx v w hvw
    ext i
    have := congrArg (fun z => z (Sum.inl i)) hvw
    simpa [gr_fderiv_graph_inl (hcd x hx)] using this
  · intro x hx a b
    have hom := hd.om_can _ (hO x hx)
    simp only [hom, omegaCan, Fintype.sum_sum_type]
    simp [Matrix.fromBlocks, dXi_graphH_inl (hcd x hx), dXi_graphH_inr (hcd x hx), Matrix.one_apply]
    rw [gr_dd (hcd x hx), gr_dd (hcd x hx), gr_symm (hcd x hx)]
    ring

/-! ### The Lagrangian second fundamental form of a graph -/

theorem gr_iter3 {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (p q r : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 3 φ x ![p, q, r] = fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x p q r := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  rfl

theorem gr_ddXi_apply {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ ∞ φ x) (a b : Fin n) (j : Fin n ⊕ Fin n) :
    ddXi (graphH φ) x a b j = fderiv ℝ (fun x' => fderiv ℝ (graphH φ) x' (ebn b) j) x (ebn a) := by
  have hX2 : ContDiffAt ℝ 2 (graphH φ) x :=
    gr_contDiff_graph (m := 2) ((hφ.of_le (WithTop.coe_le_coe.2 le_top)))
  have hfX : DifferentiableAt ℝ (fderiv ℝ (graphH φ)) x :=
    (hX2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold ddXi
  rw [← gr_fderiv_clm_apply hfX]
  exact gr_fderiv_proj (hfX.clm_apply (differentiableAt_const _)) _ _

theorem gr_eventually {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ ∞ φ x) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 φ y := by
  have h2 : ContDiffAt ℝ 2 φ x := hφ.of_le (WithTop.coe_le_coe.2 le_top)
  exact h2.eventually (by simp)

theorem gr_ddXi_inl {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ ∞ φ x) (a b i : Fin n) : ddXi (graphH φ) x a b (Sum.inl i) = 0 := by
  rw [gr_ddXi_apply hφ]
  have : (fun x' => fderiv ℝ (graphH φ) x' (ebn b) (Sum.inl i)) =ᶠ[𝓝 x] fun _ => (ebn b : EuclideanSpace ℝ (Fin n)) i := by
    filter_upwards [gr_eventually hφ] with y hy
    exact gr_fderiv_graph_inl hy _ _
  rw [this.fderiv_eq]
  simp

theorem gr_ddXi_inr {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ ∞ φ x) (a b c : Fin n) :
    ddXi (graphH φ) x a b (Sum.inr c) = fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x (ebn a) (ebn b) (ebn c) := by
  rw [gr_ddXi_apply hφ]
  have : (fun x' => fderiv ℝ (graphH φ) x' (ebn b) (Sum.inr c)) =ᶠ[𝓝 x]
      fun x' => (fderiv ℝ (fderiv ℝ φ) x' (ebn b)) (ebn c) := by
    filter_upwards [gr_eventually hφ] with y hy
    exact gr_fderiv_graph_inr hy _ _
  rw [this.fderiv_eq]
  have h2 : ContDiffAt ℝ 2 φ x := hφ.of_le (WithTop.coe_le_coe.2 le_top)
  have h3 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) x :=
    ((hφ.of_le (m := 3) (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num) |>.differentiableAt one_ne_zero
  rw [gr_fderiv_clm_apply (f := fun x' => fderiv ℝ (fderiv ℝ φ) x' (ebn b)) (h3.clm_apply (differentiableAt_const _)),
    gr_fderiv_clm_apply (f := fderiv ℝ (fderiv ℝ φ)) h3]

/-- Blueprint Prop. `prop:scalar`(b): `C_{abc} = φ_{abc} + ω_can(e_c, Γ(e_a, e_b))`. -/
theorem CH_graphH {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hd : IsDarboux d O) {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ ∞ φ x) (hx : graphH φ x ∈ O) (a b c : Fin n) :
    CH d (graphH φ) x a b c =
      iteratedFDeriv ℝ 3 φ x ![ebn a, ebn b, ebn c] +
      ∑ k, ∑ l, omegaCan n k l * dXi (graphH φ) x c k *
        ∑ i, ∑ j, chr d (graphH φ x) i j l * dXi (graphH φ) x a i * dXi (graphH φ) x b j := by
  have h2 : ContDiffAt ℝ 2 φ x := hφ.of_le (WithTop.coe_le_coe.2 le_top)
  unfold CH BH
  simp only [hd.om_can _ hx, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [gr_iter3]
  simp only [omegaCan, Fintype.sum_sum_type]
  simp [Matrix.fromBlocks, Matrix.one_apply, dXi_graphH_inl h2, gr_ddXi_inl hφ, gr_ddXi_inr hφ]


/-! ### The vertical vector modulo tangent vectors -/

/-- Linear algebra: if `u` is `ω`-orthogonal to the columns of a Lagrangian injective `E`, then `u ∈ range E`. -/
theorem gr_exists_of_orth (E : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (H J Om : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hinj : Function.Injective E.mulVec) (hlag : Eᵀ * Om * E = 0) (hJ : J * J = -1)
    (hOm : Om = Jᵀ * H) (hH : Hᵀ = H) (hg : (Eᵀ * H * E) * (Eᵀ * H * E)⁻¹ = 1)
    (u : Fin n ⊕ Fin n → ℝ) (hu : (Eᵀ * Omᵀ) *ᵥ u = 0) : ∃ v : Fin n → ℝ, E *ᵥ v = u := by
  set G := Eᵀ * H * E with hG
  let Φ : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.mulVecLin (Eᵀ * Omᵀ)
  let V : Submodule ℝ (Fin n ⊕ Fin n → ℝ) := LinearMap.range (Matrix.mulVecLin E)
  have hVK : V ≤ LinearMap.ker Φ := by
    rintro _ ⟨v, rfl⟩
    have h0 : (Eᵀ * Omᵀ) * E = 0 := by
      have := congrArg Matrix.transpose hlag
      simpa [Matrix.transpose_mul, Matrix.mul_assoc] using this
    simp only [LinearMap.mem_ker, Φ, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h0,
      Matrix.zero_mulVec]
  have hOmT : Omᵀ = H * J := by rw [hOm, Matrix.transpose_mul, hH, Matrix.transpose_transpose]
  have key : ∀ c : Fin n → ℝ, (Eᵀ * Omᵀ) *ᵥ (J *ᵥ (E *ᵥ (G⁻¹ *ᵥ c))) = -c := by
    intro c
    rw [hOmT]
    simp only [Matrix.mulVec_mulVec]
    have : Eᵀ * (H * J) * (J * (E * G⁻¹)) = -1 := by
      calc Eᵀ * (H * J) * (J * (E * G⁻¹)) = Eᵀ * H * (J * J) * E * G⁻¹ := by simp only [Matrix.mul_assoc]
        _ = -(G * G⁻¹) := by rw [hJ]; simp [hG, Matrix.mul_assoc]
        _ = -1 := by rw [hg]
    rw [this, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hsurj : Function.Surjective Φ := by
    intro c
    refine ⟨-(J *ᵥ (E *ᵥ (G⁻¹ *ᵥ c))), ?_⟩
    simp only [Φ, Matrix.mulVecLin_apply, Matrix.mulVec_neg, key, neg_neg]
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h1
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h1
  have hV : Module.finrank ℝ V = n := by
    have : Function.Injective (Matrix.mulVecLin E) := hinj
    rw [show V = LinearMap.range (Matrix.mulVecLin E) from rfl, LinearMap.finrank_range_of_inj this]
    simp
  have hK : Module.finrank ℝ (LinearMap.ker Φ) = n := by omega
  have hVeq : V = LinearMap.ker Φ := Submodule.eq_of_le_of_finrank_eq hVK (by rw [hV, hK])
  have : u ∈ V := by rw [hVeq]; exact hu
  obtain ⟨v, hv⟩ := this
  exact ⟨v, hv⟩

theorem gr_fderiv_eq_sum (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) (k : Fin n ⊕ Fin n) :
    fderiv ℝ X x v k = ∑ a, v a * dXi X x a k := by
  have hv : v = ∑ a, v a • ebn a := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, dXi]

/-- The vertical vector `(0, ξ)` differs from `J DX(g⁻¹ ξ)` by a tangent vector, for a Lagrangian immersion into
Darboux data whose derivative has `inl`-part the identity, `∂_a X = (e_a, ·)` (as for a graph; blueprint
Prop. `prop:scalar`(d)). The extra hypothesis `hinl` is necessary: for a general Lagrangian immersion the statement is
false, e.g. `X(x) = (2x, 0)` in `ℂⁿ` gives `g = 4`, `J DX(g⁻¹ξ) = (0, ξ/2)`, and `(0, ξ/2)` is not tangent. -/
theorem vertical_sub_tangent {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hd : IsDarboux d O) {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hX : IsLagH d X U) (hXO : ∀ x ∈ U, X x ∈ O)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hinl : ∀ a i : Fin n, dXi X x a (Sum.inl i) = if a = i then 1 else 0) (ξ : Fin n → ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin n),
      (WithLp.toLp 2 (Sum.elim (fun _ => (0 : ℝ)) ξ) : EuclideanSpace ℝ (Fin n ⊕ Fin n)) =
        WithLp.toLp 2 (fun i => ∑ k, d.J (X x) i k *
          ∑ a, ∑ b, dXi X x a k * (gH d X x)⁻¹ a b * ξ b) + fderiv ℝ X x v := by
  classical
  have hyO := hXO x hx
  set E : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ := Matrix.of fun k a => dXi X x a k with hE
  set H := d.h (X x) with hHdef
  set J := d.J (X x) with hJdef
  set Om := d.om (X x) with hOmdef
  have hOmc : Om = omegaCan n := hd.om_can _ hyO
  have hOm : Om = Jᵀ * H := hd.om_eq _ hyO
  have hJJ : J * J = -1 := hd.J_sq _ hyO
  have hHs : Hᵀ = H := hd.h_symm _ hyO
  have hEv : ∀ (v : EuclideanSpace ℝ (Fin n)) k, fderiv ℝ X x v k = (E *ᵥ (fun a => v a)) k := by
    intro v k
    rw [gr_fderiv_eq_sum, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun a _ => by simp [hE, mul_comm]
  have hinjE : Function.Injective E.mulVec := by
    intro p q hpq
    have : fderiv ℝ X x (WithLp.toLp 2 p) = fderiv ℝ X x (WithLp.toLp 2 q) := by
      ext k
      rw [hEv, hEv]
      exact congrFun hpq k
    have := hX.inj x hx this
    exact congrArg WithLp.ofLp this
  have hlag : Eᵀ * Om * E = 0 := by
    ext a b
    have := hX.lag x hx a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hE, Matrix.of_apply, Finset.sum_mul,
      Matrix.zero_apply]
    rw [Finset.sum_comm]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hgH : gH d X x = Eᵀ * H * E := by
    ext a b
    simp only [gH, Matrix.mul_apply, Matrix.transpose_apply, hE, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hpos : (Eᵀ * H * E).PosDef := by
    have := (hd.h_pos _ hyO).conjTranspose_mul_mul_same hinjE
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hg : (Eᵀ * H * E) * (Eᵀ * H * E)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hpos.isUnit)
  set G := Eᵀ * H * E with hGdef
  have hOmT : Omᵀ = H * J := by rw [hOm, Matrix.transpose_mul, hHs, Matrix.transpose_transpose]
  have key : (Eᵀ * Omᵀ) *ᵥ (J *ᵥ (E *ᵥ (G⁻¹ *ᵥ ξ))) = -ξ := by
    rw [hOmT]
    simp only [Matrix.mulVec_mulVec]
    have : Eᵀ * (H * J) * (J * (E * G⁻¹)) = -1 := by
      calc Eᵀ * (H * J) * (J * (E * G⁻¹)) = Eᵀ * H * (J * J) * E * G⁻¹ := by simp only [Matrix.mul_assoc]
        _ = -(G * G⁻¹) := by rw [hJJ]; simp [hGdef, Matrix.mul_assoc]
        _ = -1 := by rw [hg]
    rw [this, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hfirst : (Eᵀ * Omᵀ) *ᵥ (Sum.elim (fun _ => (0 : ℝ)) ξ) = -ξ := by
    rw [← Matrix.mulVec_mulVec, hOmc]
    have : (omegaCan n)ᵀ *ᵥ (Sum.elim (fun _ => (0 : ℝ)) ξ) = Sum.elim (-ξ) 0 := by
      ext (i | i) <;>
        simp [omegaCan, Matrix.fromBlocks_transpose, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromBlocks, Matrix.one_apply]
    rw [this]
    ext b
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hE, hinl]
  obtain ⟨v', hv'⟩ := gr_exists_of_orth E H J Om hinjE hlag hJJ hOm hHs hg
    (Sum.elim (fun _ => (0 : ℝ)) ξ - J *ᵥ (E *ᵥ (G⁻¹ *ᵥ ξ)))
    (by rw [Matrix.mulVec_sub, hfirst, key]; simp)
  refine ⟨WithLp.toLp 2 v', ?_⟩
  ext i
  have hi := congrFun hv' i
  have hJE : (J *ᵥ (E *ᵥ (G⁻¹ *ᵥ ξ))) i =
      ∑ k, J i k * ∑ a, ∑ b, dXi X x a k * G⁻¹ a b * ξ b := by
    simp only [Matrix.mulVec, dotProduct, hE, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hgH]
  have hv2 := hEv (WithLp.toLp 2 v') i
  simp only [Pi.sub_apply] at hi
  simp only [PiLp.add_apply, WithLp.ofLp_add, Pi.add_apply]
  rw [hv2, ← hJE]
  simp only [WithLp.ofLp_toLp]
  rw [hi]
  ring

/-- The version of `vertical_sub_tangent` for graphs. -/
theorem vertical_sub_tangent_graphH {d : AKData (Fin n ⊕ Fin n)}
    {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hd : IsDarboux d O)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) (hO : ∀ x ∈ U, graphH φ x ∈ O)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (ξ : Fin n → ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin n),
      (WithLp.toLp 2 (Sum.elim (fun _ => (0 : ℝ)) ξ) : EuclideanSpace ℝ (Fin n ⊕ Fin n)) =
        WithLp.toLp 2 (fun i => ∑ k, d.J (graphH φ x) i k *
          ∑ a, ∑ b, dXi (graphH φ) x a k * (gH d (graphH φ) x)⁻¹ a b * ξ b) + fderiv ℝ (graphH φ) x v :=
  vertical_sub_tangent hd (isLagH_graphH hd hU hφ hO) hO hx
    (dXi_graphH_inl ((hφ.contDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top))) ξ

/-- info: 'CWFlow.AK.dXi_graphH_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dXi_graphH_inl

/-- info: 'CWFlow.AK.dXi_graphH_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dXi_graphH_inr

/-- info: 'CWFlow.AK.isLagH_graphH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isLagH_graphH

/-- info: 'CWFlow.AK.CH_graphH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH_graphH

/-- info: 'CWFlow.AK.vertical_sub_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vertical_sub_tangent

/-- info: 'CWFlow.AK.vertical_sub_tangent_graphH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vertical_sub_tangent_graphH


end CWFlow.AK
