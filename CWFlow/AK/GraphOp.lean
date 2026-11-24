import CWFlow.AK.PotJet
import CWFlow.AK.Graph

/-!
# The scalar operator `φ ↦ pot[X_φ]` on jets (blueprint §`ss:graphs`, Proposition `prop:scalar`)

For a graph `X_φ(x) = (x, Dφ(x))` in Darboux data, the potential `pot[X_φ](x)` is a function of the point `x` and
the jet `z = (Dφ, D²φ, D³φ, D⁴φ)(x)`, a tuple in
`(𝔼 →L[ℝ] ℝ) × (𝔼 [×2]→L[ℝ] ℝ) × (𝔼 [×3]→L[ℝ] ℝ) × (𝔼 [×4]→L[ℝ] ℝ)` (`𝔼 = ℝⁿ`).

* `graphPt y ξ = (y, ξ(e_·))`, `graphJet y z` (the 2-jet of the graph) and `graphTop S` (its third derivative), with
  `iteratedFDeriv ℝ k (graphH φ) x` identified in `iter1_graphH`, `iter2_graphH`, `iter3_graphH`.
  Slot convention (Mathlib's): `D^k X_φ(v₁, …, v_k) = (·, D^{k+1}φ(v₁, …, v_k, e_·))`, the `e_·` slot is the last one.
* `PD d (y, z) = PotH d (graphJet y z) (graphTop z.2.2.2)`, `gD` (induced metric), `CD` (cometric `η ↦ g⁻¹η`).
* (a) `potH_graphH_eq_PD`, (b) `contDiffAt_PD`, (c) `contDiffAt_CD`, (d) `CD_symm`, `CD_pos`,
  (e) `PD_add_top` (principal part `−g^{ab} g^{ce} ζ(e_a, e_c, e_e, e_b)`), (f) `PD_add_top_CD`.

Helpers are prefixed `go_`.
-/

open scoped ContDiff Matrix Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)
local notation "𝕁" => (𝔼 →L[ℝ] ℝ) × (𝔼 [×2]→L[ℝ] ℝ) × (𝔼 [×3]→L[ℝ] ℝ) × (𝔼 [×4]→L[ℝ] ℝ)

/-! ### Linear pieces -/

/-- The horizontal embedding `y ↦ (y, 0)`. -/
noncomputable def horL : 𝔼 →L[ℝ] 𝕎 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (Sum.elim (fun a => y a) (fun _ => (0 : ℝ)))
      map_add' := fun y y' => by ext (i | i) <;> simp
      map_smul' := fun c y => by ext (i | i) <;> simp }

/-- The vertical embedding `η ↦ (0, η(e_·))`. -/
noncomputable def vertL : (𝔼 →L[ℝ] ℝ) →L[ℝ] 𝕎 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun η => WithLp.toLp 2 (Sum.elim (fun _ => (0 : ℝ)) (fun a => η (ebn a)))
      map_add' := fun η η' => by ext (i | i) <;> simp
      map_smul' := fun c η => by ext (i | i) <;> simp }

theorem horL_apply (y : 𝔼) : horL y = WithLp.toLp 2 (Sum.elim (fun a => y a) (fun _ => (0 : ℝ))) := rfl

theorem vertL_apply (η : 𝔼 →L[ℝ] ℝ) :
    vertL η = WithLp.toLp 2 (Sum.elim (fun _ => (0 : ℝ)) (fun a => η (ebn a))) := rfl

/-- `T ↦ ((v₁, …, v_k) ↦ (0, T(v₁, …, v_k, e_·)))`, a continuous linear map. -/
noncomputable def vertK (k : ℕ) : (𝔼 [×(k + 1)]→L[ℝ] ℝ) →L[ℝ] (𝔼 [×k]→L[ℝ] 𝕎) :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => 𝔼) (𝔼 →L[ℝ] ℝ) 𝕎 vertL).comp
    (continuousMultilinearCurryRightEquiv' ℝ k 𝔼 ℝ).toContinuousLinearEquiv.toContinuousLinearMap

theorem vertK_apply (k : ℕ) (T : 𝔼 [×(k + 1)]→L[ℝ] ℝ) (m : Fin k → 𝔼) :
    vertK k T m = WithLp.toLp 2 (Sum.elim (fun _ => (0 : ℝ)) (fun a => T (Fin.snoc m (ebn a)))) := by
  simp [vertK, vertL_apply]

theorem go_snoc1 (v x : 𝔼) : (Fin.snoc ![v] x : Fin 2 → 𝔼) = ![v, x] := by
  funext i; fin_cases i <;> rfl

theorem go_snoc2 (v w x : 𝔼) : (Fin.snoc ![v, w] x : Fin 3 → 𝔼) = ![v, w, x] := by
  funext i; fin_cases i <;> rfl

theorem go_snoc3 (u v w x : 𝔼) : (Fin.snoc ![u, v, w] x : Fin 4 → 𝔼) = ![u, v, w, x] := by
  funext i; fin_cases i <;> rfl

/-! ### The graph jet -/

/-- The point `(y, ξ(e_·))` of the graph. -/
noncomputable def graphPt (y : 𝔼) (ξ : 𝔼 →L[ℝ] ℝ) : 𝕎 :=
  WithLp.toLp 2 (Sum.elim (fun a => y a) (fun a => ξ (ebn a)))

theorem graphH_eq_graphPt (φ : 𝔼 → ℝ) (x : 𝔼) : graphH φ x = graphPt x (fderiv ℝ φ x) := rfl

theorem graphPt_eq (y : 𝔼) (ξ : 𝔼 →L[ℝ] ℝ) : graphPt y ξ = horL y + vertL ξ := by
  ext (i | i) <;> simp [graphPt, horL_apply, vertL_apply]

/-- The first-order part of the graph jet: `v ↦ (v, H(v, e_·))`. -/
noncomputable def graphL (H : 𝔼 [×2]→L[ℝ] ℝ) : 𝔼 [×1]→L[ℝ] 𝕎 :=
  (continuousMultilinearCurryFin1 ℝ 𝔼 𝕎).symm horL + vertK 1 H

theorem graphL_apply' (H : 𝔼 [×2]→L[ℝ] ℝ) (m : Fin 1 → 𝔼) :
    graphL H m = WithLp.toLp 2 (Sum.elim (fun a => m 0 a) (fun a => H (Fin.snoc m (ebn a)))) := by
  ext (i | i) <;> simp [graphL, vertK_apply, horL_apply]

theorem graphL_apply (H : 𝔼 [×2]→L[ℝ] ℝ) (v : 𝔼) :
    graphL H ![v] = WithLp.toLp 2 (Sum.elim (fun a => v a) (fun a => H ![v, ebn a])) := by
  simp [graphL_apply', go_snoc1]

theorem graphL_inj (H : 𝔼 [×2]→L[ℝ] ℝ) : Function.Injective (fun v : 𝔼 => graphL H ![v]) := by
  intro v w h
  ext i
  have := congrArg (fun u : 𝕎 => u (Sum.inl i)) h
  simpa [graphL_apply] using this

/-- The 2-jet `(X_φ, DX_φ, D²X_φ)(y)` of a graph in terms of the jet `z = (Dφ, D²φ, D³φ, D⁴φ)(y)`. -/
noncomputable def graphJet (y : 𝔼) (z : 𝕁) : Jet2 n (Fin n ⊕ Fin n) :=
  (graphPt y z.1, graphL z.2.1, vertK 2 z.2.2.1)

/-- The third derivative `D³X_φ(y)` of a graph in terms of `S = D⁴φ(y)`. -/
noncomputable def graphTop (S : 𝔼 [×4]→L[ℝ] ℝ) : 𝔼 [×3]→L[ℝ] 𝕎 :=
  vertK 3 S

theorem graphJet_L_apply (y : 𝔼) (z : 𝕁) (v : 𝔼) :
    (graphJet y z).2.1 ![v] = WithLp.toLp 2 (Sum.elim (fun a => v a) (fun a => z.2.1 ![v, ebn a])) :=
  graphL_apply _ _

theorem graphJet_Q_apply (y : 𝔼) (z : 𝕁) (v w : 𝔼) :
    (graphJet y z).2.2 ![v, w] = WithLp.toLp 2 (Sum.elim (fun _ => (0 : ℝ)) (fun a => z.2.2.1 ![v, w, ebn a])) := by
  simp [graphJet, vertK_apply, go_snoc2]

theorem graphTop_apply (S : 𝔼 [×4]→L[ℝ] ℝ) (u v w : 𝔼) :
    graphTop S ![u, v, w] = WithLp.toLp 2 (Sum.elim (fun _ => (0 : ℝ)) (fun a => S ![u, v, w, ebn a])) := by
  simp [graphTop, vertK_apply, go_snoc3]

theorem graphTop_add (S S' : 𝔼 [×4]→L[ℝ] ℝ) : graphTop (S + S') = graphTop S + graphTop S' :=
  map_add (vertK 3) S S'

/-! ### Derivatives of the graph -/

theorem go_iter_comp {f : 𝔼 → 𝕎} {x : 𝔼} (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) (m : Fin k → 𝔼)
    (j : Fin n ⊕ Fin n) :
    iteratedFDeriv ℝ k f x m j = iteratedFDeriv ℝ k (fun x' => f x' j) x m := by
  have h := (EuclideanSpace.proj j : 𝕎 →L[ℝ] ℝ).iteratedFDeriv_comp_left hf (i := k)
    (by exact_mod_cast le_top)
  have he : (fun x' => f x' j) = (EuclideanSpace.proj j : 𝕎 →L[ℝ] ℝ) ∘ f := by
    funext x'; simp
  rw [he, h]
  simp

theorem go_iter_clm (L : 𝔼 →L[ℝ] ℝ) (k : ℕ) (x : 𝔼) (m : Fin (k + 2) → 𝔼) :
    iteratedFDeriv ℝ (k + 2) (⇑L) x m = 0 := by
  rw [iteratedFDeriv_succ_apply_right]
  have hL : (fun y => fderiv ℝ (⇑L) y) = fun _ => L := funext fun y => L.fderiv
  rw [hL, iteratedFDeriv_const_of_ne (Nat.add_one_ne_zero k)]
  rfl

theorem go_iter_inr {φ : 𝔼 → ℝ} {x : 𝔼} (hφ : ContDiffAt ℝ ∞ φ x) (k : ℕ) (m : Fin k → 𝔼) (v : 𝔼) :
    iteratedFDeriv ℝ k (fun x' => fderiv ℝ φ x' v) x m = iteratedFDeriv ℝ (k + 1) φ x (Fin.snoc m v) := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ φ) x := hφ.fderiv_right (m := ∞) (by simp)
  have h := (ContinuousLinearMap.apply ℝ ℝ v : (𝔼 →L[ℝ] ℝ) →L[ℝ] ℝ).iteratedFDeriv_comp_left h1 (i := k)
    (by exact_mod_cast le_top)
  have he : (fun x' => fderiv ℝ φ x' v) = (ContinuousLinearMap.apply ℝ ℝ v : (𝔼 →L[ℝ] ℝ) →L[ℝ] ℝ) ∘
      fderiv ℝ φ := rfl
  rw [he, h, iteratedFDeriv_succ_apply_right]
  simp only [Fin.init_snoc, Fin.snoc_last]
  rfl

theorem go_cd_graph {φ : 𝔼 → ℝ} {x : 𝔼} (hφ : ContDiffAt ℝ ∞ φ x) : ContDiffAt ℝ ∞ (graphH φ) x := by
  refine contDiffAt_piLp' (p := 2) fun i => ?_
  rcases i with i | i
  · simp only [graphH]
    exact (EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ).contDiff.contDiffAt
  · simp only [graphH]
    exact (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem go_inl_eq (φ : 𝔼 → ℝ) (i : Fin n) :
    (fun x' => graphH φ x' (Sum.inl i)) = ⇑(EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ) := by
  funext x'; simp [graphH]

theorem go_inr_eq (φ : 𝔼 → ℝ) (i : Fin n) :
    (fun x' => graphH φ x' (Sum.inr i)) = fun x' => fderiv ℝ φ x' (ebn i) := by
  funext x'; simp [graphH]

theorem iter1_graphH {φ : 𝔼 → ℝ} {x : 𝔼} (hφ : ContDiffAt ℝ ∞ φ x) :
    iteratedFDeriv ℝ 1 (graphH φ) x = graphL (iteratedFDeriv ℝ 2 φ x) := by
  ext m j
  rw [go_iter_comp (go_cd_graph hφ), graphL_apply']
  rcases j with i | i
  · rw [go_inl_eq, iteratedFDeriv_one_apply, ContinuousLinearMap.fderiv]; simp
  · rw [go_inr_eq, go_iter_inr hφ]; simp

theorem iter2_graphH {φ : 𝔼 → ℝ} {x : 𝔼} (hφ : ContDiffAt ℝ ∞ φ x) :
    iteratedFDeriv ℝ 2 (graphH φ) x = vertK 2 (iteratedFDeriv ℝ 3 φ x) := by
  ext m j
  rw [go_iter_comp (go_cd_graph hφ), vertK_apply]
  rcases j with i | i
  · rw [go_inl_eq, go_iter_clm (k := 0)]; simp
  · rw [go_inr_eq, go_iter_inr hφ]; simp

theorem iter3_graphH {φ : 𝔼 → ℝ} {x : 𝔼} (hφ : ContDiffAt ℝ ∞ φ x) :
    iteratedFDeriv ℝ 3 (graphH φ) x = graphTop (iteratedFDeriv ℝ 4 φ x) := by
  ext m j
  rw [go_iter_comp (go_cd_graph hφ), graphTop, vertK_apply]
  rcases j with i | i
  · rw [go_inl_eq, go_iter_clm (k := 1)]; simp
  · rw [go_inr_eq, go_iter_inr hφ]; simp


/-! ### The operator on jets -/

section op

variable {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}

/-- The potential of a graph as a function of the point and the jet `(Dφ, D²φ, D³φ, D⁴φ)`. -/
noncomputable def PD (d : AKData (Fin n ⊕ Fin n)) (p : 𝔼 × 𝕁) : ℝ :=
  PotH d (graphJet p.1 p.2) (graphTop p.2.2.2.2)

/-- The 2-jet of a graph from `(y, Dφ, D²φ)` (with zero second-order part, which `gJ` does not see). -/
noncomputable def jetD (p : 𝔼 × (𝔼 →L[ℝ] ℝ) × (𝔼 [×2]→L[ℝ] ℝ)) : Jet2 n (Fin n ⊕ Fin n) :=
  (graphPt p.1 p.2.1, graphL p.2.2, 0)

/-- The induced metric of the graph, as a function of `(y, Dφ, D²φ)`. -/
noncomputable def gD (d : AKData (Fin n ⊕ Fin n)) (p : 𝔼 × (𝔼 →L[ℝ] ℝ) × (𝔼 [×2]→L[ℝ] ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  gJ d (jetD p)

theorem gJ_graphJet (d : AKData (Fin n ⊕ Fin n)) (y : 𝔼) (z : 𝕁) :
    gJ d (graphJet y z) = gD d (y, z.1, z.2.1) := rfl

/-- The cometric `η ↦ g⁻¹ η = ∑_{a,b} g^{ab} η(e_b) e_a` of the graph. -/
noncomputable def CD (d : AKData (Fin n ⊕ Fin n)) (p : 𝔼 × (𝔼 →L[ℝ] ℝ) × (𝔼 [×2]→L[ℝ] ℝ)) :
    (𝔼 →L[ℝ] ℝ) →L[ℝ] 𝔼 :=
  ∑ a, ∑ b,
    (ContinuousLinearMap.apply ℝ ℝ (ebn b) : (𝔼 →L[ℝ] ℝ) →L[ℝ] ℝ).smulRight ((gD d p)⁻¹ a b • ebn a)

@[simp] theorem CD_apply (d : AKData (Fin n ⊕ Fin n)) (p : 𝔼 × (𝔼 →L[ℝ] ℝ) × (𝔼 [×2]→L[ℝ] ℝ))
    (η : 𝔼 →L[ℝ] ℝ) : CD d p η = ∑ a, ∑ b, ((gD d p)⁻¹ a b * η (ebn b)) • ebn a := by
  simp [CD, smul_smul, mul_comm]

theorem CD_proj (d : AKData (Fin n ⊕ Fin n)) (p : 𝔼 × (𝔼 →L[ℝ] ℝ) × (𝔼 [×2]→L[ℝ] ℝ)) (c : Fin n) :
    CD d p (EuclideanSpace.proj c) = ∑ a, (gD d p)⁻¹ a c • ebn a := by
  rw [CD_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [PiLp.single_apply]

/-! #### Smoothness -/

theorem go_cd_graphPt : ContDiff ℝ ∞ (fun q : 𝔼 × (𝔼 →L[ℝ] ℝ) => graphPt q.1 q.2) := by
  have h : (fun q : 𝔼 × (𝔼 →L[ℝ] ℝ) => graphPt q.1 q.2) = fun q => horL q.1 + vertL q.2 :=
    funext fun q => graphPt_eq _ _
  rw [h]
  exact (horL.contDiff.comp contDiff_fst).add (vertL.contDiff.comp contDiff_snd)

theorem go_cd_graphL : ContDiff ℝ ∞ (fun H : 𝔼 [×2]→L[ℝ] ℝ => graphL H) := by
  show ContDiff ℝ ∞
    (fun H : 𝔼 [×2]→L[ℝ] ℝ => (continuousMultilinearCurryFin1 ℝ 𝔼 𝕎).symm horL + vertK 1 H)
  exact contDiff_const.add (vertK 1).contDiff

theorem go_cd_jetmap : ContDiff ℝ ∞ (fun p : 𝔼 × 𝕁 =>
    ((graphJet p.1 p.2, graphTop p.2.2.2.2) : Jet2 n (Fin n ⊕ Fin n) × (𝔼 [×3]→L[ℝ] 𝕎))) := by
  unfold graphJet graphTop
  refine ContDiff.prodMk (ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)) ?_
  · exact go_cd_graphPt.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  · exact go_cd_graphL.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  · exact (vertK 2).contDiff.comp
      (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  · exact (vertK 3).contDiff.comp
      (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))

theorem go_cd_jetD : ContDiff ℝ ∞ (fun q : 𝔼 × (𝔼 →L[ℝ] ℝ) × (𝔼 [×2]→L[ℝ] ℝ) => jetD q) := by
  unfold jetD
  exact ContDiff.prodMk (go_cd_graphPt.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
    (ContDiff.prodMk (go_cd_graphL.comp (contDiff_snd.comp contDiff_snd)) contDiff_const)

/-- Blueprint Prop. `prop:scalar`, smoothness: `PD` is `C^∞` near every jet whose point lies in `O`. -/
theorem contDiffAt_PD (hd : IsDarboux d O) {p : 𝔼 × 𝕁} (hp : graphPt p.1 p.2.1 ∈ O) :
    ContDiffAt ℝ ∞ (PD d) p := by
  have h := contDiffAt_PotH (p := graphJet p.1 p.2) hd.toIsAK hp (graphL_inj p.2.2.1)
    (graphTop p.2.2.2.2)
  exact h.comp p go_cd_jetmap.contDiffAt

theorem gD_posDef (hd : IsDarboux d O) {p : 𝔼 × (𝔼 →L[ℝ] ℝ) × (𝔼 [×2]→L[ℝ] ℝ)}
    (hp : graphPt p.1 p.2.1 ∈ O) : (gD d p).PosDef :=
  pj_gJ_posdef (p := jetD p) hd.toIsAK hp (graphL_inj p.2.2)

theorem go_cd_ginv (hd : IsDarboux d O) {p : 𝔼 × (𝔼 →L[ℝ] ℝ) × (𝔼 [×2]→L[ℝ] ℝ)}
    (hp : graphPt p.1 p.2.1 ∈ O) (a b : Fin n) :
    ContDiffAt ℝ ∞ (fun q => (gD d q)⁻¹ a b) p :=
  (pj_cd_ginv (p := jetD p) hd.toIsAK hp (graphL_inj p.2.2) a b).comp p go_cd_jetD.contDiffAt

/-- The cometric is `C^∞` near every jet whose point lies in `O`. -/
theorem contDiffAt_CD (hd : IsDarboux d O) {p : 𝔼 × (𝔼 →L[ℝ] ℝ) × (𝔼 [×2]→L[ℝ] ℝ)}
    (hp : graphPt p.1 p.2.1 ∈ O) : ContDiffAt ℝ ∞ (CD d) p := by
  show ContDiffAt ℝ ∞ (fun q => ∑ a, ∑ b,
    (ContinuousLinearMap.apply ℝ ℝ (ebn b) : (𝔼 →L[ℝ] ℝ) →L[ℝ] ℝ).smulRight ((gD d q)⁻¹ a b • ebn a)) p
  exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
    contDiffAt_const.smulRight ((go_cd_ginv hd hp a b).smul contDiffAt_const)

/-! #### The cometric is symmetric and positive -/

theorem go_ginv_symm (hd : IsDarboux d O) {p : 𝔼 × (𝔼 →L[ℝ] ℝ) × (𝔼 [×2]→L[ℝ] ℝ)}
    (hp : graphPt p.1 p.2.1 ∈ O) (i j : Fin n) : (gD d p)⁻¹ i j = (gD d p)⁻¹ j i := by
  simpa using ((gD_posDef hd hp).inv.isHermitian.apply i j).symm

/-- The cometric is symmetric (for every `D²φ`, symmetric or not). -/
theorem CD_symm (hd : IsDarboux d O) {p : 𝔼 × (𝔼 →L[ℝ] ℝ) × (𝔼 [×2]→L[ℝ] ℝ)}
    (hp : graphPt p.1 p.2.1 ∈ O) (ξ η : 𝔼 →L[ℝ] ℝ) : ξ (CD d p η) = η (CD d p ξ) := by
  simp only [CD_apply, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [go_ginv_symm hd hp b a]
  ring

/-- The cometric is positive definite (for every `D²φ`, symmetric or not). -/
theorem CD_pos (hd : IsDarboux d O) {p : 𝔼 × (𝔼 →L[ℝ] ℝ) × (𝔼 [×2]→L[ℝ] ℝ)}
    (hp : graphPt p.1 p.2.1 ∈ O) (ξ : 𝔼 →L[ℝ] ℝ) (hξ : ξ ≠ 0) : 0 < ξ (CD d p ξ) := by
  have hx : (fun a => ξ (ebn a)) ≠ 0 := by
    intro h0
    apply hξ
    ext v
    have hv : v = ∑ a, v a • ebn a := by
      ext j; simp [Pi.single_apply]
    have hz : ∀ a, ξ (ebn a) = 0 := fun a => congrFun h0 a
    rw [hv]
    simp [map_sum, map_smul, hz]
  have h := (gD_posDef hd hp).inv.dotProduct_mulVec_pos hx
  have heq : ξ (CD d p ξ) =
      star (fun a => ξ (ebn a)) ⬝ᵥ ((gD d p)⁻¹ *ᵥ fun a => ξ (ebn a)) := by
    simp only [CD_apply, map_sum, map_smul, smul_eq_mul, dotProduct, Matrix.mulVec, Pi.star_apply,
      star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [heq]
  exact h

/-! #### Affine dependence on `D⁴φ` -/

theorem go_om_inner (H : 𝔼 [×2]→L[ℝ] ℝ) (ζ : 𝔼 [×4]→L[ℝ] ℝ) (a b c e : Fin n) :
    ∑ k, ∑ l, omegaCan n k l * graphL H ![ebn b] k * graphTop ζ ![ebn a, ebn c, ebn e] l =
      ζ ![ebn a, ebn c, ebn e, ebn b] := by
  simp only [graphL_apply, graphTop_apply, omegaCan, Fintype.sum_sum_type]
  simp [Matrix.fromBlocks, Matrix.one_apply, PiLp.single_apply]

/-- Blueprint Prop. `prop:scalar`, the principal part: `PD` is affine in `D⁴φ` with principal coefficient
`−g^{ab} g^{ce} ζ(e_a, e_c, e_e, e_b)`. No symmetry of `D²φ` is needed. -/
theorem PD_add_top (hd : IsDarboux d O) {y : 𝔼} {z : 𝕁} (hy : graphPt y z.1 ∈ O)
    (ζ : 𝔼 [×4]→L[ℝ] ℝ) :
    PD d (y, (z.1, z.2.1, z.2.2.1, z.2.2.2 + ζ)) = PD d (y, z) -
      ∑ a, ∑ b, ∑ c, ∑ e, (gD d (y, z.1, z.2.1))⁻¹ a b * (gD d (y, z.1, z.2.1))⁻¹ c e *
        ζ ![ebn a, ebn c, ebn e, ebn b] := by
  have h := PotH_add_top (p := graphJet y z) hd.toIsAK hy (graphL_inj z.2.1) (graphTop z.2.2.2)
    (graphTop ζ)
  have hPD : PD d (y, (z.1, z.2.1, z.2.2.1, z.2.2.2 + ζ)) =
      PotH d (graphJet y z) (graphTop z.2.2.2 + graphTop ζ) := by
    show PotH d (graphJet y z) (graphTop (z.2.2.2 + ζ)) = _
    rw [graphTop_add]
  rw [hPD, h, show (graphJet y z).2.1 = graphL z.2.1 from rfl,
    show gJ d (graphJet y z) = gD d (y, z.1, z.2.1) from rfl,
    show (graphJet y z).1 = graphPt y z.1 from rfl, hd.om_can _ hy]
  simp only [go_om_inner]
  rfl

theorem go_expand34 (ζ : 𝔼 [×4]→L[ℝ] ℝ) (u v : 𝔼) (s t : Fin n → ℝ) :
    ζ ![u, v, ∑ e, s e • ebn e, ∑ b, t b • ebn b] =
      ∑ e, ∑ b, s e * t b * ζ ![u, v, ebn e, ebn b] := by
  have h4 : ∀ x w : 𝔼, ζ ![u, v, x, w] = ζ.toContinuousLinearMap ![u, v, x, 0] 3 w := by
    intro x w
    rw [ContinuousMultilinearMap.toContinuousLinearMap_apply]
    congr 1
    funext i; fin_cases i <;> rfl
  have h3 : ∀ x w : 𝔼, ζ ![u, v, x, w] = ζ.toContinuousLinearMap ![u, v, 0, w] 2 x := by
    intro x w
    rw [ContinuousMultilinearMap.toContinuousLinearMap_apply]
    congr 1
    funext i; fin_cases i <;> rfl
  have e4 : ∀ x : 𝔼, ζ ![u, v, x, ∑ b, t b • ebn b] = ∑ b, t b * ζ ![u, v, x, ebn b] := by
    intro x
    rw [h4, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul, ← h4]
  have e3 : ∀ w : 𝔼, ζ ![u, v, ∑ e, s e • ebn e, w] = ∑ e, s e * ζ ![u, v, ebn e, w] := by
    intro w
    rw [h3, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul, ← h3]
  rw [e4]
  simp only [e3, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `PD_add_top` with the principal part written with the cometric:
`−∑_{a,c} ζ(e_a, e_c, g⁻¹(dx^c), g⁻¹(dx^a))`. -/
theorem PD_add_top_CD (hd : IsDarboux d O) {y : 𝔼} {z : 𝕁} (hy : graphPt y z.1 ∈ O)
    (ζ : 𝔼 [×4]→L[ℝ] ℝ) :
    PD d (y, (z.1, z.2.1, z.2.2.1, z.2.2.2 + ζ)) = PD d (y, z) -
      ∑ a, ∑ c, ζ ![ebn a, ebn c, CD d (y, z.1, z.2.1) (EuclideanSpace.proj c),
        CD d (y, z.1, z.2.1) (EuclideanSpace.proj a)] := by
  rw [PD_add_top hd hy]
  congr 1
  simp only [CD_proj, go_expand34]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
  rw [go_ginv_symm hd hy e c, go_ginv_symm hd hy b a]
  ring

/-! #### Locality -/

/-- Blueprint Prop. `prop:scalar`(a): the potential of a graph is `PD` of its jet. -/
theorem potH_graphH_eq_PD (hd : IsDarboux d O) {U : Set 𝔼} (hU : IsOpen U) {φ : 𝔼 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) (hO : ∀ x ∈ U, graphH φ x ∈ O) {x : 𝔼} (hx : x ∈ U) :
    potH d (graphH φ) x = PD d (x, fderiv ℝ φ x, iteratedFDeriv ℝ 2 φ x, iteratedFDeriv ℝ 3 φ x,
      iteratedFDeriv ℝ 4 φ x) := by
  have hφx : ContDiffAt ℝ ∞ φ x := hφ.contDiffAt (hU.mem_nhds hx)
  rw [potH_eq_PotH hd.toIsAK (isLagH_graphH hd hU hφ hO) hO hx, iter1_graphH hφx, iter2_graphH hφx,
    iter3_graphH hφx]
  rfl

end op

/-- info: 'CWFlow.AK.potH_graphH_eq_PD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potH_graphH_eq_PD

/-- info: 'CWFlow.AK.contDiffAt_PD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffAt_PD

/-- info: 'CWFlow.AK.PD_add_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PD_add_top

end CWFlow.AK
