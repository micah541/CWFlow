import CWFlow.AK.PullbackData
import CWFlow.AK.CotDarboux
import CWFlow.Weinstein.Interface

/-!
# Pullbacks of almost Kähler data at a point; Darboux data glued from charts (tier 2, W6)

Tools for the end of the Weinstein step (`AK/WeinsteinAK.lean`), where the Darboux data on the cotangent chart of
`α` are defined pointwise, at `w`, as the pullback `Ψ_α*(A.d p)` computed in the chart of `N` at `p = Ψ_α w`.

* `PbAt d d' T y`: the relation `IsPullback` at the single point `y` (`isPullback_iff_pbAt`).
* `jacW_comp` (chain rule for Jacobian matrices) and `jacW_congr` (locality).
* `pbAt_pullData` (`pullData d T` is a pullback of `d` where `DT` is invertible), `pbAt_comp` (pullbacks compose),
  `pbAt_congr` (only the germ of `T` matters), `pbAt_unique` (a pullback by a map with left invertible Jacobian
  is unique), `pbAt_of_eq`.
* `isAK_of_eqOn`, `isDarboux_of_eqOn` (data equal on an open set), `isDarboux_of_local` (being Darboux is local).
* `omegaCan_mul_self` (`ω_can² = −1`) and `inv_of_symp`: if `Aᵀ ω A = ω_can` and `#ι = 2n` then `A` is invertible.
* `hasFDerivAt_fromW`, `omCanW_fromW` (the canonical form of `𝔼 × 𝔼*`, read through `fromW`, is the blueprint's
  `omCanW` on `𝕎`), `pullback2_congr_form` (the pullback at `q` sees the form only at `Φ q`).
-/

open Set Filter
open scoped ContDiff Matrix Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

/-! ### The pullback relation at a point -/

section Point

variable {κ₁ : Type*} [Fintype κ₁] [DecidableEq κ₁] {κ₂ : Type*} [Fintype κ₂] [DecidableEq κ₂]
  {κ₃ : Type*} [Fintype κ₃] [DecidableEq κ₃]

/-- `d` is the pullback of `d'` by `T` at the point `y` (the condition of `IsPullback` at `y`). -/
def PbAt (d : AKData κ₁) (d' : AKData κ₂) (T : EuclideanSpace ℝ κ₁ → EuclideanSpace ℝ κ₂)
    (y : EuclideanSpace ℝ κ₁) : Prop :=
  d.h y = (jacW T y)ᵀ * d'.h (T y) * jacW T y ∧ d'.J (T y) * jacW T y = jacW T y * d.J y ∧
    d.om y = (jacW T y)ᵀ * d'.om (T y) * jacW T y

theorem isPullback_iff_pbAt {d : AKData κ₁} {d' : AKData κ₂}
    {T : EuclideanSpace ℝ κ₁ → EuclideanSpace ℝ κ₂} {O : Set (EuclideanSpace ℝ κ₁)} :
    IsPullback d d' T O ↔ ∀ y ∈ O, PbAt d d' T y :=
  Iff.rfl

/-- The chain rule for Jacobian matrices. -/
theorem jacW_comp {T₁ : EuclideanSpace ℝ κ₁ → EuclideanSpace ℝ κ₂}
    {T₂ : EuclideanSpace ℝ κ₂ → EuclideanSpace ℝ κ₃} {y : EuclideanSpace ℝ κ₁}
    (hT₂ : DifferentiableAt ℝ T₂ (T₁ y)) (hT₁ : DifferentiableAt ℝ T₁ y) :
    jacW (T₂ ∘ T₁) y = jacW T₂ (T₁ y) * jacW T₁ y := by
  ext j i
  have e1 : jacW (T₂ ∘ T₁) y j i = fderiv ℝ (T₂ ∘ T₁) y (ebW i) j := rfl
  rw [e1, fderiv_comp y hT₂ hT₁, ContinuousLinearMap.comp_apply, iv_jac_apply T₂ (T₁ y),
    Matrix.mul_apply]
  rfl

/-- The Jacobian matrix at `y` depends only on the germ at `y`. -/
theorem jacW_congr {G G' : EuclideanSpace ℝ κ₁ → EuclideanSpace ℝ κ₂} {y : EuclideanSpace ℝ κ₁}
    (h : G' =ᶠ[𝓝 y] G) : jacW G' y = jacW G y := by
  ext j i
  have e1 : jacW G' y j i = fderiv ℝ G' y (ebW i) j := rfl
  have e2 : jacW G y j i = fderiv ℝ G y (ebW i) j := rfl
  rw [e1, e2, h.fderiv_eq (𝕜 := ℝ)]

/-- `pullData d T` is the pullback of `d` by `T` wherever `DT` is invertible. -/
theorem pbAt_pullData {d : AKData κ₂} {T : EuclideanSpace ℝ κ₁ → EuclideanSpace ℝ κ₂}
    {y : EuclideanSpace ℝ κ₁} {B : Matrix κ₁ κ₂ ℝ} (hBA : B * jacW T y = 1) (hAB : jacW T y * B = 1) :
    PbAt (pullData d T) d T y := by
  refine ⟨rfl, ?_, rfl⟩
  show d.J (T y) * jacW T y = jacW T y * (linv (jacW T y) * d.J (T y) * jacW T y)
  rw [linv_eq hBA hAB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB, Matrix.one_mul]

/-- Pullbacks compose. -/
theorem pbAt_comp {d₁ : AKData κ₁} {d₂ : AKData κ₂} {d₃ : AKData κ₃}
    {T₁ : EuclideanSpace ℝ κ₁ → EuclideanSpace ℝ κ₂} {T₂ : EuclideanSpace ℝ κ₂ → EuclideanSpace ℝ κ₃}
    {y : EuclideanSpace ℝ κ₁} (h₁ : PbAt d₁ d₂ T₁ y) (h₂ : PbAt d₂ d₃ T₂ (T₁ y))
    (hT₁ : DifferentiableAt ℝ T₁ y) (hT₂ : DifferentiableAt ℝ T₂ (T₁ y)) :
    PbAt d₁ d₃ (T₂ ∘ T₁) y := by
  obtain ⟨h1h, h1J, h1o⟩ := h₁
  obtain ⟨h2h, h2J, h2o⟩ := h₂
  have hj : jacW (T₂ ∘ T₁) y = jacW T₂ (T₁ y) * jacW T₁ y := jacW_comp hT₂ hT₁
  have hv : (T₂ ∘ T₁) y = T₂ (T₁ y) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hj, hv, h1h, h2h, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  · rw [hj, hv]
    calc d₃.J (T₂ (T₁ y)) * (jacW T₂ (T₁ y) * jacW T₁ y)
        = (d₃.J (T₂ (T₁ y)) * jacW T₂ (T₁ y)) * jacW T₁ y := (Matrix.mul_assoc _ _ _).symm
      _ = (jacW T₂ (T₁ y) * d₂.J (T₁ y)) * jacW T₁ y := by rw [h2J]
      _ = jacW T₂ (T₁ y) * (d₂.J (T₁ y) * jacW T₁ y) := Matrix.mul_assoc _ _ _
      _ = jacW T₂ (T₁ y) * (jacW T₁ y * d₁.J y) := by rw [h1J]
      _ = jacW T₂ (T₁ y) * jacW T₁ y * d₁.J y := (Matrix.mul_assoc _ _ _).symm
  · rw [hj, hv, h1o, h2o, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

/-- The pullback relation at `y` depends only on the germ of the map at `y`. -/
theorem pbAt_congr {d : AKData κ₁} {d' : AKData κ₂} {G G' : EuclideanSpace ℝ κ₁ → EuclideanSpace ℝ κ₂}
    {y : EuclideanSpace ℝ κ₁} (h : PbAt d d' G y) (hG : G' =ᶠ[𝓝 y] G) : PbAt d d' G' y := by
  have hj : jacW G' y = jacW G y := jacW_congr hG
  have hv : G' y = G y := hG.eq_of_nhds
  obtain ⟨hh, hJ, ho⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [hj, hv]; exact hh
  · rw [hj, hv]; exact hJ
  · rw [hj, hv]; exact ho

/-- **Uniqueness of the pullback** by a map whose Jacobian matrix has a left inverse. -/
theorem pbAt_unique {d₁ d₂ : AKData κ₁} {d₃ : AKData κ₂} {G : EuclideanSpace ℝ κ₁ → EuclideanSpace ℝ κ₂}
    {y : EuclideanSpace ℝ κ₁} (h₁ : PbAt d₁ d₃ G y) (h₂ : PbAt d₂ d₃ G y) {B : Matrix κ₁ κ₂ ℝ}
    (hB : B * jacW G y = 1) : d₁.h y = d₂.h y ∧ d₁.J y = d₂.J y ∧ d₁.om y = d₂.om y := by
  obtain ⟨a1, b1, c1⟩ := h₁
  obtain ⟨a2, b2, c2⟩ := h₂
  refine ⟨a1.trans a2.symm, ?_, c1.trans c2.symm⟩
  have e : jacW G y * d₁.J y = jacW G y * d₂.J y := b1.symm.trans b2
  calc d₁.J y = B * jacW G y * d₁.J y := by rw [hB, Matrix.one_mul]
    _ = B * (jacW G y * d₁.J y) := Matrix.mul_assoc _ _ _
    _ = B * (jacW G y * d₂.J y) := by rw [e]
    _ = B * jacW G y * d₂.J y := (Matrix.mul_assoc _ _ _).symm
    _ = d₂.J y := by rw [hB, Matrix.one_mul]

theorem pbAt_of_eq {d₁ d₂ : AKData κ₁} {d₃ : AKData κ₂} {T : EuclideanSpace ℝ κ₁ → EuclideanSpace ℝ κ₂}
    {y : EuclideanSpace ℝ κ₁} (h : PbAt d₂ d₃ T y)
    (he : d₁.h y = d₂.h y ∧ d₁.J y = d₂.J y ∧ d₁.om y = d₂.om y) : PbAt d₁ d₃ T y := by
  obtain ⟨a, b, c⟩ := h
  obtain ⟨e1, e2, e3⟩ := he
  refine ⟨e1.trans a, ?_, e3.trans c⟩
  rw [e2]
  exact b

end Point

/-! ### Almost Kähler and Darboux data: congruence and locality -/

section Local

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Data equal to almost Kähler data on an open set are almost Kähler there. -/
theorem isAK_of_eqOn {d d' : AKData κ} {O : Set (EuclideanSpace ℝ κ)} (hd : IsAK d O)
    (he : ∀ y ∈ O, d'.h y = d.h y ∧ d'.J y = d.J y ∧ d'.om y = d.om y) : IsAK d' O :=
  { isOpen := hd.isOpen
    smooth_h := fun i j => (hd.smooth_h i j).congr fun y hy => congrFun (congrFun (he y hy).1 i) j
    smooth_J := fun i j => (hd.smooth_J i j).congr fun y hy => congrFun (congrFun (he y hy).2.1 i) j
    smooth_om := fun i j => (hd.smooth_om i j).congr fun y hy => congrFun (congrFun (he y hy).2.2 i) j
    h_symm := fun y hy => by rw [(he y hy).1]; exact hd.h_symm y hy
    h_pos := fun y hy => by rw [(he y hy).1]; exact hd.h_pos y hy
    J_sq := fun y hy => by rw [(he y hy).2.1]; exact hd.J_sq y hy
    h_J := fun y hy => by rw [(he y hy).1, (he y hy).2.1]; exact hd.h_J y hy
    om_eq := fun y hy => by rw [(he y hy).1, (he y hy).2.1, (he y hy).2.2]; exact hd.om_eq y hy
    closed := fun y hy i j k => by
      have hpd : ∀ a b c : κ, pd (fun y' => d'.om y' a b) y c = pd (fun y' => d.om y' a b) y c := by
        intro a b c
        have hev : (fun y' => d'.om y' a b) =ᶠ[𝓝 y] fun y' => d.om y' a b := by
          filter_upwards [hd.isOpen.mem_nhds hy] with y' hy'
          exact congrFun (congrFun (he y' hy').2.2 a) b
        unfold pd
        rw [hev.fderiv_eq (𝕜 := ℝ)]
      rw [hpd j k i, hpd k i j, hpd i j k]
      exact hd.closed y hy i j k }

end Local

variable {n : ℕ}

local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem isDarboux_of_eqOn {d d' : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O)
    (he : ∀ y ∈ O, d'.h y = d.h y ∧ d'.J y = d.J y ∧ d'.om y = d.om y) : IsDarboux d' O :=
  { isAK_of_eqOn hd.toIsAK he with om_can := fun y hy => (he y hy).2.2.trans (hd.om_can y hy) }

/-- **Being Darboux is local**: Darboux on a neighbourhood of every point of an open set `O` implies Darboux on
`O`. -/
theorem isDarboux_of_local {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hO : IsOpen O)
    (h : ∀ y ∈ O, ∃ U : Set 𝕎, IsOpen U ∧ y ∈ U ∧ IsDarboux d U) : IsDarboux d O :=
  { isOpen := hO
    smooth_h := fun i j => contDiffOn_of_locally_contDiffOn fun y hy => by
      obtain ⟨U, hU, hyU, hd⟩ := h y hy
      exact ⟨U, hU, hyU, (hd.smooth_h i j).mono inter_subset_right⟩
    smooth_J := fun i j => contDiffOn_of_locally_contDiffOn fun y hy => by
      obtain ⟨U, hU, hyU, hd⟩ := h y hy
      exact ⟨U, hU, hyU, (hd.smooth_J i j).mono inter_subset_right⟩
    smooth_om := fun i j => contDiffOn_of_locally_contDiffOn fun y hy => by
      obtain ⟨U, hU, hyU, hd⟩ := h y hy
      exact ⟨U, hU, hyU, (hd.smooth_om i j).mono inter_subset_right⟩
    h_symm := fun y hy => by
      obtain ⟨U, -, hyU, hd⟩ := h y hy
      exact hd.h_symm y hyU
    h_pos := fun y hy => by
      obtain ⟨U, -, hyU, hd⟩ := h y hy
      exact hd.h_pos y hyU
    J_sq := fun y hy => by
      obtain ⟨U, -, hyU, hd⟩ := h y hy
      exact hd.J_sq y hyU
    h_J := fun y hy => by
      obtain ⟨U, -, hyU, hd⟩ := h y hy
      exact hd.h_J y hyU
    om_eq := fun y hy => by
      obtain ⟨U, -, hyU, hd⟩ := h y hy
      exact hd.om_eq y hyU
    closed := fun y hy => by
      obtain ⟨U, -, hyU, hd⟩ := h y hy
      exact hd.closed y hyU
    om_can := fun y hy => by
      obtain ⟨U, -, hyU, hd⟩ := h y hy
      exact hd.om_can y hyU }

/-! ### Symplectic matrices are invertible -/

/-- `ω_can² = −1`. -/
theorem omegaCan_mul_self : omegaCan n * omegaCan n = -1 := by
  rw [omegaCan, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- If `Aᵀ ω A = ω_can` for a matrix `A : ι × (n ⊕ n)` and `#ι = 2n`, then `A` has a two-sided inverse
(`−ω_can Aᵀ ω`). -/
theorem inv_of_symp {ι : Type*} [Fintype ι] [DecidableEq ι] (hdim : Fintype.card ι = n + n)
    {A : Matrix ι (Fin n ⊕ Fin n) ℝ} {Ω : Matrix ι ι ℝ} (h : Aᵀ * Ω * A = omegaCan n) :
    ∃ B : Matrix (Fin n ⊕ Fin n) ι ℝ, B * A = 1 ∧ A * B = 1 := by
  have h1 : -(omegaCan n * Aᵀ * Ω) * A = 1 := by
    calc -(omegaCan n * Aᵀ * Ω) * A = -(omegaCan n * (Aᵀ * Ω * A)) := by
          simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = 1 := by rw [h, omegaCan_mul_self, neg_neg]
  have hc : Fintype.card (Fin n ⊕ Fin n) = Fintype.card ι := by
    first
      | rw [Fintype.card_sum, Fintype.card_fin, hdim]
      | simp [hdim]
  exact ⟨_, h1, (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc)).1 h1⟩

/-! ### Cotangent coordinates and the canonical form -/

theorem hasFDerivAt_fromW (w : 𝕎) : HasFDerivAt (fromW (n := n)) (fromWL' (n := n)) w := by
  have h : (fromW (n := n)) = ⇑(fromWL' (n := n)) := funext fun v => (fromWL'_apply v).symm
  rw [h]
  exact (fromWL' (n := n)).hasFDerivAt

theorem fromW_snd_fst (x y : 𝕎) : (fromW y).2 (fromW x).1 = ∑ a, y (Sum.inr a) * x (Sum.inl a) := by
  first
    | (simp [fromW, ContinuousLinearMap.sum_apply]; done)
    | (simp [fromW, ContinuousLinearMap.sum_apply, mul_comm]; done)
    | (simp only [fromW, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, PiLp.proj_apply,
        smul_eq_mul]; rfl)

/-- The canonical form of `𝔼 × 𝔼*` in the blueprint convention, `ω_can(a, b) = b₂ a₁ − a₂ b₁`, read through
`fromW`, is `omCanW` on `𝕎`. -/
theorem omCanW_fromW (u v : 𝕎) :
    (fromW v).2 (fromW u).1 - (fromW u).2 (fromW v).1 = omCanW u v := by
  rw [fromW_snd_fst, fromW_snd_fst, omCanW, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

section Forms

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The pullback at `q` sees the form only at `Φ q`. -/
theorem pullback2_congr_form {Ω Ω' : V → V [⋀^Fin 2]→L[ℝ] ℝ} {Φ : W → V} {q : W}
    (h : Ω (Φ q) = Ω' (Φ q)) : pullback2 Ω Φ q = pullback2 Ω' Φ q := by
  show (Ω (Φ q)).compContinuousLinearMap (fderiv ℝ Φ q) = (Ω' (Φ q)).compContinuousLinearMap (fderiv ℝ Φ q)
  rw [h]

end Forms

end CWFlow.AK

/-- info: 'CWFlow.AK.pbAt_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.pbAt_comp

/-- info: 'CWFlow.AK.isDarboux_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.isDarboux_of_local

/-- info: 'CWFlow.AK.inv_of_symp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.inv_of_symp
