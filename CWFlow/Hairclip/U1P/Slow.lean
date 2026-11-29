import CWFlow.Hairclip.U1.Defs
import CWFlow.Hairclip.EI.SupsCalc
import CWFlow.Hairclip.K6.IBP
import CWFlow.Hairclip.Lift.PathSmooth

/-!
# WP-19: the slow-manifold functions of `SlowData5` off the breakpoints

`v44/U1_regularity_v44.tex:188` ("`ψ̂₃, ĥ₂ ∈ C⁴`, piecewise `C^∞` with bounded fifth derivative off `B₀`"); WP-19-S
`U1/Defs.lean` (`SlowData5`, `slowBreaksPos`, `slowPieces`, `BU1`). Records `writeup/lean_wp/WP19/`.

* `SlowData5.psi3_contDiffAt`, `h2_contDiffAt`: `ψ̂₃, ĥ₂` are `C^∞` at every `x ∉ BU1 S` (inside a piece, or its mirror
  image), and at every `|x| > 28` (the far-field extension).
* `SlowData5.psi3_jet_bound`, `h2_jet_bound`: every jet `ψ̂₃^{(k)}, ĥ₂^{(k)}` is bounded on `[−60, 60]` off `BU1 S`.
* `lipschitzOnWith_of_deriv_bdd_off`: a continuous function whose derivative exists and is bounded off a finite set
  is Lipschitz (FTC with a finite exceptional set).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Hairclip Step3 U1

/-! ### Finding the piece of a point -/

theorem exists_pair_of_between : ∀ (l : List ℝ) (a x : ℝ), a < x → (∃ y ∈ l, x < y) → x ∉ l →
    ∃ p ∈ (a :: l).zip l, p.1 < x ∧ x < p.2
  | [], _, _, _, ⟨_, hy, _⟩, _ => absurd hy (List.not_mem_nil)
  | b :: l, a, x, hax, ⟨y, hy, hxy⟩, hx => by
    rcases lt_or_ge x b with hxb | hbx
    · exact ⟨(a, b), by simp, hax, hxb⟩
    · have hbx' : b < x := lt_of_le_of_ne hbx fun h => hx (h ▸ List.mem_cons_self)
      have hy' : y ∈ l := by
        rcases List.mem_cons.1 hy with h | h
        · exact absurd (h ▸ hxy) (not_lt.2 hbx)
        · exact h
      obtain ⟨p, hp, h1, h2⟩ := exists_pair_of_between l b x hbx' ⟨y, hy', hxy⟩
        fun h => hx (List.mem_cons_of_mem _ h)
      exact ⟨p, by simp only [List.zip_cons_cons, List.mem_cons]; exact Or.inr hp, h1, h2⟩

/-- Every `x > 0` outside `slowBreaksPos` lies in an open interval contained in a piece. -/
theorem exists_piece_of_pos {x : ℝ} (hx0 : 0 < x) (hx : x ∉ slowBreaksPos) :
    ∃ J ∈ slowPieces, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ U ⊆ J := by
  rcases lt_or_ge x 28 with h28 | h28
  · have hl : slowBreaksPos = 0 :: slowBreaksPos.tail := rfl
    have hx' : x ∉ slowBreaksPos.tail := fun h => hx (by rw [hl]; exact List.mem_cons_of_mem _ h)
    obtain ⟨p, hp, h1, h2⟩ := exists_pair_of_between slowBreaksPos.tail 0 x hx0
      ⟨28, by simp [slowBreaksPos], h28⟩ hx'
    refine ⟨Icc p.1 p.2, ?_, Ioo p.1 p.2, isOpen_Ioo, ⟨h1, h2⟩, Ioo_subset_Icc_self⟩
    unfold slowPieces
    rw [← hl] at hp
    exact List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  · have h28' : 28 < x := lt_of_le_of_ne h28 fun h => hx (h ▸ by simp [slowBreaksPos])
    exact ⟨Ici 28, by simp [slowPieces], Ioi 28, isOpen_Ioi, h28', Ioi_subset_Ici_self⟩

/-! ### Local smoothness -/

/-- A function that agrees with a `C^∞` function on a piece is `C^∞` at every point of an open subset of the piece. -/
theorem contDiffAt_of_piece {f : ℝ → ℝ} {J : Set ℝ}
    (hJ : ∃ (O : Set ℝ) (g : ℝ → ℝ), IsOpen O ∧ J ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧ EqOn f g J)
    {U : Set ℝ} (hU : IsOpen U) (hUJ : U ⊆ J) {x : ℝ} (hx : x ∈ U) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨O, g, hO, hJO, hg, hfg⟩ := hJ
  have hev : g =ᶠ[𝓝 x] f := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => (hfg (hUJ hy)).symm
  exact (hg.contDiffAt (hO.mem_nhds (hJO (hUJ hx)))).congr_of_eventuallyEq hev.symm

/-- Mirror: an even function `C^∞` at `−x` is `C^∞` at `x`. -/
theorem contDiffAt_of_even {f : ℝ → ℝ} (he : ∀ y, f (-y) = f y) {x : ℝ} (h : ContDiffAt ℝ ∞ f (-x)) :
    ContDiffAt ℝ ∞ f x := by
  have h1 : ContDiffAt ℝ ∞ (fun y => f (-y)) x := h.comp x contDiffAt_id.neg
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (he y).symm)

theorem not_mem_slowBreaks_of_not_mem_BU1 {S : Shrinker} {x : ℝ} (hx : x ∉ BU1 S) :
    x ∉ slowBreaksPos ∧ -x ∉ slowBreaksPos := by
  classical
  have hmem : ∀ y, y ∈ BU1 S ↔ y ∈ BU1pos S ∨ y ∈ (BU1pos S).map Neg.neg := by
    intro y; unfold BU1; simp [List.mem_toFinset]
  refine ⟨fun h => hx ((hmem x).2 (Or.inl (List.mem_append_left _ h))), fun h => hx ((hmem x).2 (Or.inr ?_))⟩
  exact List.mem_map.2 ⟨-x, List.mem_append_left _ h, neg_neg x⟩

theorem zero_mem_BU1 (S : Shrinker) : (0 : ℝ) ∈ BU1 S := by
  classical
  unfold BU1; simp [List.mem_toFinset, BU1pos, slowBreaksPos]

/-- A piecewise-`C^∞` even function is `C^∞` at every `x ∉ BU1 S`. -/
theorem contDiffAt_of_pieces {S : Shrinker} {f : ℝ → ℝ} (he : ∀ y, f (-y) = f y)
    (hp : ∀ J ∈ slowPieces, ∃ (O : Set ℝ) (g : ℝ → ℝ), IsOpen O ∧ J ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧ EqOn f g J)
    {x : ℝ} (hx : x ∉ BU1 S) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨hx1, hx2⟩ := not_mem_slowBreaks_of_not_mem_BU1 hx
  rcases lt_trichotomy x 0 with hneg | h0 | hpos
  · apply contDiffAt_of_even he
    obtain ⟨J, hJ, U, hU, hxU, hUJ⟩ := exists_piece_of_pos (neg_pos.2 hneg) hx2
    exact contDiffAt_of_piece (hp J hJ) hU hUJ hxU
  · exact absurd (h0 ▸ zero_mem_BU1 S) hx
  · obtain ⟨J, hJ, U, hU, hxU, hUJ⟩ := exists_piece_of_pos hpos hx1
    exact contDiffAt_of_piece (hp J hJ) hU hUJ hxU

/-- A piecewise-`C^∞` even function is `C^∞` at every `|x| > 28`. -/
theorem contDiffAt_of_pieces_far {f : ℝ → ℝ} (he : ∀ y, f (-y) = f y)
    (hp : ∀ J ∈ slowPieces, ∃ (O : Set ℝ) (g : ℝ → ℝ), IsOpen O ∧ J ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧ EqOn f g J)
    {x : ℝ} (hx : 28 < |x|) : ContDiffAt ℝ ∞ f x := by
  have hfar : ∀ y : ℝ, 28 < y → ContDiffAt ℝ ∞ f y := fun y hy =>
    contDiffAt_of_piece (hp (Ici 28) (by simp [slowPieces])) isOpen_Ioi Ioi_subset_Ici_self hy
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at hx; exact hfar x hx
  · rw [abs_of_neg h] at hx; exact contDiffAt_of_even he (hfar (-x) hx)

theorem _root_.CWFlow.Hairclip.U1.SlowData5.psi3_contDiffAt (D : SlowData5) {S : Shrinker} {x : ℝ} (hx : x ∉ BU1 S) : ContDiffAt ℝ ∞ D.psi3 x :=
  contDiffAt_of_pieces D.psi3_even D.psi3_piece hx

theorem _root_.CWFlow.Hairclip.U1.SlowData5.h2_contDiffAt (D : SlowData5) {S : Shrinker} {x : ℝ} (hx : x ∉ BU1 S) : ContDiffAt ℝ ∞ D.h2 x :=
  contDiffAt_of_pieces D.h2_even D.h2_piece hx

theorem _root_.CWFlow.Hairclip.U1.SlowData5.psi3_contDiffAt_far (D : SlowData5) {x : ℝ} (hx : 28 < |x|) : ContDiffAt ℝ ∞ D.psi3 x :=
  contDiffAt_of_pieces_far D.psi3_even D.psi3_piece hx

theorem _root_.CWFlow.Hairclip.U1.SlowData5.h2_contDiffAt_far (D : SlowData5) {x : ℝ} (hx : 28 < |x|) : ContDiffAt ℝ ∞ D.h2 x :=
  contDiffAt_of_pieces_far D.h2_even D.h2_piece hx

/-! ### Bounds of the jets off the breakpoints -/

/-- On one piece: the `k`-th derivative is bounded on `[0, 60]` at the points of open subsets of the piece. -/
theorem piece_jet_bound {f : ℝ → ℝ} {J : Set ℝ} (hJc : J = Ici 28 ∨ ∃ a b, J = Icc a b)
    (hJ : ∃ (O : Set ℝ) (g : ℝ → ℝ), IsOpen O ∧ J ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧ EqOn f g J) (k : ℕ) :
    ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 60, (∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ U ⊆ J) → |iteratedDeriv k f x| ≤ M := by
  obtain ⟨O, g, hO, hJO, hg, hfg⟩ := hJ
  set K : Set ℝ := J ∩ Icc 0 60 with hK
  have hJcl : IsClosed J := by
    rcases hJc with h | ⟨a, b, h⟩
    · rw [h]; exact isClosed_Ici
    · rw [h]; exact isClosed_Icc
  have hKc : IsCompact K := isCompact_Icc.inter_left hJcl
  have hgc : ContinuousOn (iteratedDeriv k g) O := by
    have h1 := hg.continuousOn_iteratedDerivWithin (m := k) (Lift.natCast_le_infty k) hO.uniqueDiffOn
    exact h1.congr fun y hy => (iteratedDerivWithin_of_isOpen hO hy).symm
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hgc.mono fun y hy => hJO hy.1)
  refine ⟨M, fun x hx ⟨U, hU, hxU, hUJ⟩ => ?_⟩
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hxU) fun y hy => hfg (hUJ hy)
  rw [hev.iteratedDeriv_eq k]
  simpa [Real.norm_eq_abs] using hM x ⟨hUJ hxU, hx⟩

/-- A finite list of bounded properties has a common bound. -/
theorem exists_common_bound {α : Type*} (L : List α) (P : α → ℝ → Prop)
    (hmono : ∀ a M M', M ≤ M' → P a M → P a M') (h : ∀ a ∈ L, ∃ M, P a M) : ∃ M, ∀ a ∈ L, P a M := by
  induction L with
  | nil => exact ⟨0, fun a ha => absurd ha List.not_mem_nil⟩
  | cons b L ih =>
    obtain ⟨M₁, h₁⟩ := h b List.mem_cons_self
    obtain ⟨M₂, h₂⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    refine ⟨max M₁ M₂, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact hmono _ _ _ (le_max_left _ _) h₁
    · exact hmono _ _ _ (le_max_right _ _) (h₂ a ha')

theorem slowPieces_shape : ∀ J ∈ slowPieces, J = Ici 28 ∨ ∃ a b, J = Icc a b := by
  intro J hJ
  unfold slowPieces at hJ
  rcases List.mem_append.1 hJ with h | h
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
    exact Or.inr ⟨p.1, p.2, rfl⟩
  · exact Or.inl (List.mem_singleton.1 h)

/-- **Jets of a piecewise-`C^∞` even function are bounded on `[−60, 60]` off `BU1 S`.** -/
theorem jet_bound_of_pieces {S : Shrinker} {f : ℝ → ℝ} (he : ∀ y, f (-y) = f y)
    (hp : ∀ J ∈ slowPieces, ∃ (O : Set ℝ) (g : ℝ → ℝ), IsOpen O ∧ J ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧ EqOn f g J)
    (k : ℕ) : ∃ M : ℝ, ∀ x ∈ Icc (-60 : ℝ) 60, x ∉ BU1 S → |iteratedDeriv k f x| ≤ M := by
  obtain ⟨M, hM⟩ := exists_common_bound slowPieces
    (fun J M => ∀ x ∈ Icc (0 : ℝ) 60, (∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ U ⊆ J) → |iteratedDeriv k f x| ≤ M)
    (fun J M M' hMM' h x hx hU => (h x hx hU).trans hMM')
    (fun J hJ => piece_jet_bound (slowPieces_shape J hJ) (hp J hJ) k)
  refine ⟨M, fun x hx hB => ?_⟩
  obtain ⟨hx1, hx2⟩ := not_mem_slowBreaks_of_not_mem_BU1 hB
  have hpos : ∀ y : ℝ, 0 < y → y ≤ 60 → y ∉ slowBreaksPos → |iteratedDeriv k f y| ≤ M := by
    intro y hy0 hy60 hy
    obtain ⟨J, hJ, U, hU, hyU, hUJ⟩ := exists_piece_of_pos hy0 hy
    exact hM J hJ y ⟨hy0.le, hy60⟩ ⟨U, hU, hyU, hUJ⟩
  rcases lt_trichotomy x 0 with hneg | h0 | hxp
  · have hcomp : iteratedDeriv k f x = (-1) ^ k * iteratedDeriv k f (-x) := by
      have h1 : iteratedDeriv k (fun y => f (-y)) x = (-1 : ℝ) ^ k • iteratedDeriv k f (-x) :=
        iteratedDeriv_comp_neg k f x
      have h2 : (fun y => f (-y)) = f := funext he
      rw [h2] at h1; simpa using h1
    rw [hcomp, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hpos (-x) (neg_pos.2 hneg) (by linarith [hx.1]) hx2
  · exact absurd (h0 ▸ zero_mem_BU1 S) hB
  · exact hpos x hxp hx.2 hx1

theorem _root_.CWFlow.Hairclip.U1.SlowData5.psi3_jet_bound (D : SlowData5) (S : Shrinker) (k : ℕ) :
    ∃ M : ℝ, ∀ x ∈ Icc (-60 : ℝ) 60, x ∉ BU1 S → |iteratedDeriv k D.psi3 x| ≤ M :=
  jet_bound_of_pieces D.psi3_even D.psi3_piece k

theorem _root_.CWFlow.Hairclip.U1.SlowData5.h2_jet_bound (D : SlowData5) (S : Shrinker) (k : ℕ) :
    ∃ M : ℝ, ∀ x ∈ Icc (-60 : ℝ) 60, x ∉ BU1 S → |iteratedDeriv k D.h2 x| ≤ M :=
  jet_bound_of_pieces D.h2_even D.h2_piece k

/-! ### Lipschitz from a derivative bounded off a finite set -/

/-- **Lipschitz from a bounded derivative off a finite set.** -/
theorem lipschitzOnWith_of_deriv_bdd_off {f f' : ℝ → ℝ} {a b M : ℝ} (B : Finset ℝ) (hM : 0 ≤ M)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, x ∉ B → HasDerivAt f (f' x) x)
    (hm : Measurable f') (hb : ∀ x ∈ Icc a b, x ∉ B → |f' x| ≤ M) :
    LipschitzOnWith (Real.toNNReal M) f (Icc a b) := by
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |f y - f x| ≤ M * (y - x) := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hi : IntervalIntegrable f' volume x y :=
      EI.intervalIntegrable_of_bdd_off hxy hm B fun z hz hzB => hb z (hsub hz) hzB
    have hftc := K6.integral_eq_sub_off_finite (f' := f') B hxy (hc.mono hsub) (fun z hz hzB => hd z ⟨lt_of_le_of_lt hx.1 hz.1,
      lt_of_lt_of_le hz.2 hy.2⟩ hzB) hi
    rw [← hftc]
    calc |∫ z in x..y, f' z| ≤ ∫ z in x..y, |f' z| := intervalIntegral.abs_integral_le_integral_abs hxy
      _ ≤ ∫ z in x..y, M := by
          refine intervalIntegral.integral_mono_ae_restrict hxy hi.abs intervalIntegrable_const ?_
          have hB : ∀ᵐ z ∂(volume.restrict (Icc x y)), z ∉ (B : Set ℝ) :=
            ae_restrict_of_ae (B.finite_toSet.countable.ae_notMem volume)
          filter_upwards [hB, ae_restrict_mem measurableSet_Icc] with z hzB hz
          exact hb z (hsub hz) (by simpa using hzB)
      _ = M * (y - x) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hM]
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h)]
    exact key x hx y hy h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact key y hy x hx h

end CWFlow.Hairclip.U1P
