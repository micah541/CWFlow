import CWFlow.Hairclip.Prelude

/-!
# WP-15b: the frame path is `C^∞` and extends past its ends (H1′, H4 of K5)

`writeup/lean_wp/K5_VERDICT/K5_VERDICT.md`, note B and condition C1 (c), (d); records `writeup/lean_wp/WP15b/`.
Sources (`v44/` = `writeup/lemmaU/bulk/fix27_texts_v44/`):

* `v44/U1_regularity_v44.tex:136–140`: the frame and modulation equations `t′ = λ⁴`, `λ′ = −(¼ − a)λ`, `ξ′ = −λb`,
  `α′ = λ̃α + β` along a `C¹` path `P(τ)`;
* Proposition (P2′) of `U1_regularity_v44.tex` (a): the modulation functions `𝒜 = (a, b, β)(P)` are `C^∞` on the open
  set `𝒪` where (GS°) and the relaxed box hold; (b): the modulation ODE has a `C¹` solution from `τ₁`
  (`GS_lemma_v44.tex:43`, review C-5: "the modulation functions … are to be defined on the open set …").

K5_VERDICT note B: "the modulation ODE has a `C^∞` right side and its `C¹` solution is `C^∞` (bootstrap
`P ∈ C^k ⇒ 𝒜 ∘ P ∈ C^k ⇒ P ∈ C^{k+1}`)"; H4: the path given on `[τ₁, τ′]` (one-sided at `τ₁`) is extended a little
past both ends by the local existence theorem for the same ODE (Mathlib, Picard–Lindelöf for a `C¹` field). Nothing
about the flow is used here.

* `contDiffOn_of_ode`: a solution of `P′ = v(P)` with `v` `C^∞` on an open set is `C^∞`;
* `ode_extend`: a solution on `[a, b]` (one-sided derivatives at the ends) extends to a solution on `(a − ε, b + ε)`;
* `frame_path_extend` (**headline**): the frame path `(t, λ, ξ, α)` with `C^∞` modulation functions extends to a `C^∞`
  solution of the frame ODE on an open interval around `[a, b]`.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Lift

theorem natCast_le_infty (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by
  first
  | exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
  | exact WithTop.coe_le_coe.2 le_top
  | simp

/-- **ODE bootstrap.** If `P′ = v(P)` on an open set `O` and `v` is `C^∞` on an open set containing `P(O)`, then `P` is
`C^∞` on `O`. -/
theorem contDiffOn_of_ode {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : F → F} {𝒪 : Set F} (hv : ContDiffOn ℝ ∞ v 𝒪) {P : ℝ → F} {O : Set ℝ}
    (hO : IsOpen O) (hP : ∀ τ ∈ O, HasDerivAt P (v (P τ)) τ) (hPO : ∀ τ ∈ O, P τ ∈ 𝒪) :
    ContDiffOn ℝ ∞ P O := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.2 fun τ hτ => (hP τ hτ).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hO]
    refine ⟨fun τ hτ => (hP τ hτ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hvP : ContDiffOn ℝ n (fun τ => v (P τ)) O := (hv.of_le (natCast_le_infty n)).comp ih hPO
    exact hvP.congr fun τ hτ => (hP τ hτ).deriv

/-- **Extension of an ODE solution past the ends of a compact interval.** -/
theorem ode_extend {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {v : F → F} {𝒪 : Set F} (h𝒪 : IsOpen 𝒪) (hv : ContDiffOn ℝ ∞ v 𝒪) {P : ℝ → F} {a b : ℝ} (hab : a < b)
    (hP : ∀ τ ∈ Icc a b, HasDerivWithinAt P (v (P τ)) (Icc a b) τ) (hPO : ∀ τ ∈ Icc a b, P τ ∈ 𝒪) :
    ∃ (Q : ℝ → F) (ε : ℝ), 0 < ε ∧ (∀ τ ∈ Icc a b, Q τ = P τ) ∧
      ∀ τ ∈ Ioo (a - ε) (b + ε), Q τ ∈ 𝒪 ∧ HasDerivAt Q (v (Q τ)) τ := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hC1 : ∀ x ∈ 𝒪, ContDiffAt ℝ 1 v x := fun x hx =>
    (hv.contDiffAt (h𝒪.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  -- local solutions through `P a` and `P b`
  obtain ⟨α, hα0, ε₁, hε₁, hα⟩ :=
    (hC1 _ (hPO a ha)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ a
  obtain ⟨β, hβ0, ε₂, hε₂, hβ⟩ :=
    (hC1 _ (hPO b hb)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ b
  -- they stay in `𝒪` near `a`, `b`
  have hαc : ContinuousAt α a := (hα a ⟨by linarith, by linarith⟩).continuousAt
  have hβc : ContinuousAt β b := (hβ b ⟨by linarith, by linarith⟩).continuousAt
  obtain ⟨δ₁, hδ₁, hαO⟩ := Metric.eventually_nhds_iff.1 (hαc.eventually (h𝒪.mem_nhds (hα0 ▸ hPO a ha)))
  obtain ⟨δ₂, hδ₂, hβO⟩ := Metric.eventually_nhds_iff.1 (hβc.eventually (h𝒪.mem_nhds (hβ0 ▸ hPO b hb)))
  set ε : ℝ := min (min ε₁ δ₁) (min ε₂ δ₂) with hε
  have hε0 : 0 < ε := lt_min (lt_min hε₁ hδ₁) (lt_min hε₂ hδ₂)
  have hε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  classical
  set Q : ℝ → F := fun τ => if τ < a then α τ else if τ ≤ b then P τ else β τ with hQ
  have hQP : ∀ τ ∈ Icc a b, Q τ = P τ := fun τ hτ => by
    simp only [hQ, if_neg (not_lt.2 hτ.1), if_pos hτ.2]
  have hQα : ∀ τ ∈ Iic a, Q τ = α τ := by
    intro τ hτ
    rcases lt_or_eq_of_le (show τ ≤ a from hτ) with h | h
    · simp only [hQ, if_pos h]
    · rw [h, hQP a ha, hα0]
  have hQβ : ∀ τ ∈ Ici b, Q τ = β τ := by
    intro τ hτ
    rcases lt_or_eq_of_le (show b ≤ τ from hτ) with h | h
    · simp only [hQ, if_neg (show ¬ τ < a by intro h'; linarith), if_neg (not_le.2 h)]
    · rw [← h, hQP b hb, hβ0]
  refine ⟨Q, ε, hε0, hQP, fun τ hτ => ?_⟩
  obtain ⟨hτ1, hτ2⟩ := hτ
  rcases lt_trichotomy τ a with h | h | h
  · -- left piece
    have hτα : τ ∈ Ioo (a - ε₁) (a + ε₁) := ⟨by linarith, by linarith⟩
    have hev : Q =ᶠ[𝓝 τ] α := by
      filter_upwards [Iio_mem_nhds h] with s hs
      exact hQα s (mem_Iic.2 (le_of_lt hs))
    have hO : α τ ∈ 𝒪 := hαO (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [hQα τ (mem_Iic.2 (le_of_lt h))]
    exact ⟨hO, (hα τ hτα).congr_of_eventuallyEq hev⟩
  · -- the left end `a`
    subst h
    have hvα : v (α τ) = v (P τ) := by rw [hα0]
    have hL : HasDerivWithinAt Q (v (P τ)) (Iic τ) τ := by
      have := (hα τ ⟨by linarith, by linarith⟩).hasDerivWithinAt (s := Iic τ)
      rw [hvα] at this
      exact this.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hQα) (hQα τ (mem_Iic.2 le_rfl))
    have hR : HasDerivWithinAt Q (v (P τ)) (Ici τ) τ :=
      ((hP τ ha).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hQP) (hQP τ ha)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE hab)
    have h := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
    rw [hQP τ ha]
    exact ⟨hPO τ ha, h⟩
  · rcases lt_trichotomy τ b with h' | h' | h'
    · -- interior
      have hτI : τ ∈ Icc a b := ⟨h.le, h'.le⟩
      have hd : HasDerivAt P (v (P τ)) τ := (hP τ hτI).hasDerivAt (Icc_mem_nhds h h')
      have hev : Q =ᶠ[𝓝 τ] P := by
        filter_upwards [Ioo_mem_nhds h h'] with s hs
        exact hQP s ⟨hs.1.le, hs.2.le⟩
      rw [hQP τ hτI]
      exact ⟨hPO τ hτI, hd.congr_of_eventuallyEq hev⟩
    · -- the right end `b`
      subst h'
      have hvβ : v (β τ) = v (P τ) := by rw [hβ0]
      have hR : HasDerivWithinAt Q (v (P τ)) (Ici τ) τ := by
        have := (hβ τ ⟨by linarith, by linarith⟩).hasDerivWithinAt (s := Ici τ)
        rw [hvβ] at this
        exact this.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hQβ) (hQβ τ (mem_Ici.2 le_rfl))
      have hL : HasDerivWithinAt Q (v (P τ)) (Iic τ) τ :=
        ((hP τ hb).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hQP) (hQP τ hb)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE hab)
      have h2 := hL.union hR
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at h2
      rw [hQP τ hb]
      exact ⟨hPO τ hb, h2⟩
    · -- right piece
      have hτβ : τ ∈ Ioo (b - ε₂) (b + ε₂) := ⟨by linarith, by linarith⟩
      have hev : Q =ᶠ[𝓝 τ] β := by
        filter_upwards [Ioi_mem_nhds h'] with s hs
        exact hQβ s (mem_Ici.2 (le_of_lt hs))
      have hO : β τ ∈ 𝒪 := hβO (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [hQβ τ (mem_Ici.2 (le_of_lt h'))]
      exact ⟨hO, (hβ τ hτβ).congr_of_eventuallyEq hev⟩

/-! ### The frame ODE -/

/-- The frame and amplitude vector field `P = (t, λ, ξ, α) ↦ (λ⁴, −(¼ − a(P))λ, −λ b(P), λ̃α + β(P))`
(`U1_regularity_v44.tex:136–140`), with the modulation functions `a = Aa`, `b = Ab`, `β = Aβ` of `P`. -/
def frameField (lamt : ℝ) (Aa Ab Aβ : ℝ × ℝ × ℝ × ℝ → ℝ) (P : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (P.2.1 ^ 4, -(1 / 4 - Aa P) * P.2.1, -(P.2.1 * Ab P), lamt * P.2.2.2 + Aβ P)

theorem contDiffOn_frameField {lamt : ℝ} {Aa Ab Aβ : ℝ × ℝ × ℝ × ℝ → ℝ} {𝒪 : Set (ℝ × ℝ × ℝ × ℝ)}
    (ha : ContDiffOn ℝ ∞ Aa 𝒪) (hb : ContDiffOn ℝ ∞ Ab 𝒪) (hβ : ContDiffOn ℝ ∞ Aβ 𝒪) :
    ContDiffOn ℝ ∞ (frameField lamt Aa Ab Aβ) 𝒪 := by
  have hl : ContDiff ℝ ∞ (fun P : ℝ × ℝ × ℝ × ℝ => P.2.1) := contDiff_fst.comp contDiff_snd
  have hα : ContDiff ℝ ∞ (fun P : ℝ × ℝ × ℝ × ℝ => P.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  refine (hl.pow 4).contDiffOn.prodMk (((contDiffOn_const.sub ha).neg.mul hl.contDiffOn).prodMk
    ((hl.contDiffOn.mul hb).neg.prodMk ((contDiffOn_const.mul hα.contDiffOn).add hβ)))

/-- **The frame path extends to a `C^∞` solution** (H1′ and H4 of K5). Let `Aa, Ab, Aβ` be `C^∞` on an open
`𝒪 ⊆ ℝ⁴` (Proposition (P2′)(a)), and let `(t, λ, ξ, α)` solve the frame ODE with `a = Aa(P)`, `b = Ab(P)`,
`β = Aβ(P)` on `[a₀, b₀]` (one-sided derivatives at the ends; (P2′)(b)), with `P(τ) ∈ 𝒪`. Then there are `ε > 0` and
`(t̃, λ̃, ξ̃, α̃)` equal to `(t, λ, ξ, α)` on `[a₀, b₀]`, `C^∞` on `(a₀ − ε, b₀ + ε)`, with values in `𝒪` and solving the
frame ODE there (two-sided). -/
theorem frame_path_extend {lamt : ℝ} {Aa Ab Aβ : ℝ × ℝ × ℝ × ℝ → ℝ} {𝒪 : Set (ℝ × ℝ × ℝ × ℝ)}
    (h𝒪 : IsOpen 𝒪) (ha : ContDiffOn ℝ ∞ Aa 𝒪) (hb : ContDiffOn ℝ ∞ Ab 𝒪) (hβ : ContDiffOn ℝ ∞ Aβ 𝒪)
    {t lam xi α : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (hpath : ∀ τ ∈ Icc a₀ b₀, (t τ, lam τ, xi τ, α τ) ∈ 𝒪 ∧
      HasDerivWithinAt t (lam τ ^ 4) (Icc a₀ b₀) τ ∧
      HasDerivWithinAt lam (-(1 / 4 - Aa (t τ, lam τ, xi τ, α τ)) * lam τ) (Icc a₀ b₀) τ ∧
      HasDerivWithinAt xi (-(lam τ * Ab (t τ, lam τ, xi τ, α τ))) (Icc a₀ b₀) τ ∧
      HasDerivWithinAt α (lamt * α τ + Aβ (t τ, lam τ, xi τ, α τ)) (Icc a₀ b₀) τ) :
    ∃ (t' lam' xi' α' : ℝ → ℝ) (ε : ℝ), 0 < ε ∧
      (∀ τ ∈ Icc a₀ b₀, t' τ = t τ ∧ lam' τ = lam τ ∧ xi' τ = xi τ ∧ α' τ = α τ) ∧
      ContDiffOn ℝ ∞ t' (Ioo (a₀ - ε) (b₀ + ε)) ∧ ContDiffOn ℝ ∞ lam' (Ioo (a₀ - ε) (b₀ + ε)) ∧
      ContDiffOn ℝ ∞ xi' (Ioo (a₀ - ε) (b₀ + ε)) ∧ ContDiffOn ℝ ∞ α' (Ioo (a₀ - ε) (b₀ + ε)) ∧
      ∀ τ ∈ Ioo (a₀ - ε) (b₀ + ε), (t' τ, lam' τ, xi' τ, α' τ) ∈ 𝒪 ∧
        HasDerivAt t' (lam' τ ^ 4) τ ∧
        HasDerivAt lam' (-(1 / 4 - Aa (t' τ, lam' τ, xi' τ, α' τ)) * lam' τ) τ ∧
        HasDerivAt xi' (-(lam' τ * Ab (t' τ, lam' τ, xi' τ, α' τ))) τ ∧
        HasDerivAt α' (lamt * α' τ + Aβ (t' τ, lam' τ, xi' τ, α' τ)) τ := by
  set v := frameField lamt Aa Ab Aβ with hvdef
  set P : ℝ → ℝ × ℝ × ℝ × ℝ := fun τ => (t τ, lam τ, xi τ, α τ) with hPdef
  have hPd : ∀ τ ∈ Icc a₀ b₀, HasDerivWithinAt P (v (P τ)) (Icc a₀ b₀) τ := by
    intro τ hτ
    obtain ⟨-, h1, h2, h3, h4⟩ := hpath τ hτ
    exact h1.prodMk (h2.prodMk (h3.prodMk h4))
  obtain ⟨Q, ε, hε, hQP, hQ⟩ :=
    ode_extend h𝒪 (contDiffOn_frameField ha hb hβ) hab hPd fun τ hτ => (hpath τ hτ).1
  have hQs : ContDiffOn ℝ ∞ Q (Ioo (a₀ - ε) (b₀ + ε)) :=
    contDiffOn_of_ode (contDiffOn_frameField ha hb hβ) isOpen_Ioo (fun τ hτ => (hQ τ hτ).2)
      fun τ hτ => (hQ τ hτ).1
  have h1 : ContDiff ℝ ∞ (fun P : ℝ × ℝ × ℝ × ℝ => P.1) := contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun P : ℝ × ℝ × ℝ × ℝ => P.2.1) := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ (fun P : ℝ × ℝ × ℝ × ℝ => P.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h4 : ContDiff ℝ ∞ (fun P : ℝ × ℝ × ℝ × ℝ => P.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  refine ⟨fun τ => (Q τ).1, fun τ => (Q τ).2.1, fun τ => (Q τ).2.2.1, fun τ => (Q τ).2.2.2, ε, hε,
    fun τ hτ => by simp [hQP τ hτ, hPdef], h1.comp_contDiffOn hQs, h2.comp_contDiffOn hQs,
    h3.comp_contDiffOn hQs, h4.comp_contDiffOn hQs, fun τ hτ => ?_⟩
  obtain ⟨hO, hd⟩ := hQ τ hτ
  have e1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt τ hd
  have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt τ hd
  have e2 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt τ hd2
  have hd3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt τ hd2
  have e3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hd3
  have e4 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hd3
  refine ⟨hO, ?_, ?_, ?_, ?_⟩
  · exact e1
  · exact e2
  · exact e3
  · exact e4

/-- info: 'CWFlow.Hairclip.Lift.frame_path_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_path_extend

end CWFlow.Hairclip.Lift
