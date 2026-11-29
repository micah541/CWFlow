import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Data.EReal.Basic
import Mathlib.Order.CompleteLattice.Basic

/-!
# WP-19: the maximal solution of an autonomous ODE with a `C^∞` field on an open set

Generic ODE theory for (P2′)(b) (`v44/U1_regularity_v44.tex:146`, proof U1:156: "Picard–Lindelöf and the usual maximal
extension"). Solutions are on `[τ₁, T)`, one-sided (`HasDerivWithinAt … (Ici τ₁)`), with values in the open set `𝒪`.

* `ode_unique`: two solutions with the same initial value agree (local Lipschitz bound from `C¹`, Mathlib's
  `ODE_solution_unique_of_mem_Icc_right`, and a connectedness argument);
* `ode_local`: a solution exists on some `[τ₁, T)` (Mathlib's Picard–Lindelöf for `C¹` fields);
* `ode_maximal`: the maximal solution on `[τ₁, τ_m)`, `τ_m ∈ (τ₁, ∞]` in `EReal`, unique and maximal.

Records `writeup/lean_wp/WP19/`.
-/

open Set Filter Topology Metric
open scoped ContDiff NNReal

noncomputable section

namespace CWFlow.Hairclip.U1P

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : E → E} {𝒪 : Set E}

/-- `Q` solves `Q′ = v(Q)` on `[τ₁, T)` (one-sided at `τ₁`), with values in `𝒪`. -/
def SolOn (v : E → E) (𝒪 : Set E) (τ₁ T : ℝ) (Q : ℝ → E) : Prop :=
  ∀ τ ∈ Ico τ₁ T, Q τ ∈ 𝒪 ∧ HasDerivWithinAt Q (v (Q τ)) (Ici τ₁) τ

theorem SolOn.continuousOn {τ₁ T : ℝ} {Q : ℝ → E} (h : SolOn v 𝒪 τ₁ T Q) {a b : ℝ} (ha : τ₁ ≤ a) (hb : b < T) :
    ContinuousOn Q (Icc a b) := fun σ hσ =>
  ((h σ ⟨ha.trans hσ.1, lt_of_le_of_lt hσ.2 hb⟩).2.continuousWithinAt).mono
    fun x hx => (show τ₁ ≤ x from ha.trans hx.1)

theorem SolOn.mono {τ₁ T T' : ℝ} {Q : ℝ → E} (h : SolOn v 𝒪 τ₁ T Q) (hT : T' ≤ T) : SolOn v 𝒪 τ₁ T' Q :=
  fun τ hτ => h τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hT⟩

/-- **Uniqueness.** -/
theorem ode_unique (h𝒪 : IsOpen 𝒪) (hv : ContDiffOn ℝ ∞ v 𝒪) {τ₁ T : ℝ} {Q₁ Q₂ : ℝ → E}
    (h1 : SolOn v 𝒪 τ₁ T Q₁) (h2 : SolOn v 𝒪 τ₁ T Q₂) (h0 : Q₁ τ₁ = Q₂ τ₁) :
    ∀ τ ∈ Ico τ₁ T, Q₁ τ = Q₂ τ := by
  intro τ hτ
  set s : Set ℝ := {σ | Q₁ σ = Q₂ σ} with hs
  have hc1 := h1.continuousOn le_rfl hτ.2
  have hc2 := h2.continuousOn le_rfl hτ.2
  have hcl : IsClosed (s ∩ Icc τ₁ τ) := by
    have := (hc1.sub hc2).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : E)))
    convert this using 1
    ext σ; simp [hs, sub_eq_zero, and_comm]
  have hgt : ∀ x ∈ s ∩ Ico τ₁ τ, s ∈ 𝓝[>] x := by
    rintro x ⟨hxs, hx⟩
    have hxT : x ∈ Ico τ₁ T := ⟨hx.1, lt_trans hx.2 hτ.2⟩
    have hyO : Q₁ x ∈ 𝒪 := (h1 x hxT).1
    have hC1 : ContDiffAt ℝ 1 v (Q₁ x) :=
      (hv.contDiffAt (h𝒪.mem_nhds hyO)).of_le (by exact_mod_cast le_top)
    obtain ⟨K, t, ht, hL⟩ := hC1.exists_lipschitzOnWith
    have e1 : Q₁ ⁻¹' t ∈ 𝓝[Ici τ₁] x := (h1 x hxT).2.continuousWithinAt.preimage_mem_nhdsWithin ht
    have e2 : Q₂ ⁻¹' t ∈ 𝓝[Ici τ₁] x := by
      have hxs' : Q₂ x = Q₁ x := hxs.symm
      exact (h2 x hxT).2.continuousWithinAt.preimage_mem_nhdsWithin (hxs' ▸ ht)
    obtain ⟨ε₁, hε₁, hb1⟩ := Metric.mem_nhdsWithin_iff.1 e1
    obtain ⟨ε₂, hε₂, hb2⟩ := Metric.mem_nhdsWithin_iff.1 e2
    set η : ℝ := min (min ε₁ ε₂) (T - x) / 2 with hη
    have hη0 : 0 < η := by
      have : 0 < T - x := by linarith [hxT.2]
      positivity
    have hη1 : η < ε₁ := by
      have : min (min ε₁ ε₂) (T - x) ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hη2 : η < ε₂ := by
      have : min (min ε₁ ε₂) (T - x) ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hη3 : x + η < T := by
      have : min (min ε₁ ε₂) (T - x) ≤ T - x := min_le_right _ _
      linarith
    have hmem : ∀ σ ∈ Icc x (x + η), σ ∈ ball x ε₁ ∩ Ici τ₁ ∧ σ ∈ ball x ε₂ ∩ Ici τ₁ := by
      intro σ hσ
      have hd : dist σ x ≤ η := by rw [Real.dist_eq, abs_le]; constructor <;> linarith [hσ.1, hσ.2]
      exact ⟨⟨by rw [mem_ball]; linarith, hx.1.trans hσ.1⟩, ⟨by rw [mem_ball]; linarith, hx.1.trans hσ.1⟩⟩
    have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => v) (s := fun _ => t) (K := K)
      (fun _ _ => hL) (h1.continuousOn hx.1 hη3)
      (fun σ hσ => (h1 σ ⟨hx.1.trans hσ.1, lt_trans hσ.2 hη3⟩).2.mono fun z hz =>
        (show τ₁ ≤ z from (hx.1.trans hσ.1).trans hz))
      (fun σ hσ => hb1 (hmem σ (Ico_subset_Icc_self hσ)).1)
      (h2.continuousOn hx.1 hη3)
      (fun σ hσ => (h2 σ ⟨hx.1.trans hσ.1, lt_trans hσ.2 hη3⟩).2.mono fun z hz =>
        (show τ₁ ≤ z from (hx.1.trans hσ.1).trans hz))
      (fun σ hσ => hb2 (hmem σ (Ico_subset_Icc_self hσ)).2) hxs
    rw [mem_nhdsGT_iff_exists_Ioo_subset]
    exact ⟨x + η, by simp only [mem_Ioi]; linarith, fun σ hσ => heq (Ioo_subset_Icc_self hσ)⟩
  exact IsClosed.Icc_subset_of_forall_mem_nhdsWithin hcl h0 hgt ⟨hτ.1, le_rfl⟩

/-- **Local existence.** -/
theorem ode_local (h𝒪 : IsOpen 𝒪) (hv : ContDiffOn ℝ ∞ v 𝒪) (τ₁ : ℝ) {x₁ : E} (hx₁ : x₁ ∈ 𝒪) :
    ∃ T : ℝ, τ₁ < T ∧ ∃ Q : ℝ → E, Q τ₁ = x₁ ∧ SolOn v 𝒪 τ₁ T Q := by
  have hC1 : ContDiffAt ℝ 1 v x₁ := (hv.contDiffAt (h𝒪.mem_nhds hx₁)).of_le (by exact_mod_cast le_top)
  obtain ⟨α, hα0, ε, hε, hα⟩ := hC1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ τ₁
  have hαc : ContinuousAt α τ₁ := (hα τ₁ ⟨by linarith, by linarith⟩).continuousAt
  obtain ⟨δ, hδ, hαO⟩ := Metric.eventually_nhds_iff.1 (hαc.eventually (h𝒪.mem_nhds (hα0 ▸ hx₁)))
  refine ⟨τ₁ + min ε δ / 2, by have := lt_min hε hδ; linarith, α, hα0, fun τ hτ => ?_⟩
  have h1 : min ε δ ≤ ε := min_le_left _ _
  have h2 : min ε δ ≤ δ := min_le_right _ _
  have hm : 0 < min ε δ := lt_min hε hδ
  refine ⟨hαO (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2]), ?_⟩
  exact (hα τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).hasDerivWithinAt

/-- **The maximal solution.** -/
theorem ode_maximal (h𝒪 : IsOpen 𝒪) (hv : ContDiffOn ℝ ∞ v 𝒪) (τ₁ : ℝ) {x₁ : E} (hx₁ : x₁ ∈ 𝒪) :
    ∃ (τm : EReal) (P : ℝ → E), (τ₁ : EReal) < τm ∧ P τ₁ = x₁ ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm → P τ ∈ 𝒪 ∧ HasDerivWithinAt P (v (P τ)) (Ici τ₁) τ) ∧
      ∀ (T : ℝ) (Q : ℝ → E), τ₁ < T → Q τ₁ = x₁ → SolOn v 𝒪 τ₁ T Q →
        (T : EReal) ≤ τm ∧ ∀ τ ∈ Ico τ₁ T, Q τ = P τ := by
  classical
  set S : Set ℝ := {T | τ₁ < T ∧ ∃ Q : ℝ → E, Q τ₁ = x₁ ∧ SolOn v 𝒪 τ₁ T Q} with hS
  set τm : EReal := sSup ((fun T : ℝ => (T : EReal)) '' S) with hτm
  have hle : ∀ T ∈ S, (T : EReal) ≤ τm := fun T hT => le_sSup (mem_image_of_mem _ hT)
  obtain ⟨T₀, hT₀, Q₀, hQ₀, hsol₀⟩ := ode_local h𝒪 hv τ₁ hx₁
  have hT₀S : T₀ ∈ S := ⟨hT₀, Q₀, hQ₀, hsol₀⟩
  have hex : ∀ τ : ℝ, (τ : EReal) < τm → ∃ T ∈ S, τ < T := by
    intro τ hτ
    obtain ⟨b, ⟨T, hT, rfl⟩, hb⟩ := lt_sSup_iff.1 hτ
    exact ⟨T, hT, EReal.coe_lt_coe_iff.1 hb⟩
  choose! sol hsol using fun T (hT : T ∈ S) => hT.2
  have hcons : ∀ T ∈ S, ∀ T' ∈ S, ∀ τ ∈ Ico τ₁ (min T T'), sol T τ = sol T' τ := fun T hT T' hT' =>
    ode_unique h𝒪 hv ((hsol T hT).2.mono (min_le_left _ _)) ((hsol T' hT').2.mono (min_le_right _ _))
      ((hsol T hT).1.trans (hsol T' hT').1.symm)
  set P : ℝ → E := fun τ => if h : ∃ T ∈ S, τ < T then sol (Classical.choose h) τ else x₁ with hP
  have hPsol : ∀ T ∈ S, ∀ τ ∈ Ico τ₁ T, P τ = sol T τ := by
    intro T hT τ hτ
    have h : ∃ T ∈ S, τ < T := ⟨T, hT, hτ.2⟩
    simp only [hP, dif_pos h]
    obtain ⟨hcS, hcτ⟩ := Classical.choose_spec h
    exact hcons _ hcS T hT τ ⟨hτ.1, lt_min hcτ hτ.2⟩
  refine ⟨τm, P, lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hT₀) (hle T₀ hT₀S), ?_, ?_, ?_⟩
  · rw [hPsol T₀ hT₀S τ₁ ⟨le_rfl, hT₀⟩]; exact (hsol T₀ hT₀S).1
  · intro τ hτ1 hτm
    obtain ⟨T, hT, hτT⟩ := hex τ hτm
    have hτI : τ ∈ Ico τ₁ T := ⟨hτ1, hτT⟩
    obtain ⟨hO, hd⟩ := (hsol T hT).2 τ hτI
    have hev : P =ᶠ[𝓝[Ici τ₁] τ] sol T := by
      filter_upwards [inter_mem_nhdsWithin (Ici τ₁) (Iio_mem_nhds hτT)] with σ hσ
      exact hPsol T hT σ ⟨hσ.1, hσ.2⟩
    rw [hPsol T hT τ hτI]
    exact ⟨hO, hd.congr_of_eventuallyEq hev (hPsol T hT τ hτI)⟩
  · intro T Q hT hQ hsolQ
    have hTS : T ∈ S := ⟨hT, Q, hQ, hsolQ⟩
    refine ⟨hle T hTS, fun τ hτ => ?_⟩
    rw [hPsol T hTS τ hτ]
    exact ode_unique h𝒪 hv hsolQ (hsol T hTS).2 (hQ.trans (hsol T hTS).1.symm) τ hτ

end CWFlow.Hairclip.U1P
