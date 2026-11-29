import CWFlow.Hairclip.Cells.MarchStep
import CWFlow.Hairclip.Cells.Tail
import CWFlow.Hairclip.Cells.Transfer
import CWFlow.Hairclip.Cells.TableCheck

/-!
# WP-22: cells ⇒ B1 (proof of `cells_B1_statement`), for every table and for the two production tables

`Y = Λ − Z` (`reflected_Y`); induction over the step list: each step by `march_step` (with the step length cut at
`σ`), the junctions by `stepCheck_real`, the tail by `tail_lemma` (`tailCheck_real`); start from (H1) and
`startCheck_real`. Then `Λ ≤ Y + 2C′ ≤ L̄ + 2C′` and `|α| = g ≤ ᾱ`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Cells

theorem cells_B1 (T : Table) : cells_B1_statement T := by
  intro hT totS hC hJ τ₁ σ s Cp Sp tr h
  obtain ⟨hnn, hst, hmar, htl⟩ := tableCheck_parts T hT
  obtain ⟨hn, hLy, hal⟩ := startCheck_real T hst
  have htc0 : 0 ≤ 2 * Cp := by linarith [h.Cp_nonneg]
  have htc : 2 * Cp ≤ (T.twoC : ℝ) := h.Cp_le
  -- `Y = Λ − Z`
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ, G = fun u => totS |tr.al u| (tr.x u) + (T.F0 : ℝ) := ⟨_, rfl⟩
  have hGi : IntervalIntegrable G volume τ₁ σ := by rw [hGdef]; exact h.G_int.add intervalIntegrable_const
  have hE : ∀ t₀ t : ℝ, τ₁ ≤ t₀ → t₀ ≤ t → t ≤ σ →
      tr.Λ t - tr.Λ t₀ ≤ 2 * ∫ u in t₀..t, (G u - s + tr.φ u) := by
    intro t₀ t h0 h1 h2; rw [hGdef]; exact h.energy t₀ t h0 h1 h2
  obtain ⟨hYc, hYb, hYinc⟩ := reflected_Y tr.Λ G tr.φ s Cp Sp τ₁ σ h.le h.Sp_le h.φ_nonneg h.φ_int h.flux_win
    h.Λ_cont hGi hE
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ → ℝ, Y = fun τ => tr.Λ τ - reflZ tr.φ s τ₁ τ := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, g = fun τ => |tr.al τ| := ⟨_, rfl⟩
  have hYc' : ContinuousOn Y (Icc τ₁ σ) := by rw [hYdef]; exact hYc
  have hgc : ContinuousOn g (Icc τ₁ σ) := by rw [hgdef]; exact h.al_cont.abs
  have hpt : ∀ t ∈ Icc τ₁ σ, Y t ≤ tr.Λ t ∧ tr.Λ t ≤ Y t + 2 * Cp ∧ lyap (tr.x t) = tr.Λ t ∧
      (tr.x t).Nonneg ∧ 0 ≤ g t := by
    intro t ht
    rw [hYdef, hgdef]
    exact ⟨(hYb t ht).1, (hYb t ht).2, h.lyap_eq t ht, h.x_nonneg t ht, abs_nonneg _⟩
  have hGg : ∀ u, G u = totS (g u) (tr.x u) + (T.F0 : ℝ) := fun u => by rw [hGdef, hgdef]
  have hYinc' : ∀ t' t : ℝ, τ₁ ≤ t' → t' ≤ t → t ≤ σ →
      Y t - Y t' ≤ 2 * ∫ u in t'..t, (totS (g u) (tr.x u) + (T.F0 : ℝ)) := by
    intro t' t h0 h1 h2
    have := hYinc t' t h0 h1 h2
    simp only [hGg] at this
    rw [hYdef]; exact this
  have hGint : IntervalIntegrable (fun u => totS (g u) (tr.x u)) volume τ₁ σ := by
    rw [hgdef]; exact h.G_int
  have hαd : ∀ t ∈ Ico τ₁ σ, 0 < g t → ∃ d : ℝ, HasDerivWithinAt g d (Ici t) t ∧
      d ≤ -(T.ac.lamtAbs : ℝ) * g t + T.ac.beta (g t) (tr.Λ t) := by
    intro t ht hg
    rw [hgdef] at hg ⊢
    exact h.alpha_ode t ht (abs_pos.1 hg)
  -- restriction of everything to `[a, b] ⊆ [τ₁, σ]`
  have hsubI : ∀ a b, τ₁ ≤ a → b ≤ σ → Icc a b ⊆ Icc τ₁ σ := fun a b ha hb => Icc_subset_Icc ha hb
  -- the induction over the steps
  have key : ∀ (l : List Step) (t0 : ℝ), (∀ st ∈ l, st ∈ T.steps) → T.marchCheck l = true → τ₁ ≤ t0 →
      Y t0 ≤ ((T.nextLA l).1 : ℝ) → g t0 ≤ ((T.nextLA l).2 : ℝ) →
      ∀ τ ∈ Icc t0 σ, Y τ ≤ T.LbarL l t0 τ ∧ g τ ≤ T.abarL l t0 τ := by
    intro l
    induction l with
    | nil =>
      intro t0 _ _ ht0 hY0 hg0 τ hτ
      obtain ⟨hF0, -, hρ, hρU, hρl, hfl, hLF, hLFN, hloN, hC4, hκ, hast, hκN, -, haN, hαc⟩ :=
        tailCheck_real T hnn htl (2 * Cp) htc0 htc
      have hts : t0 ≤ σ := hτ.1.trans hτ.2
      have hsub := hsubI t0 σ ht0 le_rfl
      have hY0' : Y t0 ≤ (T.tail.N : ℝ) := by simpa [Table.nextLA] using hY0
      have hg0' : g t0 ≤ (T.tail.kappa : ℝ) * Real.sqrt T.tail.N :=
        (by simpa [Table.nextLA] using hg0 : g t0 ≤ (T.tail.aN : ℝ)).trans haN
      have := tail_lemma totS (T.F0 : ℝ) (2 * Cp) T.ac T.tail t0 σ tr.Λ Y g tr.x hnn hC.anchor hJ hts hF0 htc0
        hρ hρU hρl hfl hLF hLFN hloN hC4 hκ hast hκN hαc (h.Λ_cont.mono hsub) (hYc'.mono hsub) (hgc.mono hsub)
        (fun t ht => hpt t (hsub ht)) (ii_mono hGint ⟨ht0, hts⟩ ⟨ht0.trans hts, le_rfl⟩)
        (fun t' t h0 h1 h2 => hYinc' t' t (ht0.trans h0) h1 h2)
        (fun t ht hg => hαd t ⟨ht0.trans ht.1, ht.2⟩ hg) hY0' hg0' τ hτ
      exact this
    | cons st rest ih =>
      intro t0 hmem hm ht0 hY0 hg0 τ hτ
      simp only [Table.marchCheck, Bool.and_eq_true] at hm
      obtain ⟨hstep, hrest⟩ := hm
      obtain ⟨hD, hLr, hUrp, hC3, ha0, hfix, haup, hβ, hbb, hLn, han, hL0⟩ :=
        stepCheck_real T hn hnn st _ _ hstep (2 * Cp) htc0 htc
      have hY0' : Y t0 ≤ (st.L0 : ℝ) := by simpa [Table.nextLA] using hY0
      have hg0' : g t0 ≤ (st.a0 : ℝ) := by simpa [Table.nextLA] using hg0
      have hts : t0 ≤ σ := hτ.1.trans hτ.2
      -- the march step on `[t0, t0 + D′]`, `D′ = min D (σ − t0)`
      have hstepres : ∀ D' : ℝ, 0 < D' → D' ≤ st.D → t0 + D' ≤ σ → ∀ t ∈ Icc t0 (t0 + D'),
          Y t ≤ st.L0 * Real.exp (2 * st.rp * (t - t0)) ∧
            g t ≤ st.c + ((st.a0 : ℝ) - st.c) * Real.exp (-(T.ac.lamtAbs : ℝ) * (t - t0)) := by
        intro D' hD'0 hD'D hD'σ
        have hsub := hsubI t0 (t0 + D') ht0 hD'σ
        exact march_step totS (T.F0 : ℝ) (2 * Cp) T.ac st.cell t0 D' st.rp st.au st.bb st.c st.L0 st.a0 tr.Λ Y g
          tr.x hnn (hC.march st (hmem st List.mem_cons_self)) hD'0 htc0
          (fun t ht => hLr (t - t0) ⟨by linarith [ht.1], by linarith [ht.2]⟩) hUrp hC3 ha0 hfix haup hβ hbb
          (h.Λ_cont.mono hsub) (hYc'.mono hsub) (hgc.mono hsub) (fun t ht => hpt t (hsub ht))
          (ii_mono hGint ⟨ht0, hD'σ.trans' (by linarith)⟩ ⟨ht0.trans (by linarith), hD'σ⟩)
          (fun t' t h0 h1 h2 => hYinc' t' t (ht0.trans h0) h1 (h2.trans hD'σ))
          (fun t ht hg => hαd t ⟨ht0.trans ht.1, ht.2.trans_le hD'σ⟩ hg) hY0' hg0'
      by_cases hlt : τ < t0 + st.D
      · simp only [Table.LbarL, Table.abarL, if_pos hlt]
        rcases eq_or_lt_of_le hts with heq | hlt'
        · have hτ0 : τ = t0 := le_antisymm (hτ.2.trans heq.symm.le) hτ.1
          subst hτ0
          simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
          exact ⟨hY0', by linarith⟩
        · have hD'0 : 0 < min (st.D : ℝ) (σ - t0) := lt_min hD (by linarith)
          exact hstepres _ hD'0 (min_le_left _ _) (by linarith [min_le_right (st.D : ℝ) (σ - t0)]) τ
            ⟨hτ.1, by
              rcases le_total (st.D : ℝ) (σ - t0) with hh | hh
              · rw [min_eq_left hh]; linarith
              · rw [min_eq_right hh]; linarith [hτ.2]⟩
      · push Not at hlt
        simp only [Table.LbarL, Table.abarL, if_neg (not_lt.2 hlt)]
        have hDσ : t0 + st.D ≤ σ := hlt.trans hτ.2
        have hend := hstepres st.D hD le_rfl hDσ (t0 + st.D) ⟨by linarith, le_rfl⟩
        simp only [add_sub_cancel_left] at hend
        exact ih (t0 + st.D) (fun st' h' => hmem st' (List.mem_cons_of_mem _ h')) hrest (by linarith)
          (hend.1.trans hLn) (hend.2.trans han) τ ⟨hlt, hτ.2⟩
  intro τ hτ
  have hY1 : Y τ₁ ≤ ((T.nextLA T.steps).1 : ℝ) := by
    rw [hYdef]; simp only [reflZ_self, sub_zero]; exact h.init_L.trans hLy
  have hg1 : g τ₁ ≤ ((T.nextLA T.steps).2 : ℝ) := by
    rw [hgdef]; exact h.init_al.trans hal
  obtain ⟨hY, hg⟩ := key T.steps τ₁ (fun _ h => h) hmar le_rfl hY1 hg1 τ hτ
  refine ⟨?_, ?_⟩
  · rw [hgdef] at hg; exact hg
  · have := (hpt τ hτ).2.1
    have hL : Y τ ≤ T.Lbar τ₁ τ := hY
    linarith

/-- **Cells ⇒ B1 for the table `α₁ = 1.5·10⁻⁴`.** -/
theorem cells_B1_A15 : cells_B1_statement A15.table := cells_B1 _

/-- **Cells ⇒ B1 for the table `α₁ = 1.25·10⁻⁴`.** Spare table: the Lean hand-off (`HandOffWith`, `|α| ≤ 1.5·10⁻⁴`)
feeds only A15; using A125 needs a hand-off field `≤ 1.25·10⁻⁴` (review R_WP22 D-1, owed to WP-28). -/
theorem cells_B1_A125 : cells_B1_statement A125.table := cells_B1 _

/-- The production form with the (kernel-decided) table check discharged: only the certificates, joint scaling and
the trajectory hypotheses remain. -/
theorem B1_of_cells_A15 (totS : Rhs) (hC : CellsCert totS A15.table) (hJ : JointScaling totS)
    (τ₁ σ s Cp Sp : ℝ) (tr : Traj) (h : TrajHyp A15.table totS τ₁ σ s Cp Sp tr) :
    ∀ τ ∈ Icc τ₁ σ, |tr.al τ| ≤ A15.table.abar τ₁ τ ∧ tr.Λ τ ≤ A15.table.Lbar τ₁ τ + 2 * Cp :=
  cells_B1_A15 tableCheck_A15 totS hC hJ τ₁ σ s Cp Sp tr h

theorem B1_of_cells_A125 (totS : Rhs) (hC : CellsCert totS A125.table) (hJ : JointScaling totS)
    (τ₁ σ s Cp Sp : ℝ) (tr : Traj) (h : TrajHyp A125.table totS τ₁ σ s Cp Sp tr) :
    ∀ τ ∈ Icc τ₁ σ, |tr.al τ| ≤ A125.table.abar τ₁ τ ∧ tr.Λ τ ≤ A125.table.Lbar τ₁ τ + 2 * Cp :=
  cells_B1_A125 tableCheck_A125 totS hC hJ τ₁ σ s Cp Sp tr h

/-- info: 'CWFlow.Hairclip.Cells.cells_B1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms cells_B1

/-- info: 'CWFlow.Hairclip.Cells.B1_of_cells_A15' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms B1_of_cells_A15

/-- info: 'CWFlow.Hairclip.Cells.B1_of_cells_A125' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms B1_of_cells_A125

end CWFlow.Hairclip.Cells
