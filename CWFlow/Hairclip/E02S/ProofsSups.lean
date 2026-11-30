import CWFlow.Hairclip.E02S.ProofsSpec
import CWFlow.Hairclip.EI.SupsDerived

/-!
# WP-20-S2: `E02_regSups_statement` (the verifier's `sset(K_r)` bound the true region sups), proved

`EI.rho_sob` (WP-21d: Toolkit `abs_le_right_K` for `w̃^{(j)}` on `[0, x_χ₁]`) with `K` = the region constant
(`NumEIW.KREG01 … KREG812`, `K12`; `K_ρ(16.25) = e^{φ(16.25)}` exact), and `w = w̃` on `[0, 16.25]`.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.EIS CWFlow.Hairclip.EI CWFlow.Hairclip.Toolkit

theorem regSups : E02_regSups_statement := by
  intro S D B w hσ hσ' hN hreg _
  -- the `ρ`-Sobolev bound at `x ≤ 16.25`, for `w^{(j)}`, `j ≤ 2`, with a constant `K`, in `sset` form
  have rs : ∀ j : Fin 3, ∀ {K x : ℝ}, 0 ≤ x → x ≤ 16.25 → 1 ≤ K * rho x →
      |iteratedDeriv (j : ℕ) w x| ≤ sset eiC K (normsOf S w) j := by
    intro j K x hx0 hx1 hK
    rw [w_eq_wt S hσ' hx1]
    have h := rho_sob S hN hreg hσ hσ' (j := (j : ℕ)) j.isLt ⟨hx0, by linarith [xChi1_ge S hσ']⟩ hK
    fin_cases j <;> simpa [sset, normsOf, shapeRhoSq, normRhoSq, wl2] using h
  have kr : ∀ (r : Fin 6), ∀ x ∈ Icc (regLo r) (regHi r), 1 ≤ Kreg eiC r * rho x := by
    intro r x hx
    fin_cases r <;> simp only [regLo, regHi, Kreg] at hx ⊢ <;> norm_num at hx ⊢
    · exact one_le_of_inv_le (rho_pos x) (hN.KREG01 x hx)
    · exact one_le_of_inv_le (rho_pos x) (hN.KREG12 x hx)
    · exact one_le_of_inv_le (rho_pos x) (hN.KREG24 x hx)
    · exact one_le_of_inv_le (rho_pos x) (hN.KREG48 x hx)
    · exact one_le_of_inv_le (rho_pos x) (hN.KREG812 x hx)
    · exact one_le_KR16_rho (by linarith [hx.1]) (by linarith [hx.2])
  refine ⟨fun r j x hx => ?_, fun x hx => ?_⟩
  · have hlo : 0 ≤ regLo r := by fin_cases r <;> norm_num [regLo]
    have hhi : regHi r ≤ 16.25 := by fin_cases r <;> norm_num [regHi]
    exact rs j (hlo.trans hx.1) (hx.2.trans hhi) (kr r x hx)
  · have h := rs 2 hx.1 (by linarith [hx.2]) (one_le_of_inv_le (rho_pos x) (hN.K12 x hx))
    exact h.trans (le_max_right _ _)

/-- info: 'CWFlow.Hairclip.E02S.regSups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regSups

end CWFlow.Hairclip.E02S
