import CWFlow.Hairclip.BootstrapStatement

/-!
# WP-10, proof: abstract closure of the step-3 bootstrap

Proof of `bootstrap_closure_statement` (`BootstrapStatement.lean`), following the proof of Proposition
`BS:prop:close` of `bootstrap_v44.tex:90–104`: `τ* = sup 𝒯`; Nonempty; Closed (GS and G first, then U-1, then the
scalar members by continuity, the late members, and B1(a,b) by first touch); Open (Step 1: GS and G, U-1, the
scalar members by continuity and the uniform gap, the late members; Step 2: B1(a,b) by first touch on the extended
interval). The argument is run on `[τ₁, b]` for each real `b < τ_mod`.
-/

namespace CWFlow.Hairclip

open Set Filter Topology

universe u

namespace BootstrapData

variable {ι : Type u} {D : BootstrapData ι}

theorem BS.mono {σ σ' : ℝ} (h : D.BS σ) (hσ : σ' ≤ σ) : D.BS σ' :=
  fun τ hτ => h τ ⟨hτ.1, hτ.2.trans hσ⟩

end BootstrapData

open BootstrapData

/-- The closure argument on `[τ₁, b]` for a real `b < τ_mod`. -/
theorem bootstrap_closure_upTo {ι : Type u} [Finite ι] (D : BootstrapData ι) (H : BootstrapHyp D)
    (b : ℝ) (hb1 : D.τ₁ ≤ b) (hb : (b : WithTop ℝ) < D.τmod) : D.BS b := by
  -- every `σ ≤ b` is below `τ_mod`
  have hlt : ∀ σ : ℝ, σ ≤ b → (σ : WithTop ℝ) < D.τmod :=
    fun σ hσ => lt_of_le_of_lt (WithTop.coe_le_coe.2 hσ) hb
  -- Nonempty
  have h0 : D.BS D.τ₁ := by
    have hO : ∀ τ ∈ Icc D.τ₁ D.τ₁, D.Others τ := by
      intro τ hτ
      obtain rfl : τ = D.τ₁ := le_antisymm hτ.2 hτ.1
      exact ⟨H.init_reg, H.init_gap, H.init_late⟩
    exact fun τ hτ => ⟨hO τ hτ, H.first_touch D.τ₁ H.start hO τ hτ⟩
  set S : Set ℝ := {s | s ∈ Icc D.τ₁ b ∧ D.BS s} with hS
  have hSne : S.Nonempty := ⟨D.τ₁, ⟨le_rfl, hb1⟩, h0⟩
  have hSbdd : BddAbove S := ⟨b, fun s hs => hs.1.2⟩
  set s := sSup S with hs
  have hs1 : D.τ₁ ≤ s := le_csSup hSbdd ⟨⟨le_rfl, hb1⟩, h0⟩
  have hsb : s ≤ b := csSup_le hSne fun x hx => hx.1.2
  -- the members hold on `[τ₁, s)`
  have hIco : ∀ τ ∈ Ico D.τ₁ s, D.Mem τ := by
    intro τ hτ
    obtain ⟨x, hx, hτx⟩ := exists_lt_of_lt_csSup hSne hτ.2
    exact hx.2 τ ⟨hτ.1, hτx.le⟩
  -- Closed: `BS(s)`
  have hBSs : D.BS s := by
    rcases eq_or_lt_of_le hs1 with heq | hgt
    · rw [← heq]; exact h0
    have hregs : D.Reg s := H.reg_closed s hgt (hlt s hsb) hIco
    have hreg : ∀ τ ∈ Icc D.τ₁ s, D.Reg τ := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.2 with h | h
      · rw [h]; exact hregs
      · exact (hIco τ ⟨hτ.1, h⟩).1.1
    have hgap : ∀ i, D.Q i s ≤ D.c i := by
      intro i
      have hc := H.cont s (hlt s hsb) hreg i
      have hcl : s ∈ closure (Ico D.τ₁ s) := by
        rw [closure_Ico hgt.ne]; exact ⟨hs1, le_rfl⟩
      exact ContinuousWithinAt.closure_le hcl
        ((hc s ⟨hs1, le_rfl⟩).mono Ico_subset_Icc_self) continuousWithinAt_const
        (fun y hy => (hIco y hy).1.2.1 i)
    have hlate : D.Late s := H.late_closed s hgt (hlt s hsb) hIco hreg
    have hO : ∀ τ ∈ Icc D.τ₁ s, D.Others τ := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.2 with h | h
      · rw [h]; exact ⟨hregs, hgap, hlate⟩
      · exact (hIco τ ⟨hτ.1, h⟩).1
    exact fun τ hτ => ⟨hO τ hτ, H.first_touch s (hlt s hsb) hO τ hτ⟩
  -- Open: `s = b`
  rcases eq_or_lt_of_le hsb with hsb' | hsb'
  · rw [← hsb']; exact hBSs
  exfalso
  -- Step 1: GS and G on `[s, s + δ₁]`
  obtain ⟨δ₁, hδ₁, hreg1⟩ := H.reg_open s (hlt s hsb) hBSs
  set ρ := min (s + δ₁) b with hρ
  have hsρ : s < ρ := lt_min (by linarith) hsb'
  have hρb : ρ ≤ b := min_le_right _ _
  have hregρ : ∀ τ ∈ Icc D.τ₁ ρ, D.Reg τ := by
    intro τ hτ
    rcases le_or_gt τ s with h | h
    · exact (hBSs τ ⟨hτ.1, h⟩).1.1
    · exact hreg1 τ ⟨h.le, hτ.2.trans (min_le_left _ _)⟩
  -- U-1 on `[τ₁, ρ]`; the scalar members by continuity and the uniform gap
  have hQev : ∀ᶠ τ in 𝓝[≥] s, ∀ i, D.Q i τ < D.c i := by
    rw [eventually_all]
    intro i
    have hc := H.cont ρ (hlt ρ hρb) hregρ i
    have hcw : ContinuousWithinAt (D.Q i) (Ici s) s := by
      refine (hc s ⟨hs1, hsρ.le⟩).mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (Icc_mem_nhdsGE hsρ) (Icc_subset_Icc_left hs1)
    have hval : D.Q i s < D.c i :=
      lt_of_le_of_lt (H.improve s (hlt s hsb) hBSs i s ⟨hs1, le_rfl⟩) (H.gap i)
    exact hcw.eventually_lt_const hval
  have hLev : ∀ᶠ τ in 𝓝[≥] s, D.Late τ := H.late_open s ρ hsρ (hlt ρ hρb) hBSs hregρ
  have hρev : ∀ᶠ τ in 𝓝[≥] s, τ ≤ ρ := mem_of_superset (Icc_mem_nhdsGE hsρ) fun x hx => hx.2
  obtain ⟨v, hsv, hv⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 ((hQev.and hLev).and hρev)
  have hvρ : v ≤ ρ := (hv ⟨hsv.le, le_rfl⟩).2
  have hvb : v ≤ b := hvρ.trans hρb
  have hO : ∀ τ ∈ Icc D.τ₁ v, D.Others τ := by
    intro τ hτ
    rcases le_or_gt τ s with h | h
    · exact (hBSs τ ⟨hτ.1, h⟩).1
    · have hτv := hv ⟨h.le, hτ.2⟩
      exact ⟨hregρ τ ⟨hτ.1, hτv.2⟩, fun i => (hτv.1.1 i).le, hτv.1.2⟩
  -- Step 2: B1(a,b) by first touch on `[τ₁, v]`
  have hBSv : D.BS v := fun τ hτ => ⟨hO τ hτ, H.first_touch v (hlt v hvb) hO τ hτ⟩
  have hvS : v ∈ S := ⟨⟨hs1.trans hsv.le, hvb⟩, hBSv⟩
  exact absurd (le_csSup hSbdd hvS) (not_le.2 hsv)

/-- **WP-10** (Proposition `BS:prop:close`, abstract form): the closure of the bootstrap. -/
theorem bootstrap_closure : bootstrap_closure_statement.{u} := by
  intro ι _ D H τ' h1 h2
  exact bootstrap_closure_upTo D H τ' h1 h2

/-- Non-vacuity check: the hypotheses are satisfiable (all members trivially true, `τ_mod = ⊤`). -/
example : BootstrapHyp (ι := Unit)
    ⟨0, ⊤, fun _ => True, fun _ _ => 0, fun _ => 1, fun _ => 0, fun _ => True, fun _ => True⟩ where
  start := WithTop.coe_lt_top 0
  gap _ := zero_lt_one
  init_reg := trivial
  init_gap _ := zero_le_one
  init_late := trivial
  improve _ _ _ _ _ _ := le_rfl
  reg_closed _ _ _ _ := trivial
  reg_open _ _ _ := ⟨1, one_pos, fun _ _ => trivial⟩
  cont _ _ _ _ := continuousOn_const
  late_closed _ _ _ _ _ := trivial
  late_open _ _ _ _ _ _ := Eventually.of_forall fun _ => trivial
  first_touch _ _ _ _ _ := trivial

/-- info: 'CWFlow.Hairclip.bootstrap_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bootstrap_closure

/-- info: 'CWFlow.Hairclip.bootstrap_closure_upTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bootstrap_closure_upTo

end CWFlow.Hairclip
