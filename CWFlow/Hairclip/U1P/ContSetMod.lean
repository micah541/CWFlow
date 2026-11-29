import CWFlow.Hairclip.U1P.BmodC
import CWFlow.Hairclip.U1P.Glue

/-!
# WP-19d: the `ContSet` constructor for `𝔅_mod` (review R_WP19b G-1, G-2, D-2)

Records `writeup/lean_wp/WP19d/`.

* G-1. `𝔅_mod` is not inside `{t ∈ I, λ > 0}`, so (P2′)(c) is used with `BmodI = 𝔅_mod ∩ {t ∈ I, λ > 0}` (and with
  `BmodIZ = BmodI ∩ {c_j = 0}`). On every slab of `ContSet.closed` (`t₀ < s₀ ≤ t ≤ s < T_end`, `λ ≥ ℓ₀ > 0`) the extra
  condition is automatic (`BmodI_slab`, `BmodIZ_slab`), so `closed` follows from `Bmod_closed_holds`
  (`Bmod_closed_zero`). `alphaBound` (`α_max = 5·10⁻⁴`) is the validity box. `sub` (Neumann bound on the whole set,
  not only on `OMod`: intersecting with the open `OMod` would break `closed`) and `modBound` are WP-20 hypotheses.
* G-2. `modulation_bc`: (P2′)(b) and (c) for the maximal solution: if it stays in a `ContSet` and `τ_mod < ∞`, then
  `T_end < ∞` and `t(τ) → T_end`.
* D-2. Axiom guard for `U1_along_modulation`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1

/-- The time set `I = (t₀, T_end)` of (P2′)(c). -/
def Iend (t₀ : ℝ) (Tend : EReal) : Set ℝ := {t : ℝ | t₀ < t ∧ (t : EReal) < Tend}

/-- `𝔅_mod ∩ {t ∈ I, λ > 0}`. -/
def BmodI (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip Λbar : ℝ) : Set P4 :=
  BmodSet S D γ θtip Λbar ∩ {P : P4 | P.1 ∈ I ∧ 0 < P.2.1}

/-- `𝔅_mod ∩ {t ∈ I, λ > 0} ∩ {c_j = 0}`. -/
def BmodIZ (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip Λbar : ℝ) : Set P4 :=
  BmodI S D I γ θtip Λbar ∩ {P : P4 | ∀ j : Fin 3, cMod S D γ θtip j P = 0}

/-- The slab of `ContSet.closed`. -/
def slab (s₀ s ℓ₀ : ℝ) : Set P4 := {P : P4 | s₀ ≤ P.1 ∧ P.1 ≤ s ∧ ℓ₀ ≤ P.2.1}

theorem slab_sub {t₀ : ℝ} {Tend : EReal} {s₀ s ℓ₀ : ℝ} (hs₀ : t₀ < s₀) (hs : (s : EReal) < Tend) (hℓ₀ : 0 < ℓ₀) :
    slab s₀ s ℓ₀ ⊆ {P : P4 | P.1 ∈ Iend t₀ Tend ∧ 0 < P.2.1} := fun P hP =>
  ⟨⟨hs₀.trans_le hP.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hP.2.1) hs⟩, hℓ₀.trans_le hP.2.2⟩

/-- **The slab identity** (R_WP19 §5): `BmodI` and `𝔅_mod` have the same slabs. -/
theorem BmodI_slab (S : Shrinker) (D : Step3.SlowData) {t₀ : ℝ} {Tend : EReal} (γ : ℝ × ℝ → ℂ) (θtip Λbar : ℝ)
    {s₀ s ℓ₀ : ℝ} (hs₀ : t₀ < s₀) (hs : (s : EReal) < Tend) (hℓ₀ : 0 < ℓ₀) :
    BmodI S D (Iend t₀ Tend) γ θtip Λbar ∩ slab s₀ s ℓ₀ = BmodSet S D γ θtip Λbar ∩ slab s₀ s ℓ₀ := by
  ext P
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, slab_sub hs₀ hs hℓ₀ h.2⟩, h.2⟩⟩

/-- The slab identity for the `{c_j = 0}` variant. -/
theorem BmodIZ_slab (S : Shrinker) (D : Step3.SlowData) {t₀ : ℝ} {Tend : EReal} (γ : ℝ × ℝ → ℂ) (θtip Λbar : ℝ)
    {s₀ s ℓ₀ : ℝ} (hs₀ : t₀ < s₀) (hs : (s : EReal) < Tend) (hℓ₀ : 0 < ℓ₀) :
    BmodIZ S D (Iend t₀ Tend) γ θtip Λbar ∩ slab s₀ s ℓ₀ =
      BmodSet S D γ θtip Λbar ∩ {P : P4 | ∀ j : Fin 3, cMod S D γ θtip j P = 0} ∩ slab s₀ s ℓ₀ := by
  ext P
  exact ⟨fun h => ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, fun h => ⟨⟨⟨h.1.1, slab_sub hs₀ hs hℓ₀ h.2⟩, h.1.2⟩, h.2⟩⟩

/-- **G-1: `BmodI` is a `ContSet`**, given the two WP-20 inputs (Neumann bound `sub` on the whole set, modulation
bound `modBound`). -/
theorem contSet_BmodI (S : Shrinker) (D : Step3.SlowData) (t₀ : ℝ) (Tend : EReal) (γ : ℝ × ℝ → ℂ)
    (θtip Λbar cbar : ℝ) (hγ : IsCDF (Iend t₀ Tend) γ) (hsym : SymAbout (Iend t₀ Tend) γ θtip)
    (htip : SigmaTipBox S)
    (hsub : BmodI S D (Iend t₀ Tend) γ θtip Λbar ⊆ OMod S D (Iend t₀ Tend) γ θtip)
    (hmod : ∀ P ∈ BmodI S D (Iend t₀ Tend) γ θtip Λbar, ∀ i : Fin 3, |AMod S D γ θtip P i| ≤ cbar) :
    ContSet S D (Iend t₀ Tend) γ θtip t₀ Tend (BmodI S D (Iend t₀ Tend) γ θtip Λbar) cbar 5e-4 where
  sub := hsub
  modBound := hmod
  alphaBound := fun _ hP => BmodSet_alpha hP.1
  closed := fun s₀ s ℓ₀ hs₀ hs hℓ₀ => by
    have h := Bmod_closed_holds S D t₀ Tend γ θtip Λbar hγ hsym htip s₀ s ℓ₀ hs₀ hs hℓ₀
    have e := BmodI_slab S D γ θtip Λbar hs₀ hs hℓ₀
    unfold slab at e
    rw [e]; exact h

/-- **G-1, `{c_j = 0}` variant** (R_WP19 N-2: for a modulation bound that uses the orthogonality). -/
theorem contSet_BmodIZ (S : Shrinker) (D : Step3.SlowData) (t₀ : ℝ) (Tend : EReal) (γ : ℝ × ℝ → ℂ)
    (θtip Λbar cbar : ℝ) (hγ : IsCDF (Iend t₀ Tend) γ) (hsym : SymAbout (Iend t₀ Tend) γ θtip)
    (htip : SigmaTipBox S) (hf3 : Continuous D.f3)
    (hsub : BmodIZ S D (Iend t₀ Tend) γ θtip Λbar ⊆ OMod S D (Iend t₀ Tend) γ θtip)
    (hmod : ∀ P ∈ BmodIZ S D (Iend t₀ Tend) γ θtip Λbar, ∀ i : Fin 3, |AMod S D γ θtip P i| ≤ cbar) :
    ContSet S D (Iend t₀ Tend) γ θtip t₀ Tend (BmodIZ S D (Iend t₀ Tend) γ θtip Λbar) cbar 5e-4 where
  sub := hsub
  modBound := hmod
  alphaBound := fun _ hP => BmodSet_alpha hP.1.1
  closed := fun s₀ s ℓ₀ hs₀ hs hℓ₀ => by
    have h := Bmod_closed_zero S D t₀ Tend γ θtip Λbar hγ hsym htip hf3 s₀ s ℓ₀ hs₀ hs hℓ₀
    have e := BmodIZ_slab S D γ θtip Λbar hs₀ hs hℓ₀
    unfold slab at e
    rw [e]; exact h

/-- **G-2: (P2′)(b) + (c) for the maximal solution.** From `P₁ ∈ 𝒪` with `c_j(P₁) = 0`: the maximal solution of
(P2′)(b) exists, and if it stays in a `ContSet` `𝔅` and `τ_mod < ∞`, then `T_end < ∞` and `t(τ) → T_end`. -/
theorem modulation_bc (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tend : EReal) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF (Iend t₀ Tend) γ) (hsym : SymAbout (Iend t₀ Tend) γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (P₁ : P4) (hP₁ : P₁ ∈ OMod S D.toSlowData (Iend t₀ Tend) γ θtip)
    (hc : ∀ j : Fin 3, cMod S D.toSlowData γ θtip j P₁ = 0) :
    ∃ (τm : EReal) (P : ℝ → P4), (τ₁ : EReal) < τm ∧ P τ₁ = P₁ ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
        P τ ∈ OMod S D.toSlowData (Iend t₀ Tend) γ θtip ∧
          HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ ∧
          ∀ j : Fin 3, cMod S D.toSlowData γ θtip j (P τ) = 0) ∧
      ∀ (𝔅 : Set P4) (cbar αmax : ℝ),
        ContSet S D.toSlowData (Iend t₀ Tend) γ θtip t₀ Tend 𝔅 cbar αmax →
        ∀ τr : ℝ, τm = (τr : EReal) → (∀ τ ∈ Ico τ₁ τr, P τ ∈ 𝔅) →
          Tend ≠ ⊤ ∧ Tendsto (fun τ => ((P τ).1 : EReal)) (𝓝[<] τr) (𝓝 Tend) := by
  obtain ⟨τm, P, hlt, hP1, hsol, hmax⟩ := modulation_b_of6 S D _ γ θtip hγ hsym htip τ₁ P₁ hP₁ hc
  refine ⟨τm, P, hlt, hP1, hsol, fun 𝔅 cbar αmax hC τr hr hB => ?_⟩
  have hlt' : τ₁ < τr := by rw [hr] at hlt; exact EReal.coe_lt_coe_iff.1 hlt
  have hS : SolvesOn S D.toSlowData (Iend t₀ Tend) γ θtip P τ₁ τr := fun τ hτ => by
    have h := hsol τ hτ.1 (by rw [hr]; exact EReal.coe_lt_coe_iff.2 hτ.2)
    exact ⟨h.1, h.2.1⟩
  exact modulation_c_of6 S D t₀ Tend γ θtip hγ hsym htip 𝔅 cbar αmax hC τ₁ τr P hlt' hS hB
    (maximal_noExt (fun T Q hT hQ hQs => hmax T Q hT hQ hQs) hr hlt' hP1)

/-- info: 'CWFlow.Hairclip.U1P.contSet_BmodI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contSet_BmodI

/-- info: 'CWFlow.Hairclip.U1P.contSet_BmodIZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contSet_BmodIZ

/-- info: 'CWFlow.Hairclip.U1P.modulation_bc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modulation_bc

/-- info: 'CWFlow.Hairclip.U1P.U1_along_modulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms U1_along_modulation

end CWFlow.Hairclip.U1P
