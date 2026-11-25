import CWFlow.Hairclip.M1Regions
import CWFlow.Hairclip.M1FrameLaw
import CWFlow.Hairclip.BSMembers

/-!
# WP-11: the M1 hypotheses `TrappedL` from the bootstrap

`writeup/lean_plan/PLAN.md`, WP-11; `M1_REPORT_v2.md`, "Hypotheses that remain (M3 obligations)";
`lean_m1_review/REVIEW_M1.md` §5. Assembles (a)–(e):

* the frame path is the modulation path `P(τ) = (t, λ, ξ, α)(τ)` of `BSData` on `J = [τ₁, τ₁ + D_m)`; the frame law
  (`Step3.FrameLaw`, (P2′)) and member (F2) (`|a|, |b| ≤ 10⁻⁶`) give `ModLaw` (`modLaw_of_BS`), hence
  `lam_pos`, `scale`, `centre`, `axis`, `t₁_lt`, `Tf_le`, `frame_end` (`M1FrameLaw.lean`, (a), (e));
* `tip` from (GS-2) and the far point of member G (`M1Tip.lean`, (b));
* `far` from `FarCover` (`M1Regions.lean`, (c)); `energy` from `EnergyRegions` ((d)).

Result: `trappedL_of_BS : … → TrappedL Tmax T_f γ t₁ λ p (hairclipConsts C_ray K_far)` with `T_f = sup_J t`,
`λ = lamP`, `p = pP`, and `endgame_of_BS`, the endgame of M1 (`endgame_core_hairclip`) with the paper's numbers.

**Open hypotheses** (each a `Prop` argument; see `WP11_REPORT.md`): `M1Inputs` (frame law and `λ > 0` along the path
(P2′); (GS-2) on `J`; `FarCover`; `EnergyRegions`), BS on `J` (`Step3.Mem` at every `τ ∈ J`, WP-10/12), the path in
the flow's interval, `P2cEnd`, `t₁ > 0`, `λ₁ ≤ 6.75·10⁻⁵`.
-/

open Set Function Filter MeasureTheory
open scoped Topology Real ContDiff ENNReal NNReal

noncomputable section

namespace CWFlow.Hairclip.M1

open CWFlow.Curve CWFlow.Hairclip.Step3

/-- The endgame constants of the hair clip: `ā = 10⁻⁶` (member (F2)), `C_p = 10⁻⁶/(¼ − 10⁻⁶)`, `Θ = 6.782`,
`ℓ = 20.53`, `ρ_tip = 13.2`, `R = 130`, `C_far = 3 C_ray`, `K_far`. -/
def hairclipConsts (Cray Kfar : ℝ) : EndgameConstsL where
  abar := 1e-6
  Cp := 1e-6 / (1 / 4 - 1e-6)
  Θ := 6.782
  ℓ := 20.53
  ρtip := 13.2
  R := 130
  Cfar := 3 * Cray
  Kfar := Kfar

/-- The frame path of `BSData`: `t`, `λ`, `ξ` as functions of `τ`. -/
def tOf (B : BSData) (τ : ℝ) : ℝ := (B.P τ).t
/-- See `tOf`. -/
def xiOf (B : BSData) (τ : ℝ) : ℝ := (B.P τ).xi

/-- **(P2′) and (F2) give the modulation law** on `J`. -/
theorem modLaw_of_BS {B : BSData} {Dm : ℝ≥0∞} (hDm : 0 < Dm) (hpos : ∀ τ ∈ modDom B.τ₁ Dm, 0 < B.lam τ)
    (hFL : ∀ τ ∈ modDom B.τ₁ Dm, Step3.FrameLaw B τ) (hF2 : ∀ τ ∈ modDom B.τ₁ Dm, MemF2 B τ) :
    ModLaw B.τ₁ Dm (tOf B) B.lam (xiOf B) B.a B.b 1e-6 1e-6 where
  Dm_pos := hDm
  lam_pos := hpos
  t_deriv τ hτ := (hFL τ hτ).t_deriv.hasDerivWithinAt
  lam_deriv τ hτ := (hFL τ hτ).lam_deriv.hasDerivWithinAt
  xi_deriv τ hτ := (hFL τ hτ).xi_deriv.hasDerivWithinAt
  a_le τ hτ := (hF2 τ hτ).1
  b_le τ hτ := (hF2 τ hτ).2

/-- **The M1-side inputs on `J`** (open hypotheses, all [hand] in the texts):

* `lam_pos`, `frame`: the modulation path has `λ > 0` and solves the frame ODE (Proposition (P2′),
  `U1_regularity_v44.tex:123, 137–139`);
* `gs2`: the strict improvement (GS-2) of member GS, `sup|ku| ≤ 5.40·10⁻⁴`, `sup|u′| ≤ 0.0410` on `|x| ≤ 60`
  (`GS_lemma_v44.tex:81–85`; certified `5.3903·10⁻⁴`, `0.040936`, `fix15_review/c/GS_boot_v4c.json`), consequence of BS;
* `far`: (S4) + (S5) at every time, `FarCover` with `R = 130` (`author_items.tex:207–208`);
* `energy`: the region split of `∫ κ² ds` (`continuation_v44.tex:94–97`), `EnergyRegions`. -/
structure M1Inputs (S : Shrinker) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (Dm : ℝ≥0∞)
    (Etip Crest Cray Kfar L₁ : ℝ) : Prop where
  Dm_pos : 0 < Dm
  lam_pos : ∀ τ ∈ modDom B.τ₁ Dm, 0 < B.lam τ
  frame : ∀ τ ∈ modDom B.τ₁ Dm, Step3.FrameLaw B τ
  gs2 : ∀ τ ∈ modDom B.τ₁ Dm, GSWith S ((B.P τ).curve γ) θ₀ XS 5.40e-4 0.0410
  far : ∀ τ ∈ modDom B.τ₁ Dm, ∃ (h : ℝ → ℝ) (Y₀ Y₁ : ℝ),
    FarCover S ((B.P τ).curve γ) (fun θ => γ ((B.P τ).t, θ)) h Y₀ Y₁ 130 Cray Kfar
  energy : ∀ τ ∈ modDom B.τ₁ Dm, EnergyRegions (fun θ => γ ((B.P τ).t, θ)) (B.lam τ) Etip Crest Kfar L₁

/-- **WP-11: `TrappedL` from BS.** -/
theorem trappedL_of_BS {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {Dm Tmax : ℝ≥0∞} {Etip Crest Cray Kfar L₁ : ℝ} (hN : Hairclip.Num.TipS S) (hγ : MaxCDF Tmax γ)
    (hI : M1Inputs S γ θ₀ B Dm Etip Crest Cray Kfar L₁)
    (hBS : ∀ τ ∈ modDom B.τ₁ Dm, Mem S D γ θ₀ B K τ)
    (hin : ∀ τ ∈ modDom B.τ₁ Dm, ENNReal.ofReal (tOf B τ) < Tmax)
    (hP2c : P2cEnd B.τ₁ Dm (tOf B) Tmax) (ht1 : 0 < B.t1)
    (hE : 0 ≤ Etip) (hCr : 0 ≤ Crest) (hC : 0 ≤ Cray) (hK : 0 ≤ Kfar) :
    TrappedL Tmax (physEnd B.τ₁ Dm (tOf B)) γ B.t1 (lamP B.τ₁ Dm (tOf B) B.lam)
      (pP B.τ₁ Dm (tOf B) (xiOf B)) (hairclipConsts Cray Kfar) := by
  have hM := modLaw_of_BS hI.Dm_pos hI.lam_pos hI.frame fun τ hτ => (hBS τ hτ).2.1.2.1
  have ht1' : 0 < tOf B B.τ₁ := ht1
  have ha4 : 4 * (1e-6 : ℝ) < 1 := by norm_num
  have hFO := frameOut_of_modLaw hM ht1' ha4 (Cp := 1e-6 / (1 / 4 - 1e-6)) le_rfl
  have hTf := ModLaw.physEnd_le hin
  -- every frame time is `t(τ)`, `τ ∈ J`, and the slice there is a smooth closed curve
  have hslice : ∀ τ ∈ modDom B.τ₁ Dm, ContDiff ℝ ∞ (fun θ => γ (tOf B τ, θ)) ∧
      (∀ θ, deriv (fun θ' => γ (tOf B τ, θ')) θ ≠ 0) ∧ Periodic (fun θ => γ (tOf B τ, θ)) (2 * π) := by
    intro τ hτ
    have hm := hM.mem_frameDom ht1' hτ
    exact hγ.slice (ht1'.trans_le hm.1) (hm.2.trans_le hTf)
  have hlam1 : ∀ τ ∈ modDom B.τ₁ Dm, B.lam τ ≤ B.lam1 := fun τ hτ =>
    hM.lam_antitoneOn ha4 (self_mem_modDom hI.Dm_pos) hτ hτ.1
  exact {
    t₁_pos := ht1
    t₁_lt := hFO.t₁_lt
    Tf_le := hTf
    frame_end := frame_end_of_modLaw hM ht1' ha4 hP2c
    abar_nonneg := by norm_num [hairclipConsts]
    abar_lt := by norm_num [hairclipConsts]
    Θ_pos := by norm_num [hairclipConsts]
    ℓ_pos := by norm_num [hairclipConsts]
    axis := hFO.axis
    energy := fun δ hδ => ⟨Etip / δ + (Crest / δ + Kfar) ^ 2 * L₁, fun s hs hδs => by
      obtain ⟨τ, hτ, rfl⟩ := hM.exists_of_mem_frameDom hs
      rw [hM.lamP_t hτ] at hδs
      obtain ⟨h1, h2, h3⟩ := hslice τ hτ
      exact energy_of_regions h1 h2 h3 hδ hδs hE hCr hK (hI.energy τ hτ)⟩
    tip := fun s hs => by
      obtain ⟨τ, hτ, rfl⟩ := hM.exists_of_mem_frameDom hs
      rw [hM.lamP_t hτ, hM.pP_t hτ]
      obtain ⟨h1, h2, h3⟩ := hslice τ hτ
      have hl := hI.lam_pos τ hτ
      -- the far point from member G: `|Γ(ϑ(Y_max))| ≥ Y_max = 700 λ₁/λ ≥ 700`
      have hG := ((hBS τ hτ).1.2.gat).1
      have hl' : 0 < (B.P τ).lam := hl
      have hY : 700 ≤ 700 * B.lam1 / (B.P τ).lam := by
        rw [le_div_iff₀ hl']; have := hlam1 τ hτ; simp only [BSData.lam] at this; linarith
      obtain ⟨θs, hθs⟩ := exists_far_of_GRay hG (by unfold yG0; linarith)
      have hθs' : 34 ≤ ‖(γ (tOf B τ, θs) - (xiOf B τ : ℂ)) / (B.lam τ : ℂ)‖ :=
        le_trans (by linarith) hθs
      exact tip_phys (ξ := xiOf B τ) S hN h1 h2 h3 hl (hI.gs2 τ hτ) ⟨θs, hθs'⟩
    far := fun s hs θ hθ => by
      obtain ⟨τ, hτ, rfl⟩ := hM.exists_of_mem_frameDom hs
      rw [hM.lamP_t hτ] at hθ
      rw [hM.pP_t hτ] at hθ ⊢
      obtain ⟨h, Y₀, Y₁, hF⟩ := hI.far τ hτ
      exact far_phys (ξ := xiOf B τ) (hI.lam_pos τ hτ) hF le_rfl hC hK θ hθ
    lam_pos := hFO.lam_pos
    scale := hFO.scale
    centre := hFO.centre }

/-- **WP-11: the endgame of M1 from BS** (`endgame_core_hairclip` applied to `trappedL_of_BS`): `T_f = T_max = T < ∞`,
`T − t₁ ≤ 2.1·10⁻¹⁷`, `|κ| ≥ 0.33 (T − t)^{−1/4}` within `(13.2 + C_p) λ` of `p⋆`, and `∫ κ² ds ≥ 2.24/λ`.
Conditional on the open hypotheses listed in the module doc. -/
theorem endgame_of_BS {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {Dm Tmax : ℝ≥0∞} {Etip Crest Cray Kfar L₁ : ℝ} (hN : Hairclip.Num.TipS S) (hγ : MaxCDF Tmax γ)
    (hI : M1Inputs S γ θ₀ B Dm Etip Crest Cray Kfar L₁)
    (hBS : ∀ τ ∈ modDom B.τ₁ Dm, Mem S D γ θ₀ B K τ)
    (hin : ∀ τ ∈ modDom B.τ₁ Dm, ENNReal.ofReal (tOf B τ) < Tmax)
    (hP2c : P2cEnd B.τ₁ Dm (tOf B) Tmax) (ht1 : 0 < B.t1) (hl1 : B.lam1 ≤ 6.75e-5)
    (hE : 0 ≤ Etip) (hCr : 0 ≤ Crest) (hC : 0 ≤ Cray) (hK : 0 ≤ Kfar) :
    let lam := lamP B.τ₁ Dm (tOf B) B.lam
    let p := pP B.τ₁ Dm (tOf B) (xiOf B)
    let k := hairclipConsts Cray Kfar
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusionL Tmax (physEnd B.τ₁ Dm (tOf B)) γ B.t1 lam p k T pstar ∧
      T - B.t1 ≤ 2.1e-17 ∧
      (∀ t ∈ Ico B.t1 T, ∃ θ : ℝ, ‖γ (t, θ) - pstar‖ ≤ (13.2 + k.Cp) * lam t ∧
        0.33 * (T - t) ^ (-(1 / 4) : ℝ) ≤ |curv (fun θ' => γ (t, θ')) θ|) ∧
      ∀ t ∈ Ico B.t1 T, ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * Real.pi ∧
        (∀ θ ∈ Icc a b, ‖γ (t, θ) - pstar‖ ≤ (13.2 + k.Cp) * lam t) ∧
        2.24 / lam t ≤ ∫ θ in a..b, curv (fun θ' => γ (t, θ')) θ ^ 2 * ‖deriv (fun θ' => γ (t, θ')) θ‖ ∧
        2.24 / lam t ≤ bendingEnergy (fun θ => γ (t, θ)) := by
  intro lam p k
  have hT := trappedL_of_BS hN hγ hI hBS hin hP2c ht1 hE hCr hC hK
  have hM := modLaw_of_BS hI.Dm_pos hI.lam_pos hI.frame fun τ hτ => (hBS τ hτ).2.1.2.1
  have hlt : lam B.t1 ≤ 6.75e-5 := by
    show lamP B.τ₁ Dm (tOf B) B.lam (tOf B B.τ₁) ≤ 6.75e-5
    rw [hM.lamP_t (self_mem_modDom hI.Dm_pos)]; exact hl1
  exact endgame_core_hairclip hγ hT rfl rfl rfl le_rfl hlt

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.M1.trappedL_of_BS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trappedL_of_BS
/-- info: 'CWFlow.Hairclip.M1.endgame_of_BS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_of_BS

end CWFlow.Hairclip.M1
