import CWFlow.Hairclip.U1P.RayBase
import CWFlow.Hairclip.U1P.Chart
import CWFlow.Hairclip.HandOff

/-!
# WP-19d: Theorem U-1 (d), regularity part: the ray graph of the tip arc is jointly `C^∞` along the path

Records `writeup/lean_wp/WP19d/`. Text: `v44/U1_regularity_v44.tex:131` (`U:lem:graph`: "the same holds for the
ray-graph height `h = 𝓗(t, λ, ξ; y)` and its slope `f = ∂_y𝓗` under (G)"), `:173` (U-1 (d): `z^A_k` continuous in
`(τ, s)` and `C^∞` in `s` on `[ln 14, ln 700]`), `:194` (proof of (d): "`f(τ, y) = ∂_y𝓗(P(τ); y)` is `C^∞` in `y`
with `∂_τ∂_y^k f` continuous"). Consumer: `SAD1/HypT.lean`, field `SAHypT.smooth`.

Hypotheses: those of `U1_statement` that the path needs (flow, `𝒪`, `𝒜`, path ODE on `[τ₁, τ′]`), the two `S₁`
facts `k(0) ≥ 3/2`, `‖S₁(0)‖ ≤ 3` (certified `k(0) = 1.5398…`, `D = 2.5009…`, `Numerics.Tip`), and the ray part of
(G) at every `P(τ)` in the witness form `GRayAt` (WP-9 `IsCharts` with the (GS°) bounds `|ku| < 1`, `|u′| < 2`), on
`y ∈ [14, Y₁]`, `Y₁ > 184` (in the application `Y₁ = 700 ≤ Ymax(τ)`).

Conclusion `U1dConcl`: one pair `(Θr, H)`, `C^∞` on an open `W ⊇ [τ₁, τ′] × [14, Y₁]`, with
`Γ_{P(τ)}(Θr(τ, y)) = e^{iθ_∞}(y + iH(τ, y))` on the rectangle, and **every** (G)-witness at every `τ` equals it:
`h = H(τ, ·)`, `ϑ = Θr(τ, ·)` on `[14, Y₁]`. Not stated here (text U-1 (d), remaining parts): `E^A_j ∈ C¹`, the
identities of `lemmaS_A §2` with Lemma P point terms at every `τ`, continuity of window integrals.

The arm bound (`rayY < Y₁` on the tip arm, which makes the ray chart of the tip arc unique although `S₁` self-crosses)
comes from `|k(0)u(0)| < 1`, `|u′| < 2`: `rayY ≤ ‖S₁(0)‖ + 1 + 3·60 ≤ 184`.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 Lift

/-! ### Reflection of the parameter -/

theorem tipChart_reflect {S : Shrinker} {c : ℝ → ℂ} {L : ℝ} {u θ : ℝ → ℝ} (h : IsTipChart S c L u θ) :
    IsTipChart S (fun z => c (-z)) L u (fun x => -θ x) where
  u_contDiffOn := h.u_contDiffOn
  θ_contDiffOn := h.θ_contDiffOn.neg
  θ_injOn := fun a ha b hb e => h.θ_injOn ha hb (neg_inj.1 e)
  θ_deriv_ne := fun x hx => by rw [derivWithin.fun_neg]; exact neg_ne_zero.2 (h.θ_deriv_ne x hx)
  graph := fun x hx => by simp only [neg_neg]; exact h.graph x hx

theorem rayChart_reflect {S : Shrinker} {c : ℝ → ℂ} {Y₀ Y₁ : ℝ} {h ϑ : ℝ → ℝ} (hr : IsRayChart S c Y₀ Y₁ h ϑ) :
    IsRayChart S (fun z => c (-z)) Y₀ Y₁ h (fun y => -ϑ y) where
  h_contDiffOn := hr.h_contDiffOn
  ϑ_contDiffOn := hr.ϑ_contDiffOn.neg
  ϑ_injOn := fun a ha b hb e => hr.ϑ_injOn ha hb (neg_inj.1 e)
  ϑ_deriv_ne := fun y hy => by rw [derivWithin.fun_neg]; exact neg_ne_zero.2 (hr.ϑ_deriv_ne y hy)
  graph := fun y hy => by simp only [neg_neg]; exact hr.graph y hy

theorem linkedRay_reflect {S : Shrinker} {c : ℝ → ℂ} {L Y₀ Y₁ : ℝ} {θ h ϑ : ℝ → ℝ}
    (hl : LinkedRay S c L Y₀ Y₁ θ h ϑ) :
    LinkedRay S (fun z => c (-z)) L Y₀ Y₁ (fun x => -θ x) h (fun y => -ϑ y) where
  ray := rayChart_reflect hl.ray
  link := by obtain ⟨x₀, hx₀, e⟩ := hl.link; exact ⟨x₀, hx₀, by rw [e]⟩
  dir := by have := hl.dir; nlinarith

/-! ### The generic family theorem (both orientations) -/

theorem rayFamily_of_tip {S : Shrinker} {Γ : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)} {L Y₀ Y₁ ta tb θtip : ℝ}
    {u θ h ϑ : ℝ × ℝ → ℝ} (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hL : 0 < L) (hY : Y₀ < Y₁) (hab : ta ≤ tb)
    (htip : ∀ τ ∈ Icc ta tb, IsTipChart S (fun z => Γ (τ, z)) L (fun x => u (τ, x)) (fun x => θ (τ, x)) ∧
      θ (τ, 0) = θtip ∧ (∀ x ∈ Icc (-L) L, |S.k x * u (τ, x)| < 1) ∧ (∀ x ∈ Icc (-L) L, (τ, θ (τ, x)) ∈ U))
    (hray : ∀ τ ∈ Icc ta tb, LinkedRay S (fun z => Γ (τ, z)) L Y₀ Y₁ (fun x => θ (τ, x)) (fun y => h (τ, y))
      (fun y => ϑ (τ, y)) ∧ ∀ y ∈ Icc Y₀ Y₁, (τ, ϑ (τ, y)) ∈ U)
    (harm : ∀ τ ∈ Icc ta tb, ∀ x ∈ Icc (0 : ℝ) L, S.rayY (Γ (τ, θ (τ, x))) < Y₁) :
    ∃ (W : Set (ℝ × ℝ)) (Θ H : ℝ × ℝ → ℝ), IsOpen W ∧ Icc ta tb ×ˢ Icc Y₀ Y₁ ⊆ W ∧
      ContDiffOn ℝ ∞ Θ W ∧ ContDiffOn ℝ ∞ H W ∧
      (∀ p ∈ Icc ta tb ×ˢ Icc Y₀ Y₁, Γ (p.1, Θ p) = S.rayPt p.2 (H p)) ∧
      (∀ p ∈ Icc ta tb ×ˢ Icc Y₀ Y₁, Θ p = ϑ p ∧ H p = h p) := by
  have hLL : -L ≤ L := by linarith
  have hL0 : (0 : ℝ) ∈ Icc (-L) L := ⟨by linarith, hL.le⟩
  have hLm : L ∈ Icc (-L) L := ⟨hLL, le_rfl⟩
  -- `θ(τ, L) − θ(τ, 0)` is continuous and nonzero, so it has one sign
  set F : ℝ → ℝ := fun τ => θ (τ, L) - θ (τ, 0) with hF
  have hFc : ContinuousOn F (Icc ta tb) := by
    intro τ₀ hτ₀
    obtain ⟨hc0, h00, hk0, hU0⟩ := htip τ₀ hτ₀
    obtain ⟨uo, Θ₀, huo, hτuo, hΘc, hsame⟩ := local_family hU hΓ hL hc0 hk0 hU0
    have hev : F =ᶠ[𝓝[Icc ta tb] τ₀] fun τ => Θ₀ (τ, L) - Θ₀ (τ, 0) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (huo.mem_nhds hτuo)] with τ hτ hτu
      obtain ⟨hc, h0, hk, -⟩ := htip τ hτ
      simp only [hF]
      rw [hsame τ hτu _ _ hc (h0.trans h00.symm) hk L hLm, hsame τ hτu _ _ hc (h0.trans h00.symm) hk 0 hL0]
    have hc' : ContinuousAt (fun τ => Θ₀ (τ, L) - Θ₀ (τ, 0)) τ₀ := by
      have h1 : ContinuousAt (fun τ => Θ₀ (τ, L)) τ₀ :=
        ((hΘc (τ₀, L) ⟨hτuo, hLm⟩).comp (f := fun τ : ℝ => ((τ, L) : ℝ × ℝ))
          (continuous_id.prodMk continuous_const).continuousWithinAt
          (fun τ hτ => ⟨hτ, hLm⟩)).continuousAt (huo.mem_nhds hτuo)
      have h2 : ContinuousAt (fun τ => Θ₀ (τ, 0)) τ₀ :=
        ((hΘc (τ₀, 0) ⟨hτuo, hL0⟩).comp (f := fun τ : ℝ => ((τ, 0) : ℝ × ℝ))
          (continuous_id.prodMk continuous_const).continuousWithinAt
          (fun τ hτ => ⟨hτ, hL0⟩)).continuousAt (huo.mem_nhds hτuo)
      exact h1.sub h2
    have hx : F τ₀ = Θ₀ (τ₀, L) - Θ₀ (τ₀, 0) := hev.self_of_nhdsWithin hτ₀
    exact hc'.continuousWithinAt.congr_of_eventuallyEq hev hx
  have hFne : ∀ τ ∈ Icc ta tb, F τ ≠ 0 := fun τ hτ e => by
    have := (htip τ hτ).1.θ_injOn hLm hL0 (sub_eq_zero.1 e); linarith
  obtain ⟨σ, hσ, hσF⟩ := exists_sign isPreconnected_Icc hFc hFne
  rcases lt_or_gt_of_ne hσ with hneg | hpos
  · -- decreasing: reflect the parameter
    set Γ' : ℝ × ℝ → ℂ := fun q => Γ (q.1, -q.2) with hΓ'
    set U' : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => (q.1, -q.2)) ⁻¹' U with hU'
    have hm : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((q.1, -q.2) : ℝ × ℝ)) := contDiff_fst.prodMk contDiff_snd.neg
    have hU'o : IsOpen U' := hU.preimage hm.continuous
    have hΓ's : ContDiffOn ℝ ∞ Γ' U' := hΓ.comp hm.contDiffOn fun q hq => hq
    have hdec : ∀ τ ∈ Icc ta tb, θ (τ, L) < θ (τ, 0) := fun τ hτ => by
      have := hσF τ hτ; simp only [hF] at this; nlinarith
    obtain ⟨hcont, hmono⟩ := rayBase_cont (S := S) (Γ := Γ') (U := U') (θtip := -θtip) (u := u)
      (θ := fun p => -θ p) (h := h) (ϑ := fun p => -ϑ p) hU'o hΓ's hL hY
      (fun τ hτ => by
        obtain ⟨hc, h0, hk, hUθ⟩ := htip τ hτ
        exact ⟨tipChart_reflect hc, by simp [h0], hk, fun x hx => by simpa [hU'] using hUθ x hx⟩)
      (fun τ hτ => ⟨linkedRay_reflect (hray τ hτ).1, fun y hy => by simpa [hU'] using (hray τ hτ).2 y hy⟩)
      (fun τ hτ x hx => by simpa [hΓ'] using harm τ hτ x hx)
      (fun τ hτ => by have := hdec τ hτ; linarith)
    obtain ⟨W, Θ, H, hWo, hKW, hΘ, hH, hWprop, hEq⟩ := rayChart_family (S := S) (Γ := Γ') (U := U')
      (h := h) (ϑ := fun p => -ϑ p) hU'o hΓ's hY hab
      (fun τ hτ => rayChart_reflect (hray τ hτ).1.ray)
      (fun p hp => by simpa [hU'] using (hray p.1 hp.1).2 p.2 hp.2) hmono hcont
    refine ⟨W, fun p => -Θ p, H, hWo, hKW, hΘ.neg, hH, fun p hp => ?_, fun p hp => ?_⟩
    · have := (hWprop p (hKW hp)).2; simpa [hΓ'] using this
    · obtain ⟨e1, e2⟩ := hEq p hp; exact ⟨by simp only [e1, neg_neg], e2⟩
  · have hinc : ∀ τ ∈ Icc ta tb, θ (τ, 0) < θ (τ, L) := fun τ hτ => by
      have := hσF τ hτ; simp only [hF] at this; nlinarith
    obtain ⟨hcont, hmono⟩ := rayBase_cont hU hΓ hL hY htip hray harm hinc
    obtain ⟨W, Θ, H, hWo, hKW, hΘ, hH, hWprop, hEq⟩ :=
      rayChart_family hU hΓ hY hab (fun τ hτ => (hray τ hτ).1.ray) (fun p hp => (hray p.1 hp.1).2 p.2 hp.2)
        hmono hcont
    exact ⟨W, Θ, H, hWo, hKW, hΘ, hH, fun p hp => (hWprop p (hKW hp)).2, hEq⟩

/-! ### The statement -/

/-- The ray part of (G) at a curve `c`, witness form: WP-9 `IsCharts` on `y ∈ [14, Y₁]` (tip chart `(u, θ)` with
`θ(0) = θtip`, ray chart `(h, ϑ)` of the tip arc, link and direction) with the (GS°) bounds of the tip chart. -/
def GRayAt (S : Shrinker) (c : ℝ → ℂ) (θtip Y₁ : ℝ) (u θ h ϑ : ℝ → ℝ) : Prop :=
  IsCharts S c θtip Y₁ u θ h ϑ ∧ (∀ x ∈ Icc (-XS) XS, |S.k x * u x| < 1) ∧
    (∀ x ∈ Icc (-XS) XS, |derivWithin u (Icc (-XS) XS) x| < 2)

/-- **Conclusion of U-1 (d), regularity part.** -/
structure U1dConcl (S : Shrinker) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (t lam xi α : ℝ → ℝ) (τ₁ τ' Y₁ : ℝ)
    (W : Set (ℝ × ℝ)) (Θr H : ℝ × ℝ → ℝ) : Prop where
  W_open : IsOpen W
  rect_sub : Icc τ₁ τ' ×ˢ Icc yG0 Y₁ ⊆ W
  Θ_smooth : ContDiffOn ℝ ∞ Θr W
  H_smooth : ContDiffOn ℝ ∞ H W
  /-- `Γ_{P(τ)}(Θr(τ, y)) = e^{iθ_∞}(y + i H(τ, y))` -/
  graph : ∀ p ∈ Icc τ₁ τ' ×ˢ Icc yG0 Y₁,
    FramePt.curve ⟨t p.1, lam p.1, xi p.1, α p.1⟩ γ (Θr p) = S.rayPt p.2 (H p)
  /-- every (G)-witness at `P(τ)` is `(H, Θr)(τ, ·)` -/
  unique : ∀ τ ∈ Icc τ₁ τ', ∀ u θ h ϑ : ℝ → ℝ,
    GRayAt S (FramePt.curve ⟨t τ, lam τ, xi τ, α τ⟩ γ) θtip Y₁ u θ h ϑ →
      ∀ y ∈ Icc yG0 Y₁, h y = H (τ, y) ∧ ϑ y = Θr (τ, y)

/-- **Theorem U-1 (d), regularity part** (U1:131, :173, :194). -/
def U1d_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ),
    IsCDF I γ → 3 / 2 ≤ S.k 0 → ‖S.Γ 0‖ ≤ 3 →
  ∀ (𝒪 : Set P4) (Aa Ab Aβ : P4 → ℝ), IsOpen 𝒪 →
    ContDiffOn ℝ ∞ Aa 𝒪 → ContDiffOn ℝ ∞ Ab 𝒪 → ContDiffOn ℝ ∞ Aβ 𝒪 →
  ∀ (t lam xi α : ℝ → ℝ) (τ₁ τ' Y₁ : ℝ), τ₁ < τ' → 184 < Y₁ →
    (∀ τ ∈ Icc τ₁ τ', K5.framePt4 t lam xi α τ ∈ 𝒪 ∧ t τ ∈ I ∧ 0 < lam τ ∧
      HasDerivWithinAt t (lam τ ^ 4) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt lam (-(1 / 4 - Aa (K5.framePt4 t lam xi α τ)) * lam τ) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt xi (-(lam τ * Ab (K5.framePt4 t lam xi α τ))) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt α (D.lamt * α τ + Aβ (K5.framePt4 t lam xi α τ)) (Icc τ₁ τ') τ) →
    (∀ τ ∈ Icc τ₁ τ', ∃ u θ h ϑ : ℝ → ℝ,
      GRayAt S (FramePt.curve ⟨t τ, lam τ, xi τ, α τ⟩ γ) θtip Y₁ u θ h ϑ) →
      ∃ (W : Set (ℝ × ℝ)) (Θr H : ℝ × ℝ → ℝ), U1dConcl S γ θtip t lam xi α τ₁ τ' Y₁ W Θr H

set_option pp.parens true in
#print GRayAt
set_option pp.parens true in
#print U1dConcl
set_option pp.parens true in
#print U1d_statement

theorem GRayAt.linked {S : Shrinker} {c : ℝ → ℂ} {θtip Y₁ : ℝ} {u θ h ϑ : ℝ → ℝ}
    (hg : GRayAt S c θtip Y₁ u θ h ϑ) : LinkedRay S c XS yG0 Y₁ θ h ϑ :=
  ⟨hg.1.ray, hg.1.link, hg.1.dir⟩

theorem GRayAt.arm {S : Shrinker} {c : ℝ → ℂ} {θtip Y₁ : ℝ} {u θ h ϑ : ℝ → ℝ}
    (hg : GRayAt S c θtip Y₁ u θ h ϑ) (hk0 : 3 / 2 ≤ S.k 0) (hD : ‖S.Γ 0‖ ≤ 3) (hY : 184 < Y₁) :
    ∀ x ∈ Icc (0 : ℝ) XS, S.rayY (c (θ x)) < Y₁ :=
  arm_rayY_lt S (by norm_num [XS]) hg.1.tip
    (hg.2.1 0 ⟨by norm_num [XS], by norm_num [XS]⟩) hk0 (fun x hx => (hg.2.2 x hx).le) hD
    (by norm_num [XS]; linarith)

/-- **U-1 (d), regularity part, proved.** -/
theorem U1d_holds : U1d_statement := by
  intro S D I γ θtip hγ hk0 hD 𝒪 Aa Ab Aβ h𝒪 hAa hAb hAβ t lam xi α τ₁ τ' Y₁ hlt hY hpath hG
  have hXS : (0 : ℝ) < XS := by norm_num [XS]
  have hY0 : yG0 < Y₁ := by unfold yG0; linarith
  -- (GS°) along the path, from the witnesses
  have hGS : ∀ τ ∈ Icc τ₁ τ', GSoAt S γ θtip ⟨t τ, lam τ, xi τ, α τ⟩ := fun τ hτ => by
    obtain ⟨u, θ, h, ϑ, hg⟩ := hG τ hτ
    exact ⟨u, θ, hg.1.tip, hg.1.tip0, hg.2.1, hg.2.2⟩
  obtain ⟨C⟩ := exists_pathChart S D I γ θtip hγ 𝒪 Aa Ab Aβ h𝒪 hAa hAb hAβ t lam xi α τ₁ τ' hlt hpath hGS
  set Γ : ℝ × ℝ → ℂ := frameCurve γ C.t' C.lam' C.xi' with hΓdef
  set U : Set (ℝ × ℝ) := C.V ×ˢ univ with hUdef
  have hUo : IsOpen U := C.V_open.prod isOpen_univ
  have hΓeq : ∀ τ ∈ Icc τ₁ τ', (fun z => Γ (τ, z)) = FramePt.curve ⟨t τ, lam τ, xi τ, α τ⟩ γ := by
    intro τ hτ
    obtain ⟨e1, e2, e3, -⟩ := C.eq τ hτ
    funext z
    simp only [hΓdef, frameCurve, FramePt.curve, e1, e2, e3]
  choose! uf θf hf ϑf hgf using hG
  set u : ℝ × ℝ → ℝ := fun p => uf p.1 p.2
  set θ : ℝ × ℝ → ℝ := fun p => θf p.1 p.2
  set h : ℝ × ℝ → ℝ := fun p => hf p.1 p.2
  set ϑ : ℝ × ℝ → ℝ := fun p => ϑf p.1 p.2
  have hgf' : ∀ τ ∈ Icc τ₁ τ', GRayAt S (fun z => Γ (τ, z)) θtip Y₁ (uf τ) (θf τ) (hf τ) (ϑf τ) :=
    fun τ hτ => by rw [hΓeq τ hτ]; exact hgf τ hτ
  have hUτ : ∀ τ ∈ Icc τ₁ τ', ∀ z : ℝ, (τ, z) ∈ U := fun τ hτ z => ⟨C.Icc_V hτ, mem_univ _⟩
  obtain ⟨W, Θr, H, hWo, hKW, hΘ, hH, hgraph, hEq⟩ :=
    rayFamily_of_tip (S := S) (Γ := Γ) (U := U) (L := XS) (Y₀ := yG0) (Y₁ := Y₁) (θtip := θtip)
      (u := u) (θ := θ) (h := h) (ϑ := ϑ) hUo C.Γ_sm hXS hY0 hlt.le
      (fun τ hτ => ⟨(hgf' τ hτ).1.tip, (hgf' τ hτ).1.tip0, (hgf' τ hτ).2.1, fun x _ => hUτ τ hτ _⟩)
      (fun τ hτ => ⟨(hgf' τ hτ).linked, fun y _ => hUτ τ hτ _⟩)
      (fun τ hτ => (hgf' τ hτ).arm hk0 hD hY)
  refine ⟨W, Θr, H, ⟨hWo, hKW, hΘ, hH, fun p hp => ?_, fun τ hτ u' θ' h' ϑ' hg' y hy => ?_⟩⟩
  · rw [← hΓeq p.1 hp.1]; exact hgraph p hp
  · rw [← hΓeq τ hτ] at hg'
    -- the tip charts agree, so `(h', ϑ')` is a linked ray chart over the chosen arm
    have htu := tipChart_unique S _ XS u' θ' (uf τ) (θf τ) hg'.1.tip (hgf' τ hτ).1.tip
      (hg'.1.tip0.trans (hgf' τ hτ).1.tip0.symm) hg'.2.1
    have hsub : Icc (0 : ℝ) XS ⊆ Icc (-XS) XS := Icc_subset_Icc_left (by norm_num [XS])
    have hl' : LinkedRay S (fun z => Γ (τ, z)) XS yG0 Y₁ (θf τ) h' ϑ' := by
      refine ⟨hg'.1.ray, ?_, ?_⟩
      · obtain ⟨x₀, hx₀, e⟩ := hg'.1.link
        exact ⟨x₀, hx₀, e.trans (htu x₀ (hsub hx₀)).1⟩
      · have e0 := (htu 0 ⟨by norm_num [XS], by norm_num [XS]⟩).1
        have eL := (htu XS ⟨by norm_num [XS], le_rfl⟩).1
        rw [← e0, ← eL]; exact hg'.1.dir
    have := rayChart_unique S hXS hY0 (hgf' τ hτ).1.tip ((hgf' τ hτ).arm hk0 hD hY) hl' (hgf' τ hτ).linked y hy
    obtain ⟨e1, e2⟩ := hEq (τ, y) ⟨hτ, hy⟩
    exact ⟨this.2.trans e2.symm, this.1.trans e1.symm⟩

/-- info: 'CWFlow.Hairclip.U1P.rayFamily_of_tip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rayFamily_of_tip

/-- info: 'CWFlow.Hairclip.U1P.U1d_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms U1d_holds

end CWFlow.Hairclip.U1P
