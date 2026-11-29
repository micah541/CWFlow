import CWFlow.Hairclip.U1P.GS4D
import CWFlow.Hairclip.U1P.ModA
import CWFlow.Hairclip.DefsWellDefined

/-!
# WP-19: **`Bmod_closed_statement` proved** (𝔅_mod is closed on slabs)

`v44/U1_regularity_v44.tex:157` ("`K` … is bounded, and closed: … (GS) holds at `P` (the limit argument of GS-4), and
the box inequalities are closed conditions in `P`"). Records `writeup/lean_wp/WP19/`.

Sequential closedness: a limit `P*` of points of `𝔅_mod ∩ slab` lies in the slab, so `t* ∈ I`, `λ* > 0`; (GS) at `P*`
by `gs_limit_frame` (GS-4); then (GS°) at `P*`, so `local_GSo` gives a jointly `C^∞` chart `𝒰` near `P*` equal to
`gsU` on `[−60, 60]`. Since `gsU` is arbitrary outside `[−60, 60]`, the box quantities and `Λ` are passed to the local
chart by `shapeRhoSq_congr`, `VSq_congr`, `Lam_congr` (WP-8) and `derivWithin_congr` / `iteratedDerivWithin_congr`;
there they are continuous in `P` (jointly continuous `x`-jets, `contOn_sliceIter`; parametric integrals,
`continuousAt_pint0`), so the closed inequalities pass to the limit.

`Bmod_closed_zero`: the same for `𝔅_mod ∩ {c_j = 0}` (review R_WP19 N-2: the set WP-20 may need).
-/

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff Interval

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp Lift

theorem sliceE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E × ℝ → ℝ} {a : E} {y : ℝ}
    (hd : DifferentiableAt ℝ F (a, y)) : HasDerivAt (fun z => F (a, z)) (fderiv ℝ F (a, y) (0, 1)) y := by
  have hp : HasDerivAt (fun z : ℝ => ((a, z) : E × ℝ)) ((0, 1) : E × ℝ) y :=
    (hasDerivAt_const y a).prodMk (hasDerivAt_id y)
  exact hd.hasFDerivAt.comp_hasDerivAt y hp

/-- `x`-jets of a `Cⁿ` function on an open set of `E × ℝ` are jointly continuous (order `≤ n`). -/
theorem contOn_sliceIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set (E × ℝ)} (hO : IsOpen O) :
    ∀ (j n : ℕ) (F : E × ℝ → ℝ), ContDiffOn ℝ n F O → j ≤ n →
      ContinuousOn (fun p => iteratedDeriv j (fun y => F (p.1, y)) p.2) O
  | 0, _, F, hF, _ => by simpa using hF.continuousOn
  | j + 1, n, F, hF, hj => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set G : E × ℝ → ℝ := fun p => fderiv ℝ F p (0, 1) with hG
    have hGs : ContDiffOn ℝ m G O :=
      (hF.fderiv_of_isOpen hO (by push_cast; exact le_rfl)).clm_apply contDiffOn_const
    have ih := contOn_sliceIter hO j m G hGs (by omega)
    refine ih.congr fun p hp => ?_
    show iteratedDeriv (j + 1) (fun y => F (p.1, y)) p.2 = iteratedDeriv j (fun y => G (p.1, y)) p.2
    rw [iteratedDeriv_succ']
    have hOs : IsOpen {y : ℝ | (p.1, y) ∈ O} := hO.preimage (continuous_const.prodMk continuous_id)
    have hev : deriv (fun y => F (p.1, y)) =ᶠ[𝓝 p.2] fun y => G (p.1, y) := by
      filter_upwards [hOs.mem_nhds (show (p.1, p.2) ∈ O from hp)] with y hy
      have hd : DifferentiableAt ℝ F (p.1, y) :=
        (hF.contDiffAt (hO.mem_nhds hy)).differentiableAt (by exact_mod_cast Nat.succ_ne_zero m)
      exact (sliceE hd).deriv
    exact hev.iteratedDeriv_eq j

/-- Continuity of `p ↦ ∫ₐᵇ G(p, x) dx` at a point of an open `U`, for `G` continuous on `U × [a, b]`. -/
theorem continuousAt_pint0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {U : Set E}
    (hU : IsOpen U) {p₀ : E} (hp₀ : p₀ ∈ U) {a b : ℝ} (hab : a ≤ b) {G : E × ℝ → ℝ}
    (hG : ContinuousOn G (U ×ˢ Icc a b)) : ContinuousAt (fun p => ∫ x in a..b, G (p, x)) p₀ := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU p₀ hp₀
  have hcb : closedBall p₀ (r / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p₀ (r / 2)).prod isCompact_Icc).exists_bound_of_continuousOn
    (hG.mono (prod_mono hcb le_rfl))
  have hIoc : Ι a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have hs : ball p₀ (r / 2) ∈ 𝓝 p₀ := ball_mem_nhds _ (half_pos hr)
  have hsl : ∀ p ∈ U, ContinuousOn (fun x => G (p, x)) (Icc a b) := fun p hp =>
    hG.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hp, hx⟩
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => C) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hs] with p hp
    exact ((hsl p (hcb (ball_subset_closedBall hp))).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono hIoc le_rfl)
  · filter_upwards [hs] with p hp
    exact Eventually.of_forall fun x hx => hC (p, x) ⟨ball_subset_closedBall hp, hIoc hx⟩
  · refine Eventually.of_forall fun x hx => ?_
    have hm : ContinuousWithinAt (fun p : E => (p, x)) U p₀ :=
      (continuous_id.prodMk continuous_const).continuousWithinAt
    have h1 : ContinuousWithinAt (fun p => G (p, x)) U p₀ :=
      ContinuousWithinAt.comp (g := G) (f := fun p : E => (p, x)) (hG (p₀, x) ⟨hp₀, hIoc hx⟩) hm
        fun p hp => (⟨hp, hIoc hx⟩ : (p, x) ∈ U ×ˢ Icc a b)
    exact h1.continuousAt (hU.mem_nhds hp₀)

theorem iteratedDerivWithin_Icc_interior {f : ℝ → ℝ} {a b x : ℝ} (n : ℕ) (hx : x ∈ Ioo a b) :
    iteratedDerivWithin n f (Icc a b) x = iteratedDeriv n f x := by
  have h1 : iteratedDerivWithin n f (Icc a b ∩ Ioo a b) x = iteratedDerivWithin n f (Icc a b) x := by
    simp only [iteratedDerivWithin]
    rw [iteratedFDerivWithin_inter' (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx))]
  rw [← h1, inter_eq_right.2 Ioo_subset_Icc_self]
  exact iteratedDerivWithin_of_isOpen isOpen_Ioo hx

/-- **`𝔅_mod` is closed on the slabs** (WP-19-S `Bmod_closed_statement`, unchanged). -/
theorem Bmod_closed_holds : Bmod_closed_statement := by
  intro S D t₀ Tend γ θtip Λbar hγ hsym htip s₀ s ℓ₀ hs₀ hs hℓ₀
  set I : Set ℝ := {t : ℝ | t₀ < t ∧ (t : EReal) < Tend}
  have hσ1 : -28 < S.sigmaTip := by have := htip.1; linarith
  have hσ2 : S.sigmaTip ≤ 32 := by have := htip.2; linarith
  have hslab : IsClosed {P : P4 | s₀ ≤ P.1 ∧ P.1 ≤ s ∧ ℓ₀ ≤ P.2.1} :=
    (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_const (continuous_fst.comp continuous_snd)))
  refine IsSeqClosed.isClosed fun {Pn Ps} hmem hlim => ?_
  have hPs : s₀ ≤ Ps.1 ∧ Ps.1 ≤ s ∧ ℓ₀ ≤ Ps.2.1 :=
    hslab.mem_of_tendsto hlim (Eventually.of_forall fun n => (hmem n).2)
  have hI : Ps.1 ∈ I := ⟨lt_of_lt_of_le hs₀ hPs.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hPs.2.1) hs⟩
  have hl : 0 < Ps.2.1 := lt_of_lt_of_le hℓ₀ hPs.2.2
  -- (GS) at the limit: GS-4
  have hGS : GSat S γ θtip (toFP Ps) :=
    gs_limit_frame S hγ hsym (q := fun n => tlx (Pn n)) (qs := tlx Ps) (continuous_tlx.tendsto _ |>.comp hlim)
      hI hl.ne' fun n => (hmem n).1.1
  have hOGS : tlx Ps ∈ OGS S I γ θtip := ⟨hI, hl, hGS.gso⟩
  obtain ⟨𝒩, v, 𝒰, h𝒩o, hq𝒩, -, hvo, hIv, h𝒰s, hgs⟩ := local_GSo S hγ hsym hOGS
  -- the local remainder
  set Wl : P4 × ℝ → ℝ := fun p => 𝒰 (tlx p.1, p.2) - p.1.2.2.2 * D.psi3 p.2 - p.1.2.2.2 ^ 2 * D.h2 p.2 with hWl
  set U : Set P4 := tlx ⁻¹' 𝒩 with hU
  have hUo : IsOpen U := h𝒩o.preimage continuous_tlx
  have hPsU : Ps ∈ U := hq𝒩
  have hO : IsOpen (U ×ˢ v) := hUo.prod hvo
  have hα : ContDiff ℝ ∞ (fun p : P4 × ℝ => p.1.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have hWls : ContDiffOn ℝ 4 Wl (U ×ˢ v) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : P4 × ℝ => 𝒰 (tlx p.1, p.2)) (U ×ˢ v) :=
      h𝒰s.comp ((contDiff_tlx.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun p hp => ⟨hp.1, hp.2⟩
    exact ((h1.of_le (Lift.natCast_le_infty 4)).sub ((hα.contDiffOn.of_le (Lift.natCast_le_infty 4)).mul
      (D.psi3_contDiff.comp contDiff_snd).contDiffOn)).sub (((hα.contDiffOn.of_le (Lift.natCast_le_infty 4)).pow 2).mul
      (D.h2_contDiff.comp contDiff_snd).contDiffOn)
  have hev : ∀ᶠ n in atTop, Pn n ∈ U := hlim (hUo.mem_nhds hPsU)
  have heqw : ∀ P ∈ U, ∀ x ∈ Icc (-XS) XS,
      wOf D P.2.2.2 (gsU S γ θtip (toFP P)) x = Wl (P, x) := by
    intro P hP x hx
    have h := hgs (tlx P) hP P.2.2.2 x hx
    have h' : gsU S γ θtip (toFP P) x = 𝒰 (tlx P, x) := h
    simp only [wOf, hWl, h']
  have heqo : ∀ P ∈ U, ∀ x ∈ Ioo (-60 : ℝ) 60,
      wOf D P.2.2.2 (gsU S γ θtip (toFP P)) x = Wl (P, x) := fun P hP x hx =>
    heqw P hP x (by unfold XS; exact Ioo_subset_Icc_self hx)
  -- closing tool
  have hclose : ∀ {Q : P4 → ℝ} {c : ℝ}, ContinuousAt Q Ps → (∀ᶠ n in atTop, Q (Pn n) ≤ c) → Q Ps ≤ c :=
    fun hQ h => le_of_tendsto (hQ.tendsto.comp hlim) h
  have hX0 : (0 : ℝ) ≤ S.xChi1 := by unfold Shrinker.xChi1; linarith
  have hXv : Icc (0 : ℝ) S.xChi1 ⊆ v := fun x hx =>
    hIv ⟨by unfold XS; linarith [hx.1], by have := htip.1; unfold Shrinker.xChi1 at hx; unfold XS; linarith [hx.2]⟩
  have hVv : Icc xIR0 xOR1 ⊆ v := fun x hx =>
    hIv ⟨by unfold XS xIR0 at *; linarith [hx.1], by unfold XS xOR1 at *; linarith [hx.2]⟩
  -- continuity of the integrals
  have hshape : ∀ j ≤ 2, ContinuousAt (fun P => shapeRhoSq S (fun x => Wl (P, x)) j) Ps := by
    intro j hj
    have hF : ContDiffOn ℝ (3 : ℕ) (fun p : P4 × ℝ => S.chi p.2 * Wl p) (U ×ˢ v) :=
      (((EI.contDiff_chi S).comp contDiff_snd).contDiffOn).mul (hWls.of_le (by norm_num))
    have hc := contOn_sliceIter hO j 3 _ hF (by omega)
    refine continuousAt_pint0 hUo hPsU hX0 (G := fun p => rho p.2 * iteratedDeriv j
      (wTilde S fun y => Wl (p.1, y)) p.2 ^ 2) ?_
    exact (EI.continuous_rho.comp continuous_snd).continuousOn.mul
      ((hc.mono (prod_mono le_rfl hXv)).pow 2)
  have hvsq : ∀ j ≤ 2, ContinuousAt (fun P => VSq (fun x => Wl (P, x)) j) Ps := by
    intro j hj
    have hF : ContDiffOn ℝ (3 : ℕ) (fun p : P4 × ℝ => zeta p.2 * fderiv ℝ Wl p (0, 1)) (U ×ˢ v) :=
      ((EI.contDiff_zeta.comp contDiff_snd).contDiffOn).mul
        ((hWls.fderiv_of_isOpen hO (m := (3 : ℕ)) (by exact_mod_cast (show (3 : ℕ) + 1 ≤ 4 by norm_num))).clm_apply
          contDiffOn_const)
    have hc := contOn_sliceIter hO j 3 _ hF (by omega)
    have hcongr : ∀ p ∈ U ×ˢ v, iteratedDeriv j (vOf fun y => Wl (p.1, y)) p.2 =
        iteratedDeriv j (fun y => zeta y * fderiv ℝ Wl (p.1, y) (0, 1)) p.2 := by
      intro p hp
      have hOs : IsOpen {y : ℝ | (p.1, y) ∈ U ×ˢ v} := hO.preimage (continuous_const.prodMk continuous_id)
      refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
      filter_upwards [hOs.mem_nhds (show (p.1, p.2) ∈ U ×ˢ v from hp)] with y hy
      have hd : DifferentiableAt ℝ Wl (p.1, y) := (hWls.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num)
      simp only [vOf, (sliceE hd).deriv]
    refine continuousAt_pint0 hUo hPsU (by norm_num [xIR0, xOR1]) (G := fun p => wW p.2 * iteratedDeriv j
      (vOf fun y => Wl (p.1, y)) p.2 ^ 2) ?_
    exact (K6.continuous_wW.comp continuous_snd).continuousOn.mul
      (((hc.mono (prod_mono le_rfl hVv)).congr fun p hp => hcongr p ⟨hp.1, hVv hp.2⟩).pow 2)
  have hjet : ∀ j ≤ 2, ∀ x ∈ v, ContinuousAt (fun P => iteratedDeriv j (fun y => Wl (P, y)) x) Ps := by
    intro j hj x hx
    have hc := contOn_sliceIter hO j 4 Wl hWls (by omega)
    have hm : ContinuousWithinAt (fun P : P4 => (P, x)) U Ps :=
      (continuous_id.prodMk continuous_const).continuousWithinAt
    have h1 : ContinuousWithinAt (fun P => iteratedDeriv j (fun y => Wl (P, y)) x) U Ps :=
      ContinuousWithinAt.comp (g := fun p : P4 × ℝ => iteratedDeriv j (fun y => Wl (p.1, y)) p.2)
        (f := fun P : P4 => (P, x)) (hc (Ps, x) ⟨hPsU, hx⟩) hm fun P hP => (⟨hP, hx⟩ : (P, x) ∈ U ×ˢ v)
    exact h1.continuousAt (hUo.mem_nhds hPsU)
  -- the members
  have hstripI : ∀ x ∈ Icc S.xChi0 S.xChi1, x ∈ Ioo (-XS) XS := fun x hx => by
    have := htip.1; have := htip.2; unfold Shrinker.xChi0 Shrinker.xChi1 at hx; unfold XS
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hD1 : ∀ P ∈ U, ∀ x ∈ Ioo (-XS) XS, wD1 (wOf D P.2.2.2 (gsU S γ θtip (toFP P))) x =
      iteratedDeriv 1 (fun y => Wl (P, y)) x := by
    intro P hP x hx
    simp only [wD1, iteratedDeriv_one]
    rw [derivWithin_congr (fun y hy => heqw P hP y hy) (heqw P hP x (Ioo_subset_Icc_self hx)),
      derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  have hD2 : ∀ P ∈ U, ∀ x ∈ Ioo (-XS) XS, wD2 (wOf D P.2.2.2 (gsU S γ θtip (toFP P))) x =
      iteratedDeriv 2 (fun y => Wl (P, y)) x := by
    intro P hP x hx
    simp only [wD2]
    rw [iteratedDerivWithin_congr (fun y hy => heqw P hP y hy) (Ioo_subset_Icc_self hx),
      iteratedDerivWithin_Icc_interior 2 hx]
  refine ⟨⟨hGS, ?_, ?_⟩, hPs⟩
  · -- the validity box
    have hW : ∀ P ∈ U, ∀ j, shapeRhoSq S (wOf D P.2.2.2 (gsU S γ θtip (toFP P))) j =
        shapeRhoSq S (fun x => Wl (P, x)) j := fun P hP j => shapeRhoSq_congr S hσ1 hσ2 (heqo P hP) j
    refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
    · have hc : ContinuousAt (fun P : P4 => |P.2.2.2|) Ps :=
        (continuous_abs.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
      exact hclose hc (Eventually.of_forall fun n => (hmem n).1.2.1.alpha)
    · rw [hW Ps hPsU 0]
      exact hclose (hshape 0 (by norm_num)) (by
        filter_upwards [hev] with n hn; rw [← hW _ hn 0]; exact (hmem n).1.2.1.A)
    · rw [hW Ps hPsU 1]
      exact hclose (hshape 1 (by norm_num)) (by
        filter_upwards [hev] with n hn; rw [← hW _ hn 1]; exact (hmem n).1.2.1.W1)
    · have hxI := hstripI x hx
      have hxv : x ∈ v := hIv (Ioo_subset_Icc_self hxI)
      have h0 : ∀ P ∈ U, wOf D P.2.2.2 (gsU S γ θtip (toFP P)) x = iteratedDeriv 0 (fun y => Wl (P, y)) x :=
        fun P hP => by rw [iteratedDeriv_zero]; exact heqw P hP x (Ioo_subset_Icc_self hxI)
      have hcl : ∀ j ≤ 2, ∀ g : P4 → ℝ, (∀ P ∈ U, g P = iteratedDeriv j (fun y => Wl (P, y)) x) →
          (∀ n, |g (Pn n)| ≤ 0.02) → |g Ps| ≤ 0.02 := by
        intro j hj g hg hb
        rw [hg Ps hPsU]
        exact hclose ((continuous_abs.continuousAt).comp (hjet j hj x hxv)) (by
          filter_upwards [hev] with n hn
          show |iteratedDeriv j (fun y => Wl (Pn n, y)) x| ≤ 0.02
          rw [← hg _ hn]; exact hb n)
      exact ⟨hcl 0 (by norm_num) _ h0 fun n => ((hmem n).1.2.1.strip x hx).1,
        hcl 1 (by norm_num) _ (fun P hP => hD1 P hP x hxI) fun n => ((hmem n).1.2.1.strip x hx).2.1,
        hcl 2 (by norm_num) _ (fun P hP => hD2 P hP x hxI) fun n => ((hmem n).1.2.1.strip x hx).2.2⟩
  · -- `Λ ≤ Λ̄`
    have hL : ∀ P ∈ U, LamOf S D P.2.2.2 (gsU S γ θtip (toFP P)) = Lam S (fun x => Wl (P, x)) :=
      fun P hP => Lam_congr S hσ1 hσ2 (heqo P hP)
    have hc : ContinuousAt (fun P => Lam S (fun x => Wl (P, x))) Ps := by
      unfold Lam energyE energyEI
      exact ((hshape 0 (by norm_num)).add (continuousAt_const.mul (hshape 2 le_rfl))).add
        (continuousAt_const.mul ((hvsq 0 (by norm_num)).add (continuousAt_const.mul (hvsq 2 le_rfl))))
    rw [hL Ps hPsU]
    exact hclose hc (by filter_upwards [hev] with n hn; rw [← hL _ hn]; exact (hmem n).1.2.2)

/-- **The variant with the constraints** (review R_WP19 N-2): `𝔅_mod ∩ {c_j = 0}` is closed on the slabs. -/
theorem Bmod_closed_zero (S : Shrinker) (D : Step3.SlowData) (t₀ : ℝ) (Tend : EReal) (γ : ℝ × ℝ → ℂ)
    (θtip Λbar : ℝ) (hγ : IsCDF {t : ℝ | t₀ < t ∧ (t : EReal) < Tend} γ)
    (hsym : SymAbout {t : ℝ | t₀ < t ∧ (t : EReal) < Tend} γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3)
    (s₀ s ℓ₀ : ℝ) (hs₀ : t₀ < s₀) (hs : (s : EReal) < Tend) (hℓ₀ : 0 < ℓ₀) :
    IsClosed (BmodSet S D γ θtip Λbar ∩ {P : P4 | ∀ j : Fin 3, cMod S D γ θtip j P = 0} ∩
      {P : P4 | s₀ ≤ P.1 ∧ P.1 ≤ s ∧ ℓ₀ ≤ P.2.1}) := by
  set I : Set ℝ := {t : ℝ | t₀ < t ∧ (t : EReal) < Tend}
  have hB := Bmod_closed_holds S D t₀ Tend γ θtip Λbar hγ hsym htip s₀ s ℓ₀ hs₀ hs hℓ₀
  refine IsSeqClosed.isClosed fun {Pn Ps} hmem hlim => ?_
  have hPs := hB.mem_of_tendsto hlim (Eventually.of_forall fun n => ⟨(hmem n).1.1, (hmem n).2⟩)
  have hI : Ps.1 ∈ I := ⟨lt_of_lt_of_le hs₀ hPs.2.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hPs.2.2.1) hs⟩
  have hO : Ps ∈ OGSP S I γ θtip := ⟨hI, lt_of_lt_of_le hℓ₀ hPs.2.2.2, hPs.1.1.gso⟩
  refine ⟨⟨hPs.1, fun j => ?_⟩, hPs.2⟩
  have hc : ContinuousAt (cMod S D γ θtip j) Ps :=
    ((cMod_smooth S D hγ hsym htip hf3 j).contDiffAt ((OGSP_open S hγ hsym).mem_nhds hO)).continuousAt
  exact tendsto_nhds_unique (hc.tendsto.comp hlim) (tendsto_const_nhds.congr fun n => ((hmem n).1.2 j).symm)

/-- info: 'CWFlow.Hairclip.U1P.Bmod_closed_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Bmod_closed_holds

/-- info: 'CWFlow.Hairclip.U1P.Bmod_closed_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Bmod_closed_zero

end CWFlow.Hairclip.U1P
