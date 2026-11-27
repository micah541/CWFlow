import CWFlow.Hairclip.SAD1.EnergyId
import CWFlow.Hairclip.SAD1.UEqT

/-!
# `EnergyId.lean` for the true-reading hypotheses `SAHypT` (REVIEW_CONV2 F-2)

Records `writeup/lean_wp/TRUE_READ/`. `EnergyId.lean` (sha256 `f145380c4ff6db4d…`) is **unchanged**. Its lemmas take
`h : SAHyp S D B τ' N2` (Lean-reading chart) but use only the fields `le`, `smooth`, `alpha_smooth`
(`grep 'h\.'`). Here the 14 lemmas of `EnergyId.lean` with an `SAHyp` hypothesis (up to `energy_id_0`, `energy_id_1`) are restated for `h : SAReg B τ'` with the **same proof text** and renamed `X ↦ XR`
(generated mechanically by `TRUE_READ/tools/gen_T.py`, which also checks the file); then `XT` states each for
`h : SAHypT S D B τ' N2` (`HypT.lean`) with the same binders after `h` and the same conclusion, proved by
`XR h.toReg`. Definitions and hypothesis-free lemmas are reused from `EnergyId.lean`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1

open LemmaO (coefA coefB)
open Cut (JetOn XiJ epsF)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

variable {B : BSData} {τ' : ℝ}

theorem Vsl_smooth_IccR (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (Vsl B τ) (Icc lo hi) :=
  h.smooth.comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => ((τ, s) : ℝ × ℝ)).contDiffOn fun s hs => ⟨hτ, hs⟩

theorem dq_smoothR (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (fun s => Coef.dqA (Usl B τ s) (Vsl B τ s)) (Icc lo hi) ∧
      ContDiffOn ℝ ∞ (fun s => Coef.dqB (Usl B τ s) (Vsl B τ s)) (Icc lo hi) :=
  dq_comp (Usl_contDiff B τ).contDiffOn (Vsl_smooth_IccR h hτ)

theorem A0W_smoothR (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (A0W B τ) (Icc lo hi) := by
  obtain ⟨hq, hq'⟩ := dq_smoothR h hτ
  have hU : ContDiffOn ℝ ∞ (Usl B τ) (Icc lo hi) := (Usl_contDiff B τ).contDiffOn
  have e : A0W B τ = fun s => Coef.dqA (Usl B τ s) (Vsl B τ s) * (pExp ^ 2 * Usl B τ s - pExp * Usl B τ s)
      + Coef.dqB (Usl B τ s) (Vsl B τ s) * (pExp * Usl B τ s) ^ 2 := by
    funext s; simp only [A0W, Coef.A0pt]
  rw [e]
  exact (hq.mul ((contDiffOn_const.mul hU).sub (contDiffOn_const.mul hU))).add
    (hq'.mul ((contDiffOn_const.mul hU).pow 2))

theorem A1W_smoothR (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (A1W B τ) (Icc lo hi) := by
  have hV := Vsl_smooth_IccR h hτ
  have hU : ContDiffOn ℝ ∞ (Usl B τ) (Icc lo hi) := (Usl_contDiff B τ).contDiffOn
  have hA : ContDiffOn ℝ ∞ (fun s => coefA (Vsl B τ s)) (Icc lo hi) := contDiff_coefA.comp_contDiffOn hV
  have hB : ContDiffOn ℝ ∞ (fun s => coefB (Vsl B τ s)) (Icc lo hi) := contDiff_coefB.comp_contDiffOn hV
  have hd : ContDiffOn ℝ ∞ (derivWithin (Vsl B τ) (Icc lo hi)) (Icc lo hi) :=
    hV.derivWithin (uniqueDiffOn_Icc log14_lt_log700) (by exact_mod_cast le_top)
  exact hA.neg.add (hB.mul (hd.add (contDiffOn_const.mul hU)))

theorem A2W_smoothR (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (A2W B τ) (Icc lo hi) :=
  contDiff_coefA.comp_contDiffOn (Vsl_smooth_IccR h hτ)

theorem AW_smoothR (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ∀ i : ℕ, ContDiffOn ℝ ∞ (AW B τ i) (Icc lo hi)
  | 0 => A0W_smoothR h hτ
  | 1 => A1W_smoothR h hτ
  | (_ + 2) => A2W_smoothR h hτ

theorem jetOn_aJR (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (i n : ℕ) :
    JetOn (aJ B τ i) n lo hi :=
  jetOn_within (AW_smoothR h hτ i) n

theorem jetOn_zJR (h : SAReg B τ') (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (n : ℕ) :
    JetOn (zJ B τ' τ) n lo hi :=
  ⟨fun k _ => (zeta_continuousOnR h hlt k).comp (by fun_prop : Continuous fun s : ℝ => ((τ, s) : ℝ × ℝ)).continuousOn
      fun s hs => ⟨hτ, hs⟩,
    fun k _ s hs => zeta_hasDerivAt_sR h hlt k hτ hs⟩

/-- `D(Gj r) = Gj (r+1)` inside, `r ≤ 2`. -/
theorem hasDerivAt_GjR (h : SAReg B τ') (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ∀ r < 3, ∀ s ∈ Ioo lo hi, HasDerivAt (Gj B τ' τ r) (Gj B τ' τ (r + 1) s) s := by
  intro r hr s hs
  have hz := (jetOn_zJR h hlt hτ 5).2
  have ha : ∀ i, ∀ k < 3, HasDerivAt (aJ B τ i k) (aJ B τ i (k + 1) s) s :=
    fun i k hk => (jetOn_aJR h hτ i 3).2 k hk s hs
  have H2 := hasDerivAt_P (a := aJ B τ 2) (z := zJ B τ' τ) 2 (ha 2) (fun k hk => hz k (by omega) s hs) r hr
  have H1 := hasDerivAt_P (a := aJ B τ 1) (z := zJ B τ' τ) 1 (ha 1) (fun k hk => hz k (by omega) s hs) r hr
  have H0 := hasDerivAt_P (a := aJ B τ 0) (z := zJ B τ' τ) 0 (ha 0) (fun k hk => hz k (by omega) s hs) r hr
  exact (H2.add H1).add H0

/-- **`G(V) − G(U) = Gj 0` inside** (`calG_decompR` in the jets of the closed interval). -/
theorem calG_jetsR (h : SAReg B τ') (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ∀ s ∈ Ioo lo hi, slopeG (Vsl B τ) s - slopeG (Usl B τ) s = Gj B τ' τ 0 s := by
  intro s hs
  rw [calG_decompR h hτ hs, zeta_eqR h hlt hτ 2 hs, zeta_eqR h hlt hτ 1 hs, zeta_eqR h hlt hτ 0 hs,
    deriv_Usl, iteratedDeriv_two_Usl, ← derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  simp only [Gj, P, aJ, AW, iteratedDerivWithin_zero, A2W, A1W, A0W, zJ]

/-- **`∂_τ z₀ = −c z₁ − ε L𝒢 + R`** at interior `(τ, s)`. -/
theorem zetaT0_eqR (h : SAReg B τ') {cθ : ℝ}
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi) :
    zetaT B τ' 0 (τ, s) = -(cOf (B.a τ) (B.b τ) cθ s * zJ B τ' τ 1 s)
      - epsF s * (Gj B τ' τ 2 s - 5 * Gj B τ' τ 1 s + 6 * Gj B τ' τ 0 s) + Rforc B cθ τ s := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hu := (vA_hasDerivAt_tR h hτ hs).unique (u_equationR h hsl hτ hs)
  obtain ⟨d1, d2, _⟩ := lop_of_jets isOpen_Ioo (calG_jetsR h hlt hτI) (hasDerivAt_GjR h hlt hτI) s hs
  rw [hu, zeta_eqR h hlt hτI 1 hs]
  simp only [Lop, d1, d2, calG_jetsR h hlt hτI s hs, zJ, epsF]

/-- **`∂_τ z₁ = −(c z₂ + c_s z₁) − D(ε L𝒢) + ∂_sR`** at interior `(τ, s)`. -/
theorem zetaT1_eqR (h : SAReg B τ') {cθ : ℝ}
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi) :
    zetaT B τ' 1 (τ, s) = -(Cut.c1Of (B.b τ) cθ s * zJ B τ' τ 1 s + cOf (B.a τ) (B.b τ) cθ s * zJ B τ' τ 2 s)
      - (-4 * epsF s * (Gj B τ' τ 2 s - 5 * Gj B τ' τ 1 s + 6 * Gj B τ' τ 0 s)
        + epsF s * (Gj B τ' τ 3 s - 5 * Gj B τ' τ 2 s + 6 * Gj B τ' τ 1 s))
      + deriv (Rforc B cθ τ) s := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hG := hasDerivAt_GjR h hlt hτI
  have hc := Cut.hasDerivAt_cOf (B.a τ) (B.b τ) cθ s
  have hz1 := (jetOn_zJR h hlt hτI 2).2 1 (by norm_num) s hs
  have he := Cut.hasDerivAt_epsF s
  have hR := ((Rforc_contDiff B cθ τ).differentiable (by simp) s).hasDerivAt
  have H := (((hc.mul hz1).neg.sub (he.mul (((hG 2 (by norm_num) s hs).sub ((hG 1 (by norm_num) s hs).const_mul 5)).add
    ((hG 0 (by norm_num) s hs).const_mul 6)))).add hR)
  have hZ := zetaT_hasDerivAt_sR h hlt 0 hτI hs
  have ev : (fun s' => zetaT B τ' 0 (τ, s')) =ᶠ[𝓝 s] fun s' => -(cOf (B.a τ) (B.b τ) cθ s' * zJ B τ' τ 1 s')
      - epsF s' * (Gj B τ' τ 2 s' - 5 * Gj B τ' τ 1 s' + 6 * Gj B τ' τ 0 s') + Rforc B cθ τ s' :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun y hy => zetaT0_eqR h hsl hτ hy
  have := hZ.unique (H.congr_of_eventuallyEq ev)
  rw [this]
  simp only [Pi.add_apply, Pi.sub_apply]

/-- **The level-0 energy identity.** -/
theorem energy_id_0R (h : SAReg B τ') {cθ : ℝ}
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') :
    EAd B τ' 0 τ =
      (∫ s in lo..hi, (-(cOf (B.a τ) (B.b τ) cθ s * wA s) + cOf (B.a τ) (B.b τ) cθ s * Cut.om s * Cut.rem1 s
          + wA s * Cut.c1Of (B.b τ) cθ s) * zJ B τ' τ 0 s ^ 2)
      + ((∫ s in lo..hi, Div.CZ_0_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_0_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_0_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
      + (∫ s in lo..hi, wA s * (2 * zJ B τ' τ 0 s * Rforc B cθ τ s)) := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hz := jetOn_zJR h hlt hτI 5
  have ha := fun i => jetOn_aJR h hτI i 3
  set a := B.a τ; set b := B.b τ
  -- the integrand
  have hpt : ∀ s ∈ Ioo lo hi, wA s * (2 * zeta B τ' 0 (τ, s) * zetaT B τ' 0 (τ, s)) =
      -2 * wA s * zJ B τ' τ 0 s * (cOf a b cθ s * zJ B τ' τ 1 s)
      + (Div.T_0_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s)
        + Div.T_0_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s)
        + Div.T_0_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s))
      + wA s * (2 * zJ B τ' τ 0 s * Rforc B cθ τ s) := by
    intro s hs
    rw [zetaT0_eqR h hsl hτ hs]
    simp only [Div.T_0_0, Div.T_0_1, Div.T_0_2, XiJ, Gj, P, zJ]
    ring
  have e1 : EAd B τ' 0 τ = ∫ s in lo..hi, (-2 * wA s * zJ B τ' τ 0 s * (cOf a b cθ s * zJ B τ' τ 1 s)
      + (Div.T_0_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s)
        + Div.T_0_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s)
        + Div.T_0_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s))
      + wA s * (2 * zJ B τ' τ 0 s * Rforc B cθ τ s)) :=
    intervalIntegral.integral_congr_Ioo_of_le lohi' fun s hs => hpt s hs
  have hc0 := hz.1 0 (by norm_num); have hc1 := hz.1 1 (by norm_num)
  have hcw := continuous_wA.continuousOn (s := Icc lo hi)
  have hcc := (Cut.continuous_cOf a b cθ).continuousOn (s := Icc lo hi)
  have hcR := (Rforc_contDiff B cθ τ).continuous.continuousOn (s := Icc lo hi)
  have i1 : IntervalIntegrable (fun s => -2 * wA s * zJ B τ' τ 0 s * (cOf a b cθ s * zJ B τ' τ 1 s)) volume lo hi :=
    (((continuousOn_const.mul hcw).mul hc0).mul (hcc.mul hc1)).intervalIntegrable_of_Icc lohi'
  have i3 : IntervalIntegrable (fun s => wA s * (2 * zJ B τ' τ 0 s * Rforc B cθ τ s)) volume lo hi :=
    (hcw.mul ((continuousOn_const.mul hc0).mul hcR)).intervalIntegrable_of_Icc lohi'
  have t0 := Cut.tInt_0_0 (ha 0) hz; have t1 := Cut.tInt_0_1 (ha 1) hz; have t2 := Cut.tInt_0_2 (ha 2) hz
  rw [e1, intervalIntegral.integral_add (i1.add ((t0.add t1).add t2)) i3, intervalIntegral.integral_add i1
    ((t0.add t1).add t2), intervalIntegral.integral_add (t0.add t1) t2, intervalIntegral.integral_add t0 t1,
    Cut.transport_id_0 a b cθ hc0 hc1 (fun s hs => (hz.2 0 (by norm_num) s hs)),
    Cut.divCut_0_0 (ha 0) hz, Cut.divCut_0_1 (ha 1) hz, Cut.divCut_0_2 (ha 2) hz]

/-- **The level-1 energy identity.** -/
theorem energy_id_1R (h : SAReg B τ') {cθ : ℝ}
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') :
    EAd B τ' 1 τ =
      (∫ s in lo..hi, (-(cOf (B.a τ) (B.b τ) cθ s * wA s) + cOf (B.a τ) (B.b τ) cθ s * Cut.om s * Cut.rem1 s
          - wA s * Cut.c1Of (B.b τ) cθ s) * zJ B τ' τ 1 s ^ 2)
      + ((∫ s in lo..hi, Div.CZ_1_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_1_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_1_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
      + (∫ s in lo..hi, wA s * (2 * zJ B τ' τ 1 s * deriv (Rforc B cθ τ) s)) := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hz := jetOn_zJR h hlt hτI 5
  have ha := fun i => jetOn_aJR h hτI i 3
  set a := B.a τ; set b := B.b τ
  have hpt : ∀ s ∈ Ioo lo hi, wA s * (2 * zeta B τ' 1 (τ, s) * zetaT B τ' 1 (τ, s)) =
      -2 * wA s * zJ B τ' τ 1 s * (cOf a b cθ s * zJ B τ' τ 2 s + Cut.c1Of b cθ s * zJ B τ' τ 1 s)
      + (Div.T_1_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s)
        + Div.T_1_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s)
        + Div.T_1_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s))
      + wA s * (2 * zJ B τ' τ 1 s * deriv (Rforc B cθ τ) s) := by
    intro s hs
    rw [zetaT1_eqR h hsl hτ hs]
    simp only [Div.T_1_0, Div.T_1_1, Div.T_1_2, XiJ, Gj, P, zJ]
    ring
  have e1 : EAd B τ' 1 τ = ∫ s in lo..hi, (-2 * wA s * zJ B τ' τ 1 s * (cOf a b cθ s * zJ B τ' τ 2 s
        + Cut.c1Of b cθ s * zJ B τ' τ 1 s)
      + (Div.T_1_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s)
        + Div.T_1_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s)
        + Div.T_1_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s))
      + wA s * (2 * zJ B τ' τ 1 s * deriv (Rforc B cθ τ) s)) :=
    intervalIntegral.integral_congr_Ioo_of_le lohi' fun s hs => hpt s hs
  have hc1 := hz.1 1 (by norm_num); have hc2 := hz.1 2 (by norm_num)
  have hcw := continuous_wA.continuousOn (s := Icc lo hi)
  have hcc := (Cut.continuous_cOf a b cθ).continuousOn (s := Icc lo hi)
  have hcc' := (Cut.continuous_c1Of b cθ).continuousOn (s := Icc lo hi)
  have hcR := ((Rforc_contDiff B cθ τ).continuous_deriv (by simp)).continuousOn (s := Icc lo hi)
  have i1 : IntervalIntegrable (fun s => -2 * wA s * zJ B τ' τ 1 s * (cOf a b cθ s * zJ B τ' τ 2 s
      + Cut.c1Of b cθ s * zJ B τ' τ 1 s)) volume lo hi :=
    (((continuousOn_const.mul hcw).mul hc1).mul ((hcc.mul hc2).add (hcc'.mul hc1))).intervalIntegrable_of_Icc lohi'
  have i3 : IntervalIntegrable (fun s => wA s * (2 * zJ B τ' τ 1 s * deriv (Rforc B cθ τ) s)) volume lo hi :=
    (hcw.mul ((continuousOn_const.mul hc1).mul hcR)).intervalIntegrable_of_Icc lohi'
  have t0 := Cut.tInt_1_0 (ha 0) hz; have t1 := Cut.tInt_1_1 (ha 1) hz; have t2 := Cut.tInt_1_2 (ha 2) hz
  rw [e1, intervalIntegral.integral_add (i1.add ((t0.add t1).add t2)) i3, intervalIntegral.integral_add i1
    ((t0.add t1).add t2), intervalIntegral.integral_add (t0.add t1) t2, intervalIntegral.integral_add t0 t1,
    Cut.transport_id_1 a b cθ hc1 hc2 (fun s hs => (hz.2 1 (by norm_num) s hs)),
    Cut.divCut_1_0 (ha 0) hz, Cut.divCut_1_1 (ha 1) hz, Cut.divCut_1_2 (ha 2) hz]

/-! ### The true-reading forms (`SAHypT`) -/

variable {S : Shrinker} {D : SlowData} {N2 : Fin 3 → ℝ}

/-- `Vsl_smooth_Icc` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `Vsl_smooth_IccR`). -/
theorem Vsl_smooth_IccT (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (Vsl B τ) (Icc lo hi) :=
  Vsl_smooth_IccR h.toReg hτ

/-- `dq_smooth` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `dq_smoothR`). -/
theorem dq_smoothT (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (fun s => Coef.dqA (Usl B τ s) (Vsl B τ s)) (Icc lo hi) ∧
      ContDiffOn ℝ ∞ (fun s => Coef.dqB (Usl B τ s) (Vsl B τ s)) (Icc lo hi) :=
  dq_smoothR h.toReg hτ

/-- `A0W_smooth` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `A0W_smoothR`). -/
theorem A0W_smoothT (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (A0W B τ) (Icc lo hi) :=
  A0W_smoothR h.toReg hτ

/-- `A1W_smooth` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `A1W_smoothR`). -/
theorem A1W_smoothT (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (A1W B τ) (Icc lo hi) :=
  A1W_smoothR h.toReg hτ

/-- `A2W_smooth` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `A2W_smoothR`). -/
theorem A2W_smoothT (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (A2W B τ) (Icc lo hi) :=
  A2W_smoothR h.toReg hτ

/-- `AW_smooth` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `AW_smoothR`). -/
theorem AW_smoothT (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ∀ i : ℕ, ContDiffOn ℝ ∞ (AW B τ i) (Icc lo hi) :=
  AW_smoothR h.toReg hτ

/-- `jetOn_aJ` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `jetOn_aJR`). -/
theorem jetOn_aJT (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (i n : ℕ) :
    JetOn (aJ B τ i) n lo hi :=
  jetOn_aJR h.toReg hτ i n

/-- `jetOn_zJ` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `jetOn_zJR`). -/
theorem jetOn_zJT (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (n : ℕ) :
    JetOn (zJ B τ' τ) n lo hi :=
  jetOn_zJR h.toReg hlt hτ n

/-- `hasDerivAt_Gj` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `hasDerivAt_GjR`). -/
theorem hasDerivAt_GjT (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ∀ r < 3, ∀ s ∈ Ioo lo hi, HasDerivAt (Gj B τ' τ r) (Gj B τ' τ (r + 1) s) s :=
  hasDerivAt_GjR h.toReg hlt hτ

/-- `calG_jets` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `calG_jetsR`). -/
theorem calG_jetsT (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ∀ s ∈ Ioo lo hi, slopeG (Vsl B τ) s - slopeG (Usl B τ) s = Gj B τ' τ 0 s :=
  calG_jetsR h.toReg hlt hτ

/-- `zetaT0_eq` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `zetaT0_eqR`). -/
theorem zetaT0_eqT (h : SAHypT S D B τ' N2) {cθ : ℝ}
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi) :
    zetaT B τ' 0 (τ, s) = -(cOf (B.a τ) (B.b τ) cθ s * zJ B τ' τ 1 s)
      - epsF s * (Gj B τ' τ 2 s - 5 * Gj B τ' τ 1 s + 6 * Gj B τ' τ 0 s) + Rforc B cθ τ s :=
  zetaT0_eqR h.toReg hsl hτ hs

/-- `zetaT1_eq` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `zetaT1_eqR`). -/
theorem zetaT1_eqT (h : SAHypT S D B τ' N2) {cθ : ℝ}
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi) :
    zetaT B τ' 1 (τ, s) = -(Cut.c1Of (B.b τ) cθ s * zJ B τ' τ 1 s + cOf (B.a τ) (B.b τ) cθ s * zJ B τ' τ 2 s)
      - (-4 * epsF s * (Gj B τ' τ 2 s - 5 * Gj B τ' τ 1 s + 6 * Gj B τ' τ 0 s)
        + epsF s * (Gj B τ' τ 3 s - 5 * Gj B τ' τ 2 s + 6 * Gj B τ' τ 1 s))
      + deriv (Rforc B cθ τ) s :=
  zetaT1_eqR h.toReg hsl hτ hs

/-- `energy_id_0` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `energy_id_0R`). -/
theorem energy_id_0T (h : SAHypT S D B τ' N2) {cθ : ℝ}
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') :
    EAd B τ' 0 τ =
      (∫ s in lo..hi, (-(cOf (B.a τ) (B.b τ) cθ s * wA s) + cOf (B.a τ) (B.b τ) cθ s * Cut.om s * Cut.rem1 s
          + wA s * Cut.c1Of (B.b τ) cθ s) * zJ B τ' τ 0 s ^ 2)
      + ((∫ s in lo..hi, Div.CZ_0_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_0_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_0_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
      + (∫ s in lo..hi, wA s * (2 * zJ B τ' τ 0 s * Rforc B cθ τ s)) :=
  energy_id_0R h.toReg hsl hτ

/-- `energy_id_1` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `energy_id_1R`). -/
theorem energy_id_1T (h : SAHypT S D B τ' N2) {cθ : ℝ}
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') :
    EAd B τ' 1 τ =
      (∫ s in lo..hi, (-(cOf (B.a τ) (B.b τ) cθ s * wA s) + cOf (B.a τ) (B.b τ) cθ s * Cut.om s * Cut.rem1 s
          - wA s * Cut.c1Of (B.b τ) cθ s) * zJ B τ' τ 1 s ^ 2)
      + ((∫ s in lo..hi, Div.CZ_1_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_1_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_1_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
      + (∫ s in lo..hi, wA s * (2 * zJ B τ' τ 1 s * deriv (Rforc B cθ τ) s)) :=
  energy_id_1R h.toReg hsl hτ

set_option pp.parens true in
#check @energy_id_0T
set_option pp.parens true in
#check @energy_id_1T

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Vsl_smooth_IccR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vsl_smooth_IccR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.dq_smoothR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dq_smoothR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.A0W_smoothR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms A0W_smoothR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.A1W_smoothR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms A1W_smoothR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.A2W_smoothR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms A2W_smoothR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.AW_smoothR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AW_smoothR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.jetOn_aJR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jetOn_aJR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.jetOn_zJR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jetOn_zJR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.hasDerivAt_GjR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_GjR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.calG_jetsR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms calG_jetsR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.zetaT0_eqR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zetaT0_eqR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.zetaT1_eqR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zetaT1_eqR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.energy_id_0R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energy_id_0R
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.energy_id_1R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energy_id_1R
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Vsl_smooth_IccT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vsl_smooth_IccT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.dq_smoothT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dq_smoothT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.A0W_smoothT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms A0W_smoothT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.A1W_smoothT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms A1W_smoothT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.A2W_smoothT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms A2W_smoothT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.AW_smoothT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AW_smoothT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.jetOn_aJT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jetOn_aJT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.jetOn_zJT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jetOn_zJT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.hasDerivAt_GjT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_GjT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.calG_jetsT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms calG_jetsT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.zetaT0_eqT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zetaT0_eqT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.zetaT1_eqT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zetaT1_eqT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.energy_id_0T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energy_id_0T
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.energy_id_1T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energy_id_1T

end CWFlow.Hairclip.Step3.SA.D1
