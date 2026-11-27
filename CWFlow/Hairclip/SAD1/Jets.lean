import CWFlow.Hairclip.SAProof.ThmAB
import CWFlow.Hairclip.LemmaO.Partials
import CWFlow.Hairclip.LemmaO.CutoffEnergy

/-!
# WP-23a unit U1: jets of the slope variable of (A) on the closed rectangle

Design `writeup/lean_wp/WP23a_DESIGN/DESIGN_D1.md` §2.1, §4 (F-1 resolved by a lemma from (P1), no statement
amendment). Text `SA:` = `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`, `SA:55–61` (weights, energies), `SA:203`
((P1)), `SA:312` (the datum).

From `SAHyp.smooth` and `SAHyp.alpha_smooth` (the standing smoothness (P1)), the slope variable
`F(τ, s) = v_A(τ, e^s) = f(τ, e^s) − U(α(τ), e^s)` is `C^∞` on the closed rectangle
`R = [τ₁, τ′] × [ln 14, ln 700]` (`Fv_smooth`). Its jets are taken from the Fréchet derivative within `R`
(`LemmaO.Partials`, after the time shift `t = τ − τ₁`):

* `zeta B τ' k (τ, s)` = `∂_s^k v_A` and `zetaT B τ' k (τ, s)` = `∂_τ ∂_s^k v_A`, continuous on `R`
  (`zeta_continuousOn`, `zetaT_continuousOn`; these need `τ₁ < τ′`);
* `zeta_eq`: `sDer k (v_A τ) s = zeta k (τ, s)` for `τ ∈ [τ₁, τ′]` and **interior** `s ∈ (ln 14, ln 700)`.
  At `s = ln 14, ln 700` the two-sided `sDer` is a junk value (the ray graph is a derivative within
  `[14, Ymax]`; `SA/Hyp.lean` module doc), so every integral is transferred with `integral_congr_Ioo_of_le`;
* `zeta_hasDerivAt_s`, `zeta_hasDerivAt_t`, and the commutation `zetaT_eq_pdx_pdt` (mixed partials).

Energies (finding F-1 of `WP23a/WP23a_REPORT.md`):

* `EA_continuousOn`: `E^A_j` is continuous on the closed `[τ₁, τ′]` (F-1 (i));
* `EA_hasDerivAt`: `d/dτ E^A_j = ∫ ω η_A² · 2 z_j ∂_τ z_j` on `(τ₁, τ′)`, with a derivative continuous on `[τ₁, τ′]`;
* `XA_continuousOn`: the dissipation integral `X_j` is continuous on `[τ₁, τ′]`;
* `EA_datum_split`: `E^A_j(τ₁) ≤ shell(14, 60) + shell(60, 700)` (F-1 (ii)), from integrability at one time;
* `core_reg`: the two (P1) facts of Theorem (c) (F-2): `C²` in `s` on `(ln 14, ln 700)` and
  `∫_{ln 28}^{ln 60} ω z_j² ≤ E^A_j`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1

open LemmaO (rect pdx pdt)

/-! ### Generic tools -/

theorem log14_lt_log700 : Real.log 14 < Real.log 700 := Real.log_lt_log (by norm_num) (by norm_num)

/-- A parametric interval integral of a function continuous on a closed rectangle is continuous. -/
theorem continuousOn_paramIntegral {F : ℝ × ℝ → ℝ} {t0 t1 a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc t0 t1 ×ˢ Icc a b)) :
    ContinuousOn (fun t => ∫ x in a..b, F (t, x)) (Icc t0 t1) := by
  rcases lt_or_ge t1 t0 with h | h
  · rw [Icc_eq_empty (not_le.2 h)]; exact continuousOn_empty _
  set G : ℝ × ℝ → ℝ := fun q => F (max t0 (min q.1 t1), max a (min q.2 b))
  have hG : Continuous G := by
    refine hF.comp_continuous (by fun_prop) fun q => ?_
    exact ⟨⟨le_max_left _ _, max_le h (min_le_right _ _)⟩, ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩⟩
  have hc : Continuous fun t => ∫ x in a..b, G (t, x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun t x => G (t, x))
      (by show Continuous fun q : ℝ × ℝ => G (q.1, q.2); exact hG) a b
  refine hc.continuousOn.congr fun t ht => ?_
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  simp only [G, min_eq_left ht.2, max_eq_right ht.1, min_eq_left hx.2, max_eq_right hx.1]

/-- The weight `ω η_A² = (28/y) η_A(y)²` at `y = e^s` (the weight of `energyA`, `SA:61`). -/
def wA (s : ℝ) : ℝ := 28 / Real.exp s * etaA (Real.exp s) ^ 2

theorem continuous_etaA_exp : Continuous fun s => etaA (Real.exp s) := by
  have hs := LemmaO.contDiff_sstep.continuous
  have h1 : Continuous fun s : ℝ => Real.log (Real.exp s / 14) :=
    (Real.continuous_exp.div_const 14).log fun s => by positivity
  have h2 : Continuous fun s : ℝ => Real.log (Real.exp s / 350) :=
    (Real.continuous_exp.div_const 350).log fun s => by positivity
  unfold etaA etaIn etaOut
  exact (hs.comp (h1.div_const _)).mul (continuous_const.sub (hs.comp (h2.div_const _)))

theorem continuous_wA : Continuous wA := by
  unfold wA
  exact (continuous_const.div Real.continuous_exp fun s => (Real.exp_pos s).ne').mul
    (continuous_etaA_exp.pow 2)

theorem continuous_omega : Continuous fun s : ℝ => 28 / Real.exp s :=
  continuous_const.div Real.continuous_exp fun s => (Real.exp_pos s).ne'

theorem continuous_epsOm : Continuous epsOm := by
  unfold epsOm
  exact (Real.continuous_exp.comp (by fun_prop)).mul continuous_omega

/-! ### The slope variable on the rectangle -/

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- `F(τ, s) = v_A(τ, e^s)` (`SA:65`). -/
def Fv (B : BSData) (q : ℝ × ℝ) : ℝ := B.vA q.1 (Real.exp q.2)

theorem Fv_eq (B : BSData) (q : ℝ × ℝ) :
    Fv B q = B.f q.1 (Real.exp q.2) - cU * B.alpha q.1 * Real.exp (q.2 * pExp) := by
  simp only [Fv, BSData.vA, Uprof, ← Real.exp_mul]

/-- The closed rectangle `[τ₁, τ′] × [ln 14, ln 700]` of (P1). -/
def RA (B : BSData) (τ' : ℝ) : Set (ℝ × ℝ) := Icc B.τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 700)

/-- **(P1) for the variable of (A).** -/
theorem Fv_smooth (h : SAHyp S D B τ' N2) : ContDiffOn ℝ ∞ (Fv B) (RA B τ') := by
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.alpha q.1) (RA B τ') :=
    h.alpha_smooth.comp contDiff_fst.contDiffOn fun q hq => hq.1
  have h3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Real.exp (q.2 * pExp)) (RA B τ') :=
    (Real.contDiff_exp.comp (contDiff_snd.mul contDiff_const)).contDiffOn
  exact (h.smooth.sub ((contDiffOn_const.mul h2).mul h3)).congr fun q _ => Fv_eq B q

/-- The time-shifted variable on `LemmaO.rect (τ′ − τ₁) (ln 14) (ln 700)`. -/
def Gs (B : BSData) (q : ℝ × ℝ) : ℝ := Fv B (B.τ₁ + q.1, q.2)

/-- Abbreviation for the shifted rectangle. -/
abbrev RS (B : BSData) (τ' : ℝ) : Set (ℝ × ℝ) := rect (τ' - B.τ₁) (Real.log 14) (Real.log 700)

theorem Gs_smooth (h : SAHyp S D B τ' N2) : ContDiffOn ℝ ∞ (Gs B) (RS B τ') := by
  refine (Fv_smooth h).comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => (B.τ₁ + q.1, q.2)).contDiffOn ?_
  intro q hq
  exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩

theorem shift_mem {τ s : ℝ} (hq : (τ, s) ∈ RA B τ') : (τ - B.τ₁, s) ∈ RS B τ' :=
  ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩

/-! ### The jets -/

/-- `ζ_k(τ, s) = ∂_s^k v_A` within the rectangle. -/
def zeta (B : BSData) (τ' : ℝ) (k : ℕ) (q : ℝ × ℝ) : ℝ :=
  (pdx (τ' - B.τ₁) (Real.log 14) (Real.log 700))^[k] (Gs B) (q.1 - B.τ₁, q.2)

/-- `∂_τ ζ_k` within the rectangle. -/
def zetaT (B : BSData) (τ' : ℝ) (k : ℕ) (q : ℝ × ℝ) : ℝ :=
  pdt (τ' - B.τ₁) (Real.log 14) (Real.log 700)
    ((pdx (τ' - B.τ₁) (Real.log 14) (Real.log 700))^[k] (Gs B)) (q.1 - B.τ₁, q.2)

theorem shift_continuous : Continuous fun q : ℝ × ℝ => (q.1 - B.τ₁, q.2) := by fun_prop

theorem zeta_continuousOn (h : SAHyp S D B τ' N2) (hlt : B.τ₁ < τ') (k : ℕ) :
    ContinuousOn (zeta B τ' k) (RA B τ') :=
  (LemmaO.contDiffOn_pdx_iterate (Gs_smooth h) (by linarith) log14_lt_log700 k).continuousOn.comp
    shift_continuous.continuousOn fun q hq => shift_mem (τ := q.1) (s := q.2) hq

theorem zetaT_continuousOn (h : SAHyp S D B τ' N2) (hlt : B.τ₁ < τ') (k : ℕ) :
    ContinuousOn (zetaT B τ' k) (RA B τ') :=
  (LemmaO.contDiffOn_pdt (LemmaO.contDiffOn_pdx_iterate (Gs_smooth h) (by linarith) log14_lt_log700 k)
    (by linarith) log14_lt_log700).continuousOn.comp shift_continuous.continuousOn
    fun q hq => shift_mem (τ := q.1) (s := q.2) hq

/-- The slice `s ↦ v_A(τ, e^s)` is `C^∞` on `[ln 14, ln 700]`. -/
theorem slice_smooth (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (fun s => B.vA τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) := by
  have := (Fv_smooth h).comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => ((τ, s) : ℝ × ℝ)).contDiffOn
    (s := Icc (Real.log 14) (Real.log 700)) fun s hs => ⟨hτ, hs⟩
  exact this

/-- At interior `s`, `sDer` is the derivative within `[ln 14, ln 700]` of the slice. -/
theorem sDer_eq_within (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (Real.log 14) (Real.log 700)) :
    sDer k (B.vA τ) s =
      iteratedDerivWithin k (fun s => B.vA τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) s := by
  have hc : ContDiffAt ℝ k (fun s => B.vA τ (Real.exp s)) s :=
    ((slice_smooth h hτ).contDiffAt (Icc_mem_nhds hs.1 hs.2)).of_le (by exact_mod_cast le_top)
  exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc log14_lt_log700) hc
    (Ioo_subset_Icc_self hs)).symm

/-- **`sDer = ζ` at interior points.** -/
theorem zeta_eq (h : SAHyp S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (Real.log 14) (Real.log 700)) : sDer k (B.vA τ) s = zeta B τ' k (τ, s) := by
  rw [sDer_eq_within h hτ k hs]
  have hτ' : τ - B.τ₁ ∈ Icc 0 (τ' - B.τ₁) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have e : (fun s => B.vA τ (Real.exp s)) = fun y => Gs B (τ - B.τ₁, y) := by
    funext y; simp only [Gs, Fv, add_sub_cancel]
  rw [e]
  exact LemmaO.iteratedDerivWithin_eq_pdx_iterate (Gs_smooth h) (by linarith) log14_lt_log700 hτ' k s
    (Ioo_subset_Icc_self hs)

/-- The slice jets within `[ln 14, ln 700]` are continuous there (one fixed time; no `τ₁ < τ′` needed). -/
theorem within_continuousOn (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (k : ℕ) :
    ContinuousOn (iteratedDerivWithin k (fun s => B.vA τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)))
      (Icc (Real.log 14) (Real.log 700)) :=
  (slice_smooth h hτ).continuousOn_iteratedDerivWithin (by exact_mod_cast le_top)
    (uniqueDiffOn_Icc log14_lt_log700)

/-- `∂_s ζ_k = ζ_{k+1}` at interior `s`. -/
theorem zeta_hasDerivAt_s (h : SAHyp S D B τ' N2) (hlt : B.τ₁ < τ') (k : ℕ) {τ s : ℝ}
    (hτ : τ ∈ Icc B.τ₁ τ') (hs : s ∈ Ioo (Real.log 14) (Real.log 700)) :
    HasDerivAt (fun s' => zeta B τ' k (τ, s')) (zeta B τ' (k + 1) (τ, s)) s := by
  have hu := LemmaO.contDiffOn_pdx_iterate (Gs_smooth h) (by linarith) log14_lt_log700 k
  have hq : (τ - B.τ₁, s) ∈ RS B τ' := shift_mem ⟨hτ, Ioo_subset_Icc_self hs⟩
  have := (LemmaO.hasDerivWithinAt_pdx hu hq).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  simpa only [zeta, Function.iterate_succ_apply'] using this

/-- `∂_τ ζ_k = ζτ_k` at interior times (every `s` of the closed interval). -/
theorem zeta_hasDerivAt_t (h : SAHyp S D B τ' N2) (k : ℕ) {τ s : ℝ}
    (hτ : τ ∈ Ioo B.τ₁ τ') (hs : s ∈ Icc (Real.log 14) (Real.log 700)) :
    HasDerivAt (fun σ => zeta B τ' k (σ, s)) (zetaT B τ' k (τ, s)) τ := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hu := LemmaO.contDiffOn_pdx_iterate (Gs_smooth h) (by linarith) log14_lt_log700 k
  have ht : τ - B.τ₁ ∈ Ioo 0 (τ' - B.τ₁) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  exact (LemmaO.hasDerivAt_pdt hu ht hs).comp_sub_const τ B.τ₁

/-- Mixed partials commute `k` times on the rectangle: `∂_τ ∂_s^k G = ∂_s^k ∂_τ G`. -/
theorem pdt_pdx_iterate {T a b : ℝ} {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u (rect T a b)) (hT : 0 < T)
    (hab : a < b) (k : ℕ) : ∀ q ∈ rect T a b, pdt T a b ((pdx T a b)^[k] u) q = (pdx T a b)^[k] (pdt T a b u) q := by
  induction k with
  | zero => intro q _; rfl
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [LemmaO.pdt_pdx (LemmaO.contDiffOn_pdx_iterate hu hT hab k) hT hab hq]
    exact LemmaO.pdx_congr (fun q' hq' => ih q' hq') hq

/-- `ζτ_k` is the `k`-th within-`s` jet of `ζτ_0 = ∂_τ v_A` (so `∂_τ z_k = ∂_s^k u_τ`). -/
theorem zetaT_eq_pdx_pdt (h : SAHyp S D B τ' N2) (hlt : B.τ₁ < τ') (k : ℕ) {q : ℝ × ℝ} (hq : q ∈ RA B τ') :
    zetaT B τ' k q =
      (pdx (τ' - B.τ₁) (Real.log 14) (Real.log 700))^[k]
        (pdt (τ' - B.τ₁) (Real.log 14) (Real.log 700) (Gs B)) (q.1 - B.τ₁, q.2) :=
  pdt_pdx_iterate (Gs_smooth h) (by linarith) log14_lt_log700 k _ (shift_mem (τ := q.1) (s := q.2) hq)

/-- `∂_s ζτ_k = ζτ_{k+1}` at interior `s`. -/
theorem zetaT_hasDerivAt_s (h : SAHyp S D B τ' N2) (hlt : B.τ₁ < τ') (k : ℕ) {τ s : ℝ}
    (hτ : τ ∈ Icc B.τ₁ τ') (hs : s ∈ Ioo (Real.log 14) (Real.log 700)) :
    HasDerivAt (fun s' => zetaT B τ' k (τ, s')) (zetaT B τ' (k + 1) (τ, s)) s := by
  have hT : 0 < τ' - B.τ₁ := by linarith
  have hv := LemmaO.contDiffOn_pdx_iterate (LemmaO.contDiffOn_pdt (Gs_smooth h) hT log14_lt_log700) hT
    log14_lt_log700 k
  have hq : (τ - B.τ₁, s) ∈ RS B τ' := shift_mem ⟨hτ, Ioo_subset_Icc_self hs⟩
  have hd := (LemmaO.hasDerivWithinAt_pdx hv hq).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  rw [← Function.iterate_succ_apply' (pdx _ _ _)] at hd
  rw [zetaT_eq_pdx_pdt h hlt (k + 1) (q := (τ, s)) ⟨hτ, Ioo_subset_Icc_self hs⟩]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
  exact zetaT_eq_pdx_pdt h hlt k (q := (τ, s')) ⟨hτ, Ioo_subset_Icc_self hs'⟩

/-- `ζτ_0` is `∂_τ v_A` at interior `(τ, s)`. -/
theorem vA_hasDerivAt_t (h : SAHyp S D B τ' N2) {τ s : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ')
    (hs : s ∈ Ioo (Real.log 14) (Real.log 700)) :
    HasDerivAt (fun σ => B.vA σ (Real.exp s)) (zetaT B τ' 0 (τ, s)) τ := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  refine (zeta_hasDerivAt_t h 0 hτ (Ioo_subset_Icc_self hs)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with σ hσ
  have := zeta_eq h hlt ⟨hσ.1.le, hσ.2.le⟩ 0 hs
  simpa using this

/-! ### The energies (F-1, F-2) -/

/-- `E^A_j` through the jets. -/
theorem EA_eq_zeta (h : SAHyp S D B τ' N2) (hlt : B.τ₁ < τ') (j : Fin 3) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    EA B j τ = ∫ s in Real.log 14..Real.log 700, wA s * zeta B τ' j (τ, s) ^ 2 := by
  unfold EA energyA
  refine intervalIntegral.integral_congr_Ioo_of_le log14_lt_log700.le fun s hs => ?_
  simp only [wA, zeta_eq h hlt hτ j hs]

/-- **F-1 (i): `E^A_j` is continuous on the closed interval `[τ₁, τ′]`.** -/
theorem EA_continuousOn (h : SAHyp S D B τ' N2) (j : Fin 3) : ContinuousOn (EA B j) (Icc B.τ₁ τ') := by
  rcases h.le.lt_or_eq with hlt | heq
  · have hc : ContinuousOn (fun τ => ∫ s in Real.log 14..Real.log 700, wA s * zeta B τ' j (τ, s) ^ 2)
        (Icc B.τ₁ τ') :=
      continuousOn_paramIntegral (F := fun q => wA q.2 * zeta B τ' j q ^ 2) log14_lt_log700.le
        ((continuous_wA.comp continuous_snd).continuousOn.mul ((zeta_continuousOn h hlt j).pow 2))
    exact hc.congr fun τ hτ => EA_eq_zeta h hlt j hτ
  · rw [← heq, Icc_self]; exact continuousOn_singleton _ _

/-- The derivative of `E^A_j`: `∫ ω η_A² · 2 ζ_j ∂_τ ζ_j`. -/
def EAd (B : BSData) (τ' : ℝ) (j : Fin 3) (τ : ℝ) : ℝ :=
  ∫ s in Real.log 14..Real.log 700, wA s * (2 * zeta B τ' j (τ, s) * zetaT B τ' j (τ, s))

/-- **`d/dτ E^A_j = EAd`** on `(τ₁, τ′)` (differentiation under the integral; `LemmaO.cutoffEnergy_hasDerivAt`). -/
theorem EA_hasDerivAt (h : SAHyp S D B τ' N2) (j : Fin 3) {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') :
    HasDerivAt (EA B j) (EAd B τ' j τ) τ := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hT : 0 < τ' - B.τ₁ := by linarith
  set u := (pdx (τ' - B.τ₁) (Real.log 14) (Real.log 700))^[(j : ℕ)] (Gs B)
  have hu := LemmaO.contDiffOn_pdx_iterate (Gs_smooth h) hT log14_lt_log700 j
  have hv := LemmaO.contDiffOn_pdt hu hT log14_lt_log700
  have ht : τ - B.τ₁ ∈ Ioo 0 (τ' - B.τ₁) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have key := LemmaO.cutoffEnergy_hasDerivAt (u := u) (v := pdt _ _ _ u) (φ := wA) log14_lt_log700.le
    continuous_wA.continuousOn hu.continuousOn hv.continuousOn
    (fun s hs x hx => LemmaO.hasDerivAt_pdt hu hs hx) ht
  have key2 := key.comp_sub_const τ B.τ₁
  refine key2.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with σ hσ
  exact EA_eq_zeta h hlt j ⟨hσ.1.le, hσ.2.le⟩

/-- The derivative `EAd` is continuous on `[τ₁, τ′]`, hence integrable. -/
theorem EAd_continuousOn (h : SAHyp S D B τ' N2) (hlt : B.τ₁ < τ') (j : Fin 3) :
    ContinuousOn (EAd B τ' j) (Icc B.τ₁ τ') :=
  continuousOn_paramIntegral (F := fun q => wA q.2 * (2 * zeta B τ' j q * zetaT B τ' j q))
    log14_lt_log700.le ((continuous_wA.comp continuous_snd).continuousOn.mul
      ((continuousOn_const.mul (zeta_continuousOn h hlt j)).mul (zetaT_continuousOn h hlt j)))

theorem EAd_intervalIntegrable (h : SAHyp S D B τ' N2) (j : Fin 3) :
    IntervalIntegrable (EAd B τ' j) volume B.τ₁ τ' := by
  rcases h.le.lt_or_eq with hlt | heq
  · exact (EAd_continuousOn h hlt j).intervalIntegrable_of_Icc h.le
  · rw [← heq]

/-- `X_j` is continuous on `[τ₁, τ′]` (`[ln 28, ln 350]` lies inside the open `s`-interval). -/
theorem XA_continuousOn (h : SAHyp S D B τ' N2) (j : Fin 3) : ContinuousOn (XA B j) (Icc B.τ₁ τ') := by
  rcases h.le.lt_or_eq with hlt | heq
  · have h28 : Real.log 28 ≤ Real.log 350 := Real.log_le_log (by norm_num) (by norm_num)
    have hsub : Icc (Real.log 28) (Real.log 350) ⊆ Ioo (Real.log 14) (Real.log 700) := fun s hs =>
      ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1,
        lt_of_le_of_lt hs.2 (Real.log_lt_log (by norm_num) (by norm_num))⟩
    have hc : ContinuousOn (fun τ => ∫ s in Real.log 28..Real.log 350, epsOm s * zeta B τ' (j + 2) (τ, s) ^ 2)
        (Icc B.τ₁ τ') :=
      continuousOn_paramIntegral (F := fun q => epsOm q.2 * zeta B τ' (j + 2) q ^ 2) h28
        ((continuous_epsOm.comp continuous_snd).continuousOn.mul
          (((zeta_continuousOn h hlt (j + 2)).mono fun q hq => ⟨hq.1, Ioo_subset_Icc_self (hsub hq.2)⟩).pow 2))
    refine hc.congr fun τ hτ => ?_
    unfold XA Xd
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h28] at hs
    simp only [zeta_eq h hlt hτ (j + 2) (hsub hs)]
  · rw [← heq, Icc_self]; exact continuousOn_singleton _ _

theorem XA_intervalIntegrable (h : SAHyp S D B τ' N2) (j : Fin 3) :
    IntervalIntegrable (XA B j) volume B.τ₁ τ' :=
  (XA_continuousOn h j).intervalIntegrable_of_Icc h.le

/-- At one time `τ ∈ [τ₁, τ′]`, `w · (z^A_k)²` is integrable on every `[a′, b′] ⊆ [ln 14, ln 700]` for a weight `w`
continuous there (the integrability of F-1 (ii)). -/
theorem weighted_intervalIntegrable (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (k : ℕ)
    {w : ℝ → ℝ} (hw : Continuous w) {a' b' : ℝ} (hab : a' ≤ b') (ha : Real.log 14 ≤ a')
    (hb : b' ≤ Real.log 700) :
    IntervalIntegrable (fun s => w s * sDer k (B.vA τ) s ^ 2) volume a' b' := by
  set g := iteratedDerivWithin k (fun s => B.vA τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700))
  have hsub : Icc a' b' ⊆ Icc (Real.log 14) (Real.log 700) := Icc_subset_Icc ha hb
  have hi : IntervalIntegrable (fun s => w s * g s ^ 2) volume a' b' :=
    (hw.continuousOn.mul (((within_continuousOn h hτ k).mono hsub).pow 2)).intervalIntegrable_of_Icc hab
  refine hi.congr_uIoo fun s hs => ?_
  rw [uIoo_of_le hab] at hs
  have hs' : s ∈ Ioo (Real.log 14) (Real.log 700) := ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩
  simp only [g, sDer_eq_within h hτ k hs']

/-- **F-1 (ii): the datum split** `E^A_j(τ) ≤ shell(14, 60) + shell(60, 700)` (`SA:312`, `η_A ≤ 1`). -/
theorem EA_datum_split (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (j : Fin 3) :
    EA B j τ ≤ shellE (B.vA τ) j 14 60 + shellE (B.vA τ) j 60 700 := by
  have h14 : Real.log 14 ≤ Real.log 60 := Real.log_le_log (by norm_num) (by norm_num)
  have h60 : Real.log 60 ≤ Real.log 700 := Real.log_le_log (by norm_num) (by norm_num)
  have hab := log14_lt_log700.le
  have i1 := weighted_intervalIntegrable h hτ j continuous_omega h14 le_rfl h60
  have i2 := weighted_intervalIntegrable h hτ j continuous_omega h60 h14 le_rfl
  have i3 := weighted_intervalIntegrable h hτ j continuous_omega hab le_rfl le_rfl
  have i4 := weighted_intervalIntegrable h hτ j continuous_wA hab le_rfl le_rfl
  unfold shellE
  rw [intervalIntegral.integral_add_adjacent_intervals i1 i2]
  unfold EA energyA
  refine intervalIntegral.integral_mono_on hab (by simpa only [wA] using i4) i3 fun s _ => ?_
  have h0 : 0 ≤ 28 / Real.exp s * sDer j (B.vA τ) s ^ 2 :=
    mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos s).le) (sq_nonneg _)
  have he : etaA (Real.exp s) ^ 2 ≤ 1 := by
    have := etaA_le_one (Real.exp s); have := etaA_nonneg (Real.exp s); nlinarith
  calc 28 / Real.exp s * etaA (Real.exp s) ^ 2 * sDer j (B.vA τ) s ^ 2
      = etaA (Real.exp s) ^ 2 * (28 / Real.exp s * sDer j (B.vA τ) s ^ 2) := by ring
    _ ≤ 1 * (28 / Real.exp s * sDer j (B.vA τ) s ^ 2) := mul_le_mul_of_nonneg_right he h0
    _ = _ := one_mul _

/-- **F-2, regularity part:** the slice is `C²` on the open `s`-interval. -/
theorem core_contDiffOn (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ 2 (fun s => B.vA τ (Real.exp s)) (Ioo (Real.log 14) (Real.log 700)) :=
  ((slice_smooth h hτ).mono Ioo_subset_Icc_self).of_le (WithTop.coe_le_coe.2 le_top)

/-- **F-2, energy part:** `∫_{ln 28}^{ln 60} ω z_j² ≤ E^A_j` (`η_A = 1` on `[28, 60]`). -/
theorem core_energy_le (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (j : Fin 3) :
    (∫ s in Real.log 28..Real.log 60, 28 / Real.exp s * sDer j (B.vA τ) s ^ 2) ≤ EA B j τ := by
  have h1 : Real.log 14 ≤ Real.log 28 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log 28 ≤ Real.log 60 := Real.log_le_log (by norm_num) (by norm_num)
  have h3 : Real.log 60 ≤ Real.log 700 := Real.log_le_log (by norm_num) (by norm_num)
  have hab := log14_lt_log700.le
  have e : (∫ s in Real.log 28..Real.log 60, 28 / Real.exp s * sDer j (B.vA τ) s ^ 2) =
      ∫ s in Real.log 28..Real.log 60, wA s * sDer j (B.vA τ) s ^ 2 := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h2] at hs
    have hy : Real.exp s ∈ Icc (28 : ℝ) 350 := by
      constructor
      · calc (28 : ℝ) = Real.exp (Real.log 28) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp s := Real.exp_le_exp.2 hs.1
      · calc Real.exp s ≤ Real.exp (Real.log 60) := Real.exp_le_exp.2 hs.2
          _ = 60 := Real.exp_log (by norm_num)
          _ ≤ 350 := by norm_num
    simp only [wA, etaA_of_mem hy, one_pow, mul_one]
  rw [e]
  unfold EA energyA
  have hi := weighted_intervalIntegrable h hτ j continuous_wA hab le_rfl le_rfl
  refine intervalIntegral.integral_mono_interval h1 h2 h3 ?_ (by simpa only [wA] using hi)
  refine Filter.Eventually.of_forall fun s => ?_
  simp only [Pi.zero_apply, wA]
  exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos s).le) (sq_nonneg _)) (sq_nonneg _)

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.EA_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EA_continuousOn
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.EA_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EA_hasDerivAt
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.EA_datum_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EA_datum_split
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.core_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms core_energy_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.zetaT_hasDerivAt_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zetaT_hasDerivAt_s
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.vA_hasDerivAt_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vA_hasDerivAt_t

end CWFlow.Hairclip.Step3.SA.D1
