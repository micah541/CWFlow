import CWFlow.Hairclip.U1P.U1CStatement
import CWFlow.Hairclip.Toolkit.WL2
import CWFlow.Hairclip.K5JoinCalc

/-!
# WP-19e: Theorem U-1 (c) without the `K^OR` part, proved

Records `writeup/lean_wp/WP19e/`. Text `v44/U1_regularity_v44.tex:186` ("On OR, `ψ̂₃, ĥ₂` are the smooth
extensions … `M_l`, `N_l`, `s₂` continuous (uniform continuity on the compact set) … `φ₂` a polynomial in
`N₃, N₄, s₂` … Agmon on an interval of length 3").

* `wSl_contDiffAt`: the slice `w(τ, ·)` is `C^∞` at every `|x| > 28` (chart `C^∞` on `W ⊇ [τ₁, τ′] × ℝ`,
  `SlowData5.psi3_contDiffAt_far`, `h2_contDiffAt_far`).
* `contOn_param`, `contOn_sSup`: parameter integrals and sups over `[c, d]` of functions continuous on the closed
  rectangle are continuous (clamping + Mathlib).
* `agmon_Icc`: for `f ∈ C¹` near `[c, d]`, `f(x)² ≤ (∫f²)/(d − c) + 2‖f‖‖f′‖` (min point + FTC + Cauchy–Schwarz).
* `U1c_holds : U1c_statement`.
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff Interval

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1

/-! ### Generic facts -/

/-- clamp to `[lo, hi]` -/
def clampU (lo hi s : ℝ) : ℝ := max lo (min s hi)

theorem clampU_mem {lo hi : ℝ} (h : lo ≤ hi) (s : ℝ) : clampU lo hi s ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem clampU_eq {lo hi s : ℝ} (hs : s ∈ Icc lo hi) : clampU lo hi s = s := by
  simp [clampU, hs.1, hs.2]

theorem continuous_clampU (lo hi : ℝ) : Continuous (clampU lo hi) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- Parameter integrals of functions continuous on the closed rectangle are continuous. -/
theorem contOn_param {F : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun τ => ∫ x in c..d, F (τ, x)) (Icc a b) := by
  set Fh : ℝ → ℝ → ℝ := fun τ x => F (clampU a b τ, clampU c d x) with hFh
  have hc : Continuous (fun q : ℝ × ℝ => Fh q.1 q.2) :=
    hF.comp_continuous (((continuous_clampU a b).comp continuous_fst).prodMk
      ((continuous_clampU c d).comp continuous_snd)) fun q => ⟨clampU_mem hab _, clampU_mem hcd _⟩
  have hc' : Continuous fun τ => ∫ x in c..d, Fh τ x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := Fh) hc c d
  refine hc'.continuousOn.congr fun τ hτ => ?_
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hcd] at hx
  simp only [hFh, clampU_eq hτ, clampU_eq hx]

/-- Sups over `[c, d]` of functions continuous on the closed rectangle are continuous. -/
theorem contOn_sSup {F : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun τ => sSup ((fun x => F (τ, x)) '' Icc c d)) (Icc a b) := by
  set Fh : ℝ → ℝ → ℝ := fun τ x => F (clampU a b τ, clampU c d x) with hFh
  have hc : Continuous (fun q : ℝ × ℝ => Fh q.1 q.2) :=
    hF.comp_continuous (((continuous_clampU a b).comp continuous_fst).prodMk
      ((continuous_clampU c d).comp continuous_snd)) fun q => ⟨clampU_mem hab _, clampU_mem hcd _⟩
  have hc' : Continuous fun τ => sSup (Fh τ '' Icc c d) := isCompact_Icc.continuous_sSup hc
  refine hc'.continuousOn.congr fun τ hτ => ?_
  congr 1
  refine image_congr fun x hx => ?_
  simp only [hFh, clampU_eq hτ, clampU_eq hx]

/-- **Agmon** on `[c, d]`: `f(x)² ≤ (∫f²)/(d − c) + 2(∫f²)^{1/2}(∫f′²)^{1/2}`. -/
theorem agmon_Icc {f f' : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hd : ∀ x ∈ Icc c d, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc c d)) :
    ∀ x ∈ Icc c d, f x ^ 2 ≤ (∫ y in c..d, f y ^ 2) / (d - c) +
      2 * √(∫ y in c..d, f y ^ 2) * √(∫ y in c..d, f' y ^ 2) := by
  intro x hx
  have hfc : ContinuousOn f (Icc c d) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hcd.le) (hfc.pow 2)
  set m := ∫ y in c..d, f y ^ 2 with hm
  -- the minimum is below the mean
  have hmean : f x0 ^ 2 ≤ m / (d - c) := by
    have h1 : ∫ _ in c..d, f x0 ^ 2 ≤ m :=
      intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
        ((hfc.pow 2).intervalIntegrable_of_Icc hcd.le) fun y hy => hmin hy
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    rw [le_div_iff₀ (by linarith)]; linarith
  -- FTC for `f²`
  set g : ℝ → ℝ := fun y => 2 * f y * f' y with hg
  have hgc : ContinuousOn g (Icc c d) := (continuousOn_const.mul hfc).mul hf'
  have hsub : uIcc x0 x ⊆ Icc c d := uIcc_subset_Icc hx0 hx
  have hftc : ∫ y in x0..x, g y = f x ^ 2 - f x0 ^ 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => f y ^ 2) (fun y hy => ?_)
      ((hgc.mono hsub).intervalIntegrable)
    exact ((hd y (hsub hy)).pow 2).congr_deriv (by simp only [hg]; norm_num)
  -- the integral over `[x0, x]` is at most `∫_c^d |g|`
  have hmono : ∀ a b : ℝ, c ≤ a → a ≤ b → b ≤ d → |∫ y in a..b, g y| ≤ ∫ y in c..d, |g y| :=
    fun a b hca hab hbd => (intervalIntegral.abs_integral_le_integral_abs hab).trans
      (intervalIntegral.integral_mono_interval hca hab hbd (ae_of_all _ fun y => abs_nonneg (g y))
        (hgc.abs.intervalIntegrable_of_Icc hcd.le))
  have habs : |∫ y in x0..x, g y| ≤ ∫ y in c..d, |g y| := by
    rcases le_total x0 x with h | h
    · exact hmono x0 x hx0.1 h hx.2
    · rw [intervalIntegral.integral_symm, abs_neg]; exact hmono x x0 hx.1 h hx0.2
  -- Cauchy–Schwarz
  have hcs : ∫ y in c..d, |g y| ≤ 2 * (√m * √(∫ y in c..d, f' y ^ 2)) := by
    have e : ∀ y, |g y| = 2 * (1 * |f y * f' y|) := fun y => by
      simp only [hg, one_mul]; rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul]
    have hcs0 := Toolkit.integral_W_abs_mul_le_of_ii (W := fun _ => (1 : ℝ)) (f := f) (g := f') hcd.le
      (fun _ _ => zero_le_one) (by simp only [one_mul]; exact (hfc.pow 2).intervalIntegrable_of_Icc hcd.le)
      (by simp only [one_mul]; exact (hf'.pow 2).intervalIntegrable_of_Icc hcd.le)
      (by simpa using ((hfc.mul hf').abs).intervalIntegrable_of_Icc hcd.le)
    have e1 : K6.wl2 (fun _ => (1 : ℝ)) c d f = √m := by simp [K6.wl2, hm]
    have e2 : K6.wl2 (fun _ => (1 : ℝ)) c d f' = √(∫ y in c..d, f' y ^ 2) := by simp [K6.wl2]
    rw [e1, e2] at hcs0
    linarith
  have : f x ^ 2 = f x0 ^ 2 + ∫ y in x0..x, g y := by rw [hftc]; ring
  rw [this]
  have := le_abs_self (∫ y in x0..x, g y)
  nlinarith

/-! ### The slice -/

variable {S : Shrinker} {D : SlowData5} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {Aa Ab Aβ : P4 → ℝ} {t lam xi α : ℝ → ℝ}
  {τ₁ τ' : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}

theorem wSl_contDiffAt (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) {τ x : ℝ}
    (hτ : τ ∈ Icc τ₁ τ') (hx : 28 < |x|) : ContDiffAt ℝ ∞ (wSl D.toSlowData α uC τ) x := by
  have hu : ContDiffAt ℝ ∞ (fun y => uC (τ, y)) x :=
    (hU.u_smooth.contDiffAt (hU.W_open.mem_nhds (hU.W_full ⟨hτ, mem_univ x⟩))).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  show ContDiffAt ℝ ∞ (fun y => uC (τ, y) - α τ * D.psi3 y - α τ ^ 2 * D.h2 y) x
  exact (hu.sub (contDiffAt_const.mul (D.psi3_contDiffAt_far hx))).sub
    (contDiffAt_const.mul (D.h2_contDiffAt_far hx))

theorem OR_far {x : ℝ} (hx : x ∈ Icc xOR0 xOR1) : 28 < |x| := by
  have : (57 : ℝ) ≤ x := by have := hx.1; norm_num [xOR0] at this; exact this
  rw [abs_of_pos (by linarith)]; linarith

theorem gj_contOn (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) (l : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => EIS.gj (wSl D.toSlowData α uC p.1) l p.2) (Icc τ₁ τ' ×ˢ Icc xOR0 xOR1) := by
  have hsub : Icc τ₁ τ' ×ˢ Icc xOR0 xOR1 ⊆ Icc τ₁ τ' ×ˢ Ioc 28 XS := by
    refine prod_mono subset_rfl fun x hx => ⟨?_, ?_⟩
    · have := hx.1; norm_num [xOR0] at this; linarith
    · have := hx.2; norm_num [xOR1, XS] at this ⊢; exact this
  exact (hU.w_far (l + 1)).mono hsub

/-- **Theorem U-1 (c) without `K^OR`, proved.** -/
theorem U1c_holds : U1c_statement := by
  intro S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC hlt hU
  have hOR : xOR0 ≤ xOR1 := by norm_num [xOR0, xOR1]
  have hORlt : xOR0 < xOR1 := by norm_num [xOR0, xOR1]
  have hM2 : ∀ l : ℕ, ContinuousOn (fun τ => ∫ x in xOR0..xOR1, EIS.gj (wSl D.toSlowData α uC τ) l x ^ 2)
      (Icc τ₁ τ') := fun l => contOn_param hlt.le hOR ((gj_contOn hU l).pow 2)
  have hN2 : ∀ l : ℕ, ContinuousOn
      (fun τ => ∫ x in xOR0..xOR1, wW x * EIS.gj (wSl D.toSlowData α uC τ) l x ^ 2) (Icc τ₁ τ') := fun l =>
    contOn_param hlt.le hOR ((K5.continuous_wW.comp_continuousOn continuousOn_snd).mul ((gj_contOn hU l).pow 2))
  have hM : ∀ l : ℕ, ContinuousOn (fun τ => MOR (wSl D.toSlowData α uC τ) l) (Icc τ₁ τ') := fun l =>
    Real.continuous_sqrt.comp_continuousOn (hM2 l)
  have hN : ∀ l : ℕ, ContinuousOn (fun τ => NOR (wSl D.toSlowData α uC τ) l) (Icc τ₁ τ') := fun l =>
    Real.continuous_sqrt.comp_continuousOn (hN2 l)
  have hs2 : ContinuousOn (fun τ => s2OR (wSl D.toSlowData α uC τ)) (Icc τ₁ τ') :=
    contOn_sSup (F := fun p : ℝ × ℝ => |EIS.gj (wSl D.toSlowData α uC p.1) 2 p.2|) hlt.le hOR
      (gj_contOn hU 2).abs
  have hphi : ∀ C : Phi2C, ContinuousOn (fun τ => phi2 C (wSl D.toSlowData α uC τ)) (Icc τ₁ τ') := fun C =>
    (continuousOn_const.mul (((continuousOn_const.mul (hN 3)).add (continuousOn_const.mul hs2)).pow 2)).add
      (continuousOn_const.mul (((hN 4).add (continuousOn_const.mul (hN 3))).pow 2))
  refine ⟨fun τ hτ x hx => (wSl_contDiffAt hU hτ (OR_far hx)).contDiffWithinAt, hM, hN, hs2, hphi,
    fun C h1 h2 τ => ?_, fun C => (hphi C).intervalIntegrable_of_Icc hlt.le, fun τ hτ => ?_⟩
  · have e1 : 0 ≤ 1 / (2 * C.lam1) + 1 / 2 := by positivity
    have e2 : 0 ≤ 1 / (2 * C.lam2) + 1 / 2 := by positivity
    exact add_nonneg (mul_nonneg e1 (sq_nonneg _)) (mul_nonneg e2 (sq_nonneg _))
  · -- Agmon
    set w := wSl D.toSlowData α uC τ with hw
    have hd : ∀ x ∈ Icc xOR0 xOR1, HasDerivAt (EIS.gj w 2) (EIS.gj w 3 x) x := fun x hx =>
      EI.hasDerivAt_iteratedDeriv_of_contDiffAt (n := 5) (m := 3)
        ((wSl_contDiffAt hU hτ (OR_far hx)).of_le (Lift.natCast_le_infty 5)) (by norm_num)
    have hc3 : ContinuousOn (EIS.gj w 3) (Icc xOR0 xOR1) := fun x hx =>
      (EI.continuousAt_iteratedDeriv_of_contDiffAt (n := 5) (m := 4)
        ((wSl_contDiffAt hU hτ (OR_far hx)).of_le (Lift.natCast_le_infty 5)) (by norm_num)).continuousWithinAt
    have hag := agmon_Icc hORlt hd hc3
    have hlen : xOR1 - xOR0 = 3 := xOR_length
    set B := (∫ y in xOR0..xOR1, EIS.gj w 2 y ^ 2) / (xOR1 - xOR0) +
      2 * √(∫ y in xOR0..xOR1, EIS.gj w 2 y ^ 2) * √(∫ y in xOR0..xOR1, EIS.gj w 3 y ^ 2) with hB
    have hB0 : 0 ≤ B := le_trans (sq_nonneg _) (hag xOR0 ⟨le_rfl, hOR⟩)
    have hne : ((fun x => |EIS.gj w 2 x|) '' Icc xOR0 xOR1).Nonempty := (nonempty_Icc.2 hOR).image _
    have hle : ∀ y ∈ (fun x => |EIS.gj w 2 x|) '' Icc xOR0 xOR1, y ≤ √B := by
      rintro _ ⟨x, hx, rfl⟩
      show |EIS.gj w 2 x| ≤ √B
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
      exact Real.sqrt_le_sqrt (hag x hx)
    have hs_le : s2OR w ≤ √B := csSup_le hne hle
    have hs_ge : 0 ≤ s2OR w :=
      le_trans (abs_nonneg _) (le_csSup ⟨√B, hle⟩ ⟨xOR0, ⟨le_rfl, hOR⟩, rfl⟩)
    have hsq : s2OR w ^ 2 ≤ B := by
      have := pow_le_pow_left₀ hs_ge hs_le 2
      rwa [Real.sq_sqrt hB0] at this
    have hM2e : MOR w 2 ^ 2 = ∫ y in xOR0..xOR1, EIS.gj w 2 y ^ 2 :=
      Real.sq_sqrt (intervalIntegral.integral_nonneg hOR fun _ _ => sq_nonneg _)
    rw [hM2e]
    rw [hB, hlen] at hsq
    exact hsq

/-- info: 'CWFlow.Hairclip.U1P.agmon_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms agmon_Icc

/-- info: 'CWFlow.Hairclip.U1P.U1c_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms U1c_holds

end CWFlow.Hairclip.U1P
