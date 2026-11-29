import CWFlow.Hairclip.SAD1.PW1Coef
import CWFlow.Hairclip.SAD1.NumD1L2

/-!
# D1_L2 (fork B): the level-2 coefficient jets `A_i‴` and the level-2 coefficient bounds

Records `writeup/lean_wp/D1_L2/` (`LOG_B.md`, pre-check `tools/b_base.py` → `out/b_consts.json`). New file.

The third `s`-derivatives of the coefficients of (A) at interior points (chain `weights_exact.build_At_sym`, `r = 3`):

* `A₂‴ = 𝔞‴V₁³ + 3𝔞″V₁V₂ + 𝔞′V₃`;
* `A₁‴ = −A₂‴ + (𝔟‴V₁³ + 3𝔟″V₁V₂ + 𝔟′V₃)(V₁ + U₁) + 3(𝔟″V₁² + 𝔟′V₂)(V₂ + U₂) + 3𝔟′V₁(V₃ + U₃) + 𝔟(V₄ + U₄)`;
* `A₀‴ = Σ_k C(3,k) (G_A^{(k)} Q₁^{(3−k)} + G_B^{(k)} Q₂^{(3−k)})`, `Q₁ = (p² − p)U`, `Q₂ = (pU)²`, `G_A = ∫₀¹ 𝔞′(W_θ)` and its
  derivatives (`Gq0..Gq3`, differentiation under `∫₀¹`, `Gq3` needs `𝔞⁗ = iteratedDeriv 4 coefA`).

Bounds (`coef_bounds2`): under a box with sups `a k ≥ |𝔞^{(k)}|`, `b k ≥ |𝔟^{(k)}|` (`k ≤ 3`, `PW0.SupsA/SupsB`) and
`a4 ≥ |𝔞⁗|`, `b4 ≥ |𝔟⁗|` on `|q| ≤ M₀`: all `|A_i^{(r)}|`, `i ≤ 2`, `r ≤ 3`, with the chain's jet-free parts `Ab_{ir}` and
jet coefficients (`At..`); equal to `build_At_sym` (`tools/b_base.py`, symbolic check, all 12 keys).
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff Interval

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.B

open LemmaO (coefA coefB coefA1 coefA2 coefB1 coefC4 hasDerivAt_coefA hasDerivAt_coefB hasDerivAt_coefA1
  hasDerivAt_coefB1)
open PW0 (Vk Uk Vk_hasDerivAt Uk_hasDerivAt aJ_eq Vk_eq Vk_zero Wt Wd Wdd Gq0 Gq1 Gq2 sub_Icc hasDerivAt_integral01
  Wt_hasDerivAt Wd_hasDerivAt Vk_continuousOn iteratedDeriv_one_two_of Gq0_hasDerivAt Gq1_hasDerivAt
  continuous_coefA3' continuous_coefB3' A0W_eq abs_V0_le abs_V1_le SupsA SupsB pExp_pos c1_pos abs_convex_le
  abs_integral01_le Gq_bounds)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-! ### The fourth derivatives of `𝔞`, `𝔟` -/

theorem iteratedDeriv3_coefA : iteratedDeriv 3 coefA = Coef.coefA3 := by
  have e1 : deriv coefA = coefA1 := funext fun p => (hasDerivAt_coefA p).deriv
  have e2 : deriv coefA1 = coefA2 := funext fun p => (hasDerivAt_coefA1 p).deriv
  have e3 : deriv coefA2 = Coef.coefA3 := funext fun p => (Coef.hasDerivAt_coefA2 p).deriv
  rw [show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, e1, e2, e3]

theorem iteratedDeriv3_coefB : iteratedDeriv 3 coefB = Coef.coefB3 := by
  have e1 : deriv coefB = coefB1 := funext fun p => (hasDerivAt_coefB p).deriv
  have e2 : deriv coefB1 = coefC4 := funext fun p => (hasDerivAt_coefB1 p).deriv
  have e3 : deriv coefC4 = Coef.coefB3 := funext fun p => (Coef.hasDerivAt_coefC4 p).deriv
  rw [show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, e1, e2, e3]

theorem contDiff_coefA3 : ContDiff ℝ 2 Coef.coefA3 := by
  show ContDiff ℝ 2 fun p : ℝ => -24 * p * (5 * p ^ 2 - 3) * ((1 + p ^ 2) ^ 5)⁻¹
  exact (by fun_prop : ContDiff ℝ 2 fun p : ℝ => -24 * p * (5 * p ^ 2 - 3)).mul
    ((by fun_prop : ContDiff ℝ 2 fun p : ℝ => (1 + p ^ 2) ^ 5).inv fun p => pow_ne_zero _ (Coef.sq1_pos p).ne')

theorem contDiff_coefB3 : ContDiff ℝ 2 Coef.coefB3 := by
  show ContDiff ℝ 2 fun p : ℝ => 18 * (35 * p ^ 4 - 42 * p ^ 2 + 3) * ((1 + p ^ 2) ^ 6)⁻¹
  exact (by fun_prop : ContDiff ℝ 2 fun p : ℝ => 18 * (35 * p ^ 4 - 42 * p ^ 2 + 3)).mul
    ((by fun_prop : ContDiff ℝ 2 fun p : ℝ => (1 + p ^ 2) ^ 6).inv fun p => pow_ne_zero _ (Coef.sq1_pos p).ne')

/-- `𝔞⁗` (the function of `NumFabL2.*_a4`). -/
def cA4 : ℝ → ℝ := iteratedDeriv 4 coefA
/-- `𝔟⁗` (the function of `NumFabL2.*_b4`). -/
def cB4 : ℝ → ℝ := iteratedDeriv 4 coefB

theorem cA4_eq : cA4 = deriv Coef.coefA3 := by
  unfold cA4; rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv3_coefA]

theorem cB4_eq : cB4 = deriv Coef.coefB3 := by
  unfold cB4; rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv3_coefB]

theorem hasDerivAt_coefA3 (p : ℝ) : HasDerivAt Coef.coefA3 (cA4 p) p := by
  rw [cA4_eq]; exact (contDiff_coefA3.differentiable (by norm_num) p).hasDerivAt

theorem hasDerivAt_coefB3 (p : ℝ) : HasDerivAt Coef.coefB3 (cB4 p) p := by
  rw [cB4_eq]; exact (contDiff_coefB3.differentiable (by norm_num) p).hasDerivAt

theorem continuous_cA4 : Continuous cA4 := by rw [cA4_eq]; exact contDiff_coefA3.continuous_deriv (by norm_num)
theorem continuous_cB4 : Continuous cB4 := by rw [cB4_eq]; exact contDiff_coefB3.continuous_deriv (by norm_num)

/-! ### `∫₀¹`: the third derivative -/

/-- `W_θ‴`. -/
def Wddd (B : BSData) (τ θ t : ℝ) : ℝ := pExp ^ 3 * Usl B τ t + θ * (Vk B τ 3 t - pExp ^ 3 * Usl B τ t)

theorem Wdd_hasDerivAt (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (θ : ℝ) {t : ℝ} (ht : t ∈ Ioo lo hi) :
    HasDerivAt (Wdd B τ θ) (Wddd B τ θ t) t := by
  have hU := (hasDerivAt_Usl B τ t).const_mul (pExp ^ 2)
  have := hU.add (((Vk_hasDerivAt h hτ 2 ht).sub hU).const_mul θ)
  exact this.congr_deriv (by simp only [Wddd]; ring)

/-- `G‴ = ∫₀¹ (f₄(W)W′³ + 3f₃(W)W′W″ + f₂(W)W‴)`. -/
def Gq3 (f2 f3 f4 : ℝ → ℝ) (B : BSData) (τ t : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, (f4 (Wt B τ θ t) * Wd B τ θ t ^ 3 + 3 * (f3 (Wt B τ θ t) * Wd B τ θ t * Wdd B τ θ t)
    + f2 (Wt B τ θ t) * Wddd B τ θ t)

theorem Gq2_hasDerivAt (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {f2 f3 f4 : ℝ → ℝ}
    (hf2 : ∀ q, HasDerivAt f2 (f3 q) q) (hf3 : ∀ q, HasDerivAt f3 (f4 q) q) (hf4 : Continuous f4) {s : ℝ}
    (hs : s ∈ Ioo lo hi) : HasDerivAt (Gq2 f2 f3 B τ) (Gq3 f2 f3 f4 B τ s) s := by
  obtain ⟨hs', hsub⟩ := sub_Icc hs
  have hf2c : Continuous f2 := continuous_iff_continuousAt.2 fun q => (hf2 q).continuousAt
  have hf3c : Continuous f3 := continuous_iff_continuousAt.2 fun q => (hf3 q).continuousAt
  have cV0 := (Vk_continuousOn h hτ 0).mono hsub
  have cV1 := (Vk_continuousOn h hτ 1).mono hsub
  have cV2 := (Vk_continuousOn h hτ 2).mono hsub
  have cV3 := (Vk_continuousOn h hτ 3).mono hsub
  have cU : Continuous (Usl B τ) := (Usl_contDiff B τ).continuous
  refine hasDerivAt_integral01
    (F := fun θ t => f3 (Wt B τ θ t) * Wd B τ θ t ^ 2 + f2 (Wt B τ θ t) * Wdd B τ θ t)
    (F' := fun θ t => f4 (Wt B τ θ t) * Wd B τ θ t ^ 3 + 3 * (f3 (Wt B τ θ t) * Wd B τ θ t * Wdd B τ θ t)
      + f2 (Wt B τ θ t) * Wddd B τ θ t)
    hs' (fun t ht => ?_) (fun θ _ t ht => ?_) ?_
  · have cW : Continuous fun θ => Wt B τ θ t := by unfold Wt; fun_prop
    have cWd : Continuous fun θ => Wd B τ θ t := by unfold Wd; fun_prop
    have cWdd : Continuous fun θ => Wdd B τ θ t := by unfold Wdd; fun_prop
    exact (((hf3c.comp cW).mul (cWd.pow 2)).add ((hf2c.comp cW).mul cWdd)).continuousOn
  · have ht' := hsub ⟨ht.1.le, ht.2.le⟩
    have := (((hf3 _).comp t (Wt_hasDerivAt h hτ θ ht')).mul ((Wd_hasDerivAt h hτ θ ht').pow 2)).add
      (((hf2 _).comp t (Wt_hasDerivAt h hτ θ ht')).mul (Wdd_hasDerivAt h hτ θ ht'))
    exact this.congr_deriv (by simp only [Function.comp_apply, Pi.pow_apply]; push_cast; ring)
  · have cW : ContinuousOn (fun q : ℝ × ℝ => Wt B τ q.1 q.2) (Icc 0 1 ×ˢ Icc ((lo + s) / 2) ((s + hi) / 2)) := by
      unfold Wt
      exact (cU.comp continuous_snd).continuousOn.add (continuous_fst.continuousOn.mul
        ((cV0.comp continuous_snd.continuousOn fun q hq => hq.2).sub (cU.comp continuous_snd).continuousOn))
    have cWd : ContinuousOn (fun q : ℝ × ℝ => Wd B τ q.1 q.2) (Icc 0 1 ×ˢ Icc ((lo + s) / 2) ((s + hi) / 2)) := by
      unfold Wd
      exact (continuous_const.mul (cU.comp continuous_snd)).continuousOn.add (continuous_fst.continuousOn.mul
        ((cV1.comp continuous_snd.continuousOn fun q hq => hq.2).sub
          (continuous_const.mul (cU.comp continuous_snd)).continuousOn))
    have cWdd : ContinuousOn (fun q : ℝ × ℝ => Wdd B τ q.1 q.2)
        (Icc 0 1 ×ˢ Icc ((lo + s) / 2) ((s + hi) / 2)) := by
      unfold Wdd
      exact (continuous_const.mul (cU.comp continuous_snd)).continuousOn.add (continuous_fst.continuousOn.mul
        ((cV2.comp continuous_snd.continuousOn fun q hq => hq.2).sub
          (continuous_const.mul (cU.comp continuous_snd)).continuousOn))
    have cWddd : ContinuousOn (fun q : ℝ × ℝ => Wddd B τ q.1 q.2)
        (Icc 0 1 ×ˢ Icc ((lo + s) / 2) ((s + hi) / 2)) := by
      unfold Wddd
      exact (continuous_const.mul (cU.comp continuous_snd)).continuousOn.add (continuous_fst.continuousOn.mul
        ((cV3.comp continuous_snd.continuousOn fun q hq => hq.2).sub
          (continuous_const.mul (cU.comp continuous_snd)).continuousOn))
    exact (((hf4.comp_continuousOn cW).mul (cWd.pow 3)).add
      (continuousOn_const.mul (((hf3c.comp_continuousOn cW).mul cWd).mul cWdd))).add
      ((hf2c.comp_continuousOn cW).mul cWddd)

/-- Three derivative steps on an open set identify `iteratedDeriv 3`. -/
theorem iteratedDeriv_three_of {g G1 G2 G3 : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O)
    (h1 : ∀ s ∈ O, HasDerivAt g (G1 s) s) (h2 : ∀ s ∈ O, HasDerivAt G1 (G2 s) s)
    (h3 : ∀ s ∈ O, HasDerivAt G2 (G3 s) s) {s : ℝ} (hs : s ∈ O) : iteratedDeriv 3 g s = G3 s := by
  have ev : iteratedDeriv 2 g =ᶠ[𝓝 s] G2 :=
    Filter.eventually_of_mem (hO.mem_nhds hs) fun x hx => (iteratedDeriv_one_two_of hO h1 h2 hx).2
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, ev.deriv_eq]
  exact (h3 s hs).deriv

/-! ### The jets `A_i‴` -/

/-- `A₂‴` from jet values. -/
def A2j3 (V : ℕ → ℝ) : ℝ := Coef.coefA3 (V 0) * V 1 ^ 3 + 3 * (coefA2 (V 0) * V 1 * V 2) + coefA1 (V 0) * V 3

/-- `A₁‴` from jet values. -/
def A1j3 (V U : ℕ → ℝ) : ℝ :=
  -A2j3 V + (Coef.coefB3 (V 0) * V 1 ^ 3 + 3 * (coefC4 (V 0) * V 1 * V 2) + coefB1 (V 0) * V 3) * (V 1 + U 1)
    + 3 * ((coefC4 (V 0) * V 1 ^ 2 + coefB1 (V 0) * V 2) * (V 2 + U 2))
    + 3 * (coefB1 (V 0) * V 1 * (V 3 + U 3)) + coefB (V 0) * (V 4 + U 4)

theorem A2j2_hasDerivAt {V : ℕ → ℝ → ℝ} {s : ℝ} (hV : ∀ k < 4, HasDerivAt (V k) (V (k + 1) s) s) :
    HasDerivAt (fun t => Coef.A2j (fun k => V k t) 2) (A2j3 fun k => V k s) s := by
  have h0 : HasDerivAt (V 0) (V 1 s) s := hV 0 (by norm_num)
  have h1 : HasDerivAt (V 1) (V 2 s) s := hV 1 (by norm_num)
  have h2 : HasDerivAt (V 2) (V 3 s) s := hV 2 (by norm_num)
  have hA1 := (hasDerivAt_coefA1 (V 0 s)).comp s h0
  have hA2 := (Coef.hasDerivAt_coefA2 (V 0 s)).comp s h0
  have H := (hA2.mul (h1.pow 2)).add (hA1.mul h2)
  refine (H.congr_deriv (g' := A2j3 fun k => V k s) ?_).congr_of_eventuallyEq ?_
  · unfold A2j3; simp only [Function.comp_apply, Pi.pow_apply]; push_cast; ring
  · exact Filter.Eventually.of_forall fun t => by
      simp only [Coef.A2j, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]

theorem A1j2_hasDerivAt {V U : ℕ → ℝ → ℝ} {s : ℝ} (hV : ∀ k < 4, HasDerivAt (V k) (V (k + 1) s) s)
    (hU : ∀ k < 4, HasDerivAt (U k) (U (k + 1) s) s) :
    HasDerivAt (fun t => Coef.A1j (fun k => V k t) (fun k => U k t) 2) (A1j3 (fun k => V k s) fun k => U k s) s := by
  have h0 : HasDerivAt (V 0) (V 1 s) s := hV 0 (by norm_num)
  have h1 : HasDerivAt (V 1) (V 2 s) s := hV 1 (by norm_num)
  have h2 : HasDerivAt (V 2) (V 3 s) s := hV 2 (by norm_num)
  have h3 : HasDerivAt (V 3) (V 4 s) s := hV 3 (by norm_num)
  have g1 : HasDerivAt (U 1) (U 2 s) s := hU 1 (by norm_num)
  have g2 : HasDerivAt (U 2) (U 3 s) s := hU 2 (by norm_num)
  have g3 : HasDerivAt (U 3) (U 4 s) s := hU 3 (by norm_num)
  have hA1 := (hasDerivAt_coefA1 (V 0 s)).comp s h0
  have hA2 := (Coef.hasDerivAt_coefA2 (V 0 s)).comp s h0
  have hB := (hasDerivAt_coefB (V 0 s)).comp s h0
  have hB1 := (hasDerivAt_coefB1 (V 0 s)).comp s h0
  have hB2 := (Coef.hasDerivAt_coefC4 (V 0 s)).comp s h0
  have H := (((hA2.mul (h1.pow 2)).add (hA1.mul h2)).neg.add
      (((hB2.mul (h1.pow 2)).add (hB1.mul h2)).mul (h1.add g1))).add
      ((((hB1.mul h1).const_mul 2).mul (h2.add g2)).add (hB.mul (h3.add g3)))
  refine (H.congr_deriv (g' := A1j3 (fun k => V k s) fun k => U k s) ?_).congr_of_eventuallyEq ?_
  · unfold A1j3 A2j3
    simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]; push_cast; ring
  · exact Filter.Eventually.of_forall fun t => by
      simp only [Coef.A1j, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]; ring

theorem A2_jet3 (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi) :
    aJ B τ 2 3 s = A2j3 fun k => Vk B τ k s := by
  have hV : ∀ x ∈ Ioo lo hi, ∀ k < 4, HasDerivAt (Vk B τ k) (Vk B τ (k + 1) x) x :=
    fun x hx k _ => Vk_hasDerivAt h hτ k hx
  have hV3 : ∀ x ∈ Ioo lo hi, ∀ k < 3, HasDerivAt (Vk B τ k) (Vk B τ (k + 1) x) x :=
    fun x hx k _ => Vk_hasDerivAt h hτ k hx
  have hg : AW B τ 2 = fun t => Coef.A2j (fun k => Vk B τ k t) 0 := by
    funext t; simp [AW, A2W, Coef.A2j, Vk_zero]
  have d0 : ∀ x ∈ Ioo lo hi, HasDerivAt (AW B τ 2) (Coef.A2j (fun k => Vk B τ k x) 1) x := fun x hx => by
    rw [hg]; exact Coef.hasDerivAt_A2j (V := Vk B τ) (hV3 x hx) 0 (by norm_num)
  have d1 : ∀ x ∈ Ioo lo hi, HasDerivAt (fun t => Coef.A2j (fun k => Vk B τ k t) 1)
      (Coef.A2j (fun k => Vk B τ k x) 2) x := fun x hx => Coef.hasDerivAt_A2j (V := Vk B τ) (hV3 x hx) 1 (by norm_num)
  have d2 : ∀ x ∈ Ioo lo hi, HasDerivAt (fun t => Coef.A2j (fun k => Vk B τ k t) 2)
      (A2j3 fun k => Vk B τ k x) x := fun x hx => A2j2_hasDerivAt (V := Vk B τ) (hV x hx)
  rw [aJ_eq h hτ 2 3 hs]
  exact iteratedDeriv_three_of isOpen_Ioo d0 d1 d2 hs

theorem A1_jet3 (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi) :
    aJ B τ 1 3 s = A1j3 (fun k => Vk B τ k s) fun k => Uk B τ k s := by
  have hV : ∀ x ∈ Ioo lo hi, ∀ k < 4, HasDerivAt (Vk B τ k) (Vk B τ (k + 1) x) x :=
    fun x hx k _ => Vk_hasDerivAt h hτ k hx
  have hV3 : ∀ x ∈ Ioo lo hi, ∀ k < 3, HasDerivAt (Vk B τ k) (Vk B τ (k + 1) x) x :=
    fun x hx k _ => Vk_hasDerivAt h hτ k hx
  have hU : ∀ x, ∀ k < 4, HasDerivAt (Uk B τ k) (Uk B τ (k + 1) x) x := fun x k _ => Uk_hasDerivAt B τ k x
  have hU3 : ∀ x, ∀ k < 3, HasDerivAt (Uk B τ k) (Uk B τ (k + 1) x) x := fun x k _ => Uk_hasDerivAt B τ k x
  have hVsd : ∀ x ∈ Ioo lo hi, derivWithin (Vsl B τ) (Icc lo hi) x = Vk B τ 1 x := fun x hx => by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), Vk, iteratedDeriv_one]
  have hg : ∀ x ∈ Ioo lo hi, AW B τ 1 x = Coef.A1j (fun k => Vk B τ k x) (fun k => Uk B τ k x) 0 := fun x hx => by
    simp only [AW, A1W, Coef.A1j, hVsd x hx, Vk_zero, Uk, pow_one]
  have hev : ∀ x ∈ Ioo lo hi, AW B τ 1 =ᶠ[𝓝 x] fun t => Coef.A1j (fun k => Vk B τ k t) (fun k => Uk B τ k t) 0 :=
    fun x hx => Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hg
  have d0 : ∀ x ∈ Ioo lo hi, HasDerivAt (AW B τ 1) (Coef.A1j (fun k => Vk B τ k x) (fun k => Uk B τ k x) 1) x :=
    fun x hx => (Coef.hasDerivAt_A1j (V := Vk B τ) (U := Uk B τ) (hV3 x hx) (hU3 x) 0 (by norm_num)).congr_of_eventuallyEq
      (hev x hx)
  have d1 : ∀ x ∈ Ioo lo hi, HasDerivAt (fun t => Coef.A1j (fun k => Vk B τ k t) (fun k => Uk B τ k t) 1)
      (Coef.A1j (fun k => Vk B τ k x) (fun k => Uk B τ k x) 2) x :=
    fun x hx => Coef.hasDerivAt_A1j (V := Vk B τ) (U := Uk B τ) (hV3 x hx) (hU3 x) 1 (by norm_num)
  have d2 : ∀ x ∈ Ioo lo hi, HasDerivAt (fun t => Coef.A1j (fun k => Vk B τ k t) (fun k => Uk B τ k t) 2)
      (A1j3 (fun k => Vk B τ k x) fun k => Uk B τ k x) x :=
    fun x hx => A1j2_hasDerivAt (V := Vk B τ) (U := Uk B τ) (hV x hx) (hU x)
  rw [aJ_eq h hτ 1 3 hs]
  exact iteratedDeriv_three_of isOpen_Ioo d0 d1 d2 hs

/-- `A₀` and its first three derivatives as functions of `t` (Leibniz with `Q₁ = c₁U`, `Q₂ = (pU)²`). -/
def A0f1 (B : BSData) (τ t : ℝ) : ℝ :=
  Gq1 coefA2 B τ t * ((pExp ^ 2 - pExp) * Usl B τ t) + Gq0 coefA1 B τ t * ((pExp ^ 2 - pExp) * (pExp * Usl B τ t))
    + (Gq1 coefC4 B τ t * (pExp ^ 2 * Usl B τ t ^ 2) + Gq0 coefB1 B τ t * (2 * pExp * (pExp ^ 2 * Usl B τ t ^ 2)))
def A0f2 (B : BSData) (τ t : ℝ) : ℝ :=
  Gq2 coefA2 Coef.coefA3 B τ t * ((pExp ^ 2 - pExp) * Usl B τ t)
    + 2 * (Gq1 coefA2 B τ t * ((pExp ^ 2 - pExp) * (pExp * Usl B τ t)))
    + Gq0 coefA1 B τ t * ((pExp ^ 2 - pExp) * (pExp ^ 2 * Usl B τ t))
    + (Gq2 coefC4 Coef.coefB3 B τ t * (pExp ^ 2 * Usl B τ t ^ 2)
      + 2 * (Gq1 coefC4 B τ t * (2 * pExp * (pExp ^ 2 * Usl B τ t ^ 2)))
      + Gq0 coefB1 B τ t * ((2 * pExp) ^ 2 * (pExp ^ 2 * Usl B τ t ^ 2)))
def A0f3 (B : BSData) (τ t : ℝ) : ℝ :=
  Gq3 coefA2 Coef.coefA3 cA4 B τ t * ((pExp ^ 2 - pExp) * Usl B τ t)
    + 3 * (Gq2 coefA2 Coef.coefA3 B τ t * ((pExp ^ 2 - pExp) * (pExp * Usl B τ t)))
    + 3 * (Gq1 coefA2 B τ t * ((pExp ^ 2 - pExp) * (pExp ^ 2 * Usl B τ t)))
    + Gq0 coefA1 B τ t * ((pExp ^ 2 - pExp) * (pExp ^ 3 * Usl B τ t))
    + (Gq3 coefC4 Coef.coefB3 cB4 B τ t * (pExp ^ 2 * Usl B τ t ^ 2)
      + 3 * (Gq2 coefC4 Coef.coefB3 B τ t * (2 * pExp * (pExp ^ 2 * Usl B τ t ^ 2)))
      + 3 * (Gq1 coefC4 B τ t * ((2 * pExp) ^ 2 * (pExp ^ 2 * Usl B τ t ^ 2)))
      + Gq0 coefB1 B τ t * ((2 * pExp) ^ 3 * (pExp ^ 2 * Usl B τ t ^ 2)))

theorem A0_jet3 (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi) :
    aJ B τ 0 3 s = A0f3 B τ s := by
  set c1 := pExp ^ 2 - pExp
  have hU1 : ∀ k : ℕ, ∀ c : ℝ, ∀ t, HasDerivAt (fun t => c * (pExp ^ k * Usl B τ t)) (c * (pExp ^ (k + 1) * Usl B τ t)) t :=
    fun k c t => (((hasDerivAt_Usl B τ t).const_mul (pExp ^ k)).const_mul c).congr_deriv (by ring)
  have hU2 : ∀ c : ℝ, ∀ t, HasDerivAt (fun t => c * (pExp ^ 2 * Usl B τ t ^ 2)) (c * (2 * pExp) * (pExp ^ 2 * Usl B τ t ^ 2)) t :=
    fun c t => ((((hasDerivAt_Usl B τ t).pow 2).const_mul (pExp ^ 2)).const_mul c).congr_deriv (by simp; ring)
  have hA0 : ∀ x ∈ Ioo lo hi, HasDerivAt (Gq0 coefA1 B τ) (Gq1 coefA2 B τ x) x := fun x hx =>
    Gq0_hasDerivAt h hτ hasDerivAt_coefA1 (Coef.continuous_of_hasDerivAt Coef.hasDerivAt_coefA2) hx
  have hB0 : ∀ x ∈ Ioo lo hi, HasDerivAt (Gq0 coefB1 B τ) (Gq1 coefC4 B τ x) x := fun x hx =>
    Gq0_hasDerivAt h hτ hasDerivAt_coefB1 (Coef.continuous_of_hasDerivAt Coef.hasDerivAt_coefC4) hx
  have hA1 : ∀ x ∈ Ioo lo hi, HasDerivAt (Gq1 coefA2 B τ) (Gq2 coefA2 Coef.coefA3 B τ x) x := fun x hx =>
    Gq1_hasDerivAt h hτ Coef.hasDerivAt_coefA2 continuous_coefA3' hx
  have hB1 : ∀ x ∈ Ioo lo hi, HasDerivAt (Gq1 coefC4 B τ) (Gq2 coefC4 Coef.coefB3 B τ x) x := fun x hx =>
    Gq1_hasDerivAt h hτ Coef.hasDerivAt_coefC4 continuous_coefB3' hx
  have hA2 : ∀ x ∈ Ioo lo hi, HasDerivAt (Gq2 coefA2 Coef.coefA3 B τ) (Gq3 coefA2 Coef.coefA3 cA4 B τ x) x :=
    fun x hx => Gq2_hasDerivAt h hτ Coef.hasDerivAt_coefA2 hasDerivAt_coefA3 continuous_cA4 hx
  have hB2 : ∀ x ∈ Ioo lo hi, HasDerivAt (Gq2 coefC4 Coef.coefB3 B τ) (Gq3 coefC4 Coef.coefB3 cB4 B τ x) x :=
    fun x hx => Gq2_hasDerivAt h hτ Coef.hasDerivAt_coefC4 hasDerivAt_coefB3 continuous_cB4 hx
  have hg : AW B τ 0 = fun t => Gq0 coefA1 B τ t * (c1 * Usl B τ t) + Gq0 coefB1 B τ t * (pExp ^ 2 * Usl B τ t ^ 2) := by
    funext t; rw [A0W_eq]; simp only [c1]; ring
  have d0 : ∀ x ∈ Ioo lo hi, HasDerivAt (AW B τ 0) (A0f1 B τ x) x := fun x hx => by
    rw [hg]
    have q1 : HasDerivAt (fun t => c1 * Usl B τ t) (c1 * (pExp * Usl B τ x)) x :=
      (hU1 0 c1 x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp) |>.congr_deriv (by ring)
    have q2 : HasDerivAt (fun t => pExp ^ 2 * Usl B τ t ^ 2) (2 * pExp * (pExp ^ 2 * Usl B τ x ^ 2)) x :=
      ((hU2 1 x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)).congr_deriv (by ring)
    exact (((hA0 x hx).mul q1).add ((hB0 x hx).mul q2)).congr_deriv (by unfold A0f1; ring)
  have d1 : ∀ x ∈ Ioo lo hi, HasDerivAt (A0f1 B τ) (A0f2 B τ x) x := fun x hx => by
    have q1 : HasDerivAt (fun t => c1 * Usl B τ t) (c1 * (pExp * Usl B τ x)) x :=
      ((hU1 0 c1 x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)).congr_deriv (by ring)
    have q1' := hU1 1 c1 x
    have q2 : HasDerivAt (fun t => pExp ^ 2 * Usl B τ t ^ 2) (2 * pExp * (pExp ^ 2 * Usl B τ x ^ 2)) x :=
      ((hU2 1 x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)).congr_deriv (by ring)
    have q2' := hU2 (2 * pExp) x
    have H := (((hA1 x hx).mul q1).add ((hA0 x hx).mul q1')).add (((hB1 x hx).mul q2).add ((hB0 x hx).mul q2'))
    have e : A0f1 B τ = fun t => Gq1 coefA2 B τ t * (c1 * Usl B τ t) + Gq0 coefA1 B τ t * (c1 * (pExp ^ 1 * Usl B τ t))
        + (Gq1 coefC4 B τ t * (pExp ^ 2 * Usl B τ t ^ 2) + Gq0 coefB1 B τ t * (2 * pExp * (pExp ^ 2 * Usl B τ t ^ 2))) := by
      funext t; unfold A0f1; simp only [c1, pow_one]
    rw [e]; exact H.congr_deriv (by unfold A0f2; simp only [c1]; ring)
  have d2 : ∀ x ∈ Ioo lo hi, HasDerivAt (A0f2 B τ) (A0f3 B τ x) x := fun x hx => by
    have q1 : HasDerivAt (fun t => c1 * Usl B τ t) (c1 * (pExp * Usl B τ x)) x :=
      ((hU1 0 c1 x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)).congr_deriv (by ring)
    have q1' := hU1 1 c1 x
    have q1'' := hU1 2 c1 x
    have q2 : HasDerivAt (fun t => pExp ^ 2 * Usl B τ t ^ 2) (2 * pExp * (pExp ^ 2 * Usl B τ x ^ 2)) x :=
      ((hU2 1 x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)).congr_deriv (by ring)
    have q2' := hU2 (2 * pExp) x
    have q2'' := hU2 ((2 * pExp) ^ 2) x
    have H := ((((hA2 x hx).mul q1).add (((hA1 x hx).mul q1').const_mul 2)).add ((hA0 x hx).mul q1'')).add
      ((((hB2 x hx).mul q2).add (((hB1 x hx).mul q2').const_mul 2)).add ((hB0 x hx).mul q2''))
    have e : A0f2 B τ = fun t => Gq2 coefA2 Coef.coefA3 B τ t * (c1 * Usl B τ t)
        + 2 * (Gq1 coefA2 B τ t * (c1 * (pExp ^ 1 * Usl B τ t))) + Gq0 coefA1 B τ t * (c1 * (pExp ^ 2 * Usl B τ t))
        + (Gq2 coefC4 Coef.coefB3 B τ t * (pExp ^ 2 * Usl B τ t ^ 2)
          + 2 * (Gq1 coefC4 B τ t * (2 * pExp * (pExp ^ 2 * Usl B τ t ^ 2)))
          + Gq0 coefB1 B τ t * ((2 * pExp) ^ 2 * (pExp ^ 2 * Usl B τ t ^ 2))) := by
      funext t; unfold A0f2; simp only [c1, pow_one]
    rw [e]; exact H.congr_deriv (by unfold A0f3; simp only [c1]; ring)
  rw [aJ_eq h hτ 0 3 hs]
  exact iteratedDeriv_three_of isOpen_Ioo d0 d1 d2 hs

/-! ### Bounds -/

/-- Jet-free bound of `A₀‴` (chain key `(0,3)`, `()`). -/
def Ab03 (a b : ℕ → ℝ) (a4 b4 M1 Um : ℝ) : ℝ :=
  (pExp ^ 2 - pExp) * Um * (a4 * M1 ^ 3 + 3 * a 3 * M1 * (pExp ^ 2 * Um) + a 2 * (pExp ^ 3 * Um))
    + 3 * ((pExp ^ 2 - pExp) * (pExp * Um) * (a 3 * M1 ^ 2 + a 2 * (pExp ^ 2 * Um)))
    + 3 * ((pExp ^ 2 - pExp) * (pExp ^ 2 * Um) * (a 2 * M1)) + (pExp ^ 2 - pExp) * (pExp ^ 3 * Um) * a 1
    + pExp ^ 2 * Um ^ 2 * (b4 * M1 ^ 3 + 3 * b 3 * M1 * (pExp ^ 2 * Um) + b 2 * (pExp ^ 3 * Um))
    + 3 * (2 * pExp * (pExp ^ 2 * Um ^ 2) * (b 3 * M1 ^ 2 + b 2 * (pExp ^ 2 * Um)))
    + 3 * ((2 * pExp) ^ 2 * (pExp ^ 2 * Um ^ 2) * (b 2 * M1)) + (2 * pExp) ^ 3 * (pExp ^ 2 * Um ^ 2) * b 1
/-- `z₂` coefficient of `A₀‴`. -/
def At03z2 (a b : ℕ → ℝ) (M1 Um : ℝ) : ℝ :=
  (pExp ^ 2 - pExp) * Um * (3 * a 3 * M1) + 3 * ((pExp ^ 2 - pExp) * (pExp * Um) * a 2)
    + pExp ^ 2 * Um ^ 2 * (3 * b 3 * M1) + 3 * (2 * pExp * (pExp ^ 2 * Um ^ 2) * b 2)
/-- `z₃` coefficient of `A₀‴`. -/
def At03z3 (a b : ℕ → ℝ) (Um : ℝ) : ℝ := (pExp ^ 2 - pExp) * Um * a 2 + pExp ^ 2 * Um ^ 2 * b 2

/-- Jet-free bound of `A₁‴` (chain key `(1,3)`, `()`). -/
def Ab13 (a b : ℕ → ℝ) (M1 Um : ℝ) : ℝ :=
  M1 ^ 4 * b 3 + M1 ^ 3 * Um * b 3 * pExp + M1 ^ 3 * a 3 + 9 * M1 ^ 2 * Um * b 2 * pExp ^ 2
    + 3 * M1 * Um ^ 2 * b 2 * pExp ^ 3 + 3 * M1 * Um * a 2 * pExp ^ 2 + 7 * M1 * Um * b 1 * pExp ^ 3
    + 7 * Um ^ 2 * b 1 * pExp ^ 4 + Um * a 1 * pExp ^ 3 + 2 * Um * b 0 * pExp ^ 4
def At13z2 (a b : ℕ → ℝ) (M1 Um : ℝ) : ℝ :=
  6 * M1 ^ 2 * b 2 + 3 * M1 * Um * b 2 * pExp + 3 * M1 * a 2 + 9 * Um * b 1 * pExp ^ 2
def At13z3 (a b : ℕ → ℝ) (M1 Um : ℝ) : ℝ := 4 * M1 * b 1 + Um * b 1 * pExp + a 1
def At13z4 (b : ℕ → ℝ) : ℝ := b 0
def At13z22 (b : ℕ → ℝ) : ℝ := 3 * b 1

/-- Jet-free bound of `A₂‴` (chain key `(2,3)`, `()`). -/
def Ab23 (a : ℕ → ℝ) (M1 Um : ℝ) : ℝ := M1 ^ 3 * a 3 + 3 * M1 * Um * a 2 * pExp ^ 2 + Um * a 1 * pExp ^ 3
def At23z2 (a : ℕ → ℝ) (M1 : ℝ) : ℝ := 3 * M1 * a 2
def At23z3 (a : ℕ → ℝ) : ℝ := a 1

theorem ab_mul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
theorem ab_add {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x + y| ≤ X + Y :=
  (abs_add_le _ _).trans (add_le_add hx hy)
theorem ab_cmul {c x X : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ X) : |c * x| ≤ c * X := by
  rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hx hc
theorem ab_pow {x X : ℝ} (hx : |x| ≤ X) (n : ℕ) : |x ^ n| ≤ X ^ n := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx n

/-- `|G‴| ≤ c₄M₁³ + 3c₃M₁(p²U_m + |z₂|) + c₂(p³U_m + |z₃|)`. -/
theorem Gq3_bound (h : SAReg B τ') (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi)
    {M0 M1 Um : ℝ} (hV0 : |Vk B τ 0 s| ≤ M0) (hV1 : |Vk B τ 1 s| ≤ M1) (hU : |Usl B τ s| ≤ Um)
    (hUM0 : Um ≤ M0) (hUM1 : pExp * Um ≤ M1) {f2 f3 f4 : ℝ → ℝ} {c2 c3 c4 : ℝ}
    (hf : ∀ q, |q| ≤ M0 → |f2 q| ≤ c2 ∧ |f3 q| ≤ c3 ∧ |f4 q| ≤ c4) :
    |Gq3 f2 f3 f4 B τ s| ≤ c4 * M1 ^ 3 + 3 * (c3 * M1 * (pExp ^ 2 * Um + |zJ B τ' τ 2 s|))
      + c2 * (pExp ^ 3 * Um + |zJ B τ' τ 3 s|) := by
  have hpU : |pExp * Usl B τ s| ≤ M1 := by
    rw [abs_mul, abs_of_pos pExp_pos]; exact (mul_le_mul_of_nonneg_left hU pExp_pos.le).trans hUM1
  have hW : ∀ θ ∈ Icc (0 : ℝ) 1, |Wt B τ θ s| ≤ M0 := fun θ hθ => abs_convex_le hθ (hU.trans hUM0) hV0
  have hWd : ∀ θ ∈ Icc (0 : ℝ) 1, |Wd B τ θ s| ≤ M1 := fun θ hθ => abs_convex_le hθ hpU hV1
  have hθk : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ k : ℕ, |pExp ^ k * Usl B τ s + θ * zJ B τ' τ k s| ≤ pExp ^ k * Um + |zJ B τ' τ k s| := by
    intro θ hθ k
    refine ab_add ?_ ?_
    · exact ab_cmul (pow_pos pExp_pos k).le hU
    · rw [abs_mul, abs_of_nonneg hθ.1]; exact mul_le_of_le_one_left (abs_nonneg _) hθ.2
  have hWdd : ∀ θ ∈ Icc (0 : ℝ) 1, |Wdd B τ θ s| ≤ pExp ^ 2 * Um + |zJ B τ' τ 2 s| := by
    intro θ hθ
    have e : Wdd B τ θ s = pExp ^ 2 * Usl B τ s + θ * zJ B τ' τ 2 s := by
      simp only [Wdd, Vk_eq h hlt hτ 2 hs]; ring
    rw [e]; exact hθk θ hθ 2
  have hWddd : ∀ θ ∈ Icc (0 : ℝ) 1, |Wddd B τ θ s| ≤ pExp ^ 3 * Um + |zJ B τ' τ 3 s| := by
    intro θ hθ
    have e : Wddd B τ θ s = pExp ^ 3 * Usl B τ s + θ * zJ B τ' τ 3 s := by
      simp only [Wddd, Vk_eq h hlt hτ 3 hs]; ring
    rw [e]; exact hθk θ hθ 3
  refine abs_integral01_le fun θ hθ => ?_
  obtain ⟨h2, h3, h4⟩ := hf _ (hW θ hθ)
  exact ab_add (ab_add (ab_mul h4 (ab_pow (hWd θ hθ) 3))
    (ab_cmul (by norm_num) (ab_mul (ab_mul h3 (hWd θ hθ)) (hWdd θ hθ)))) (ab_mul h2 (hWddd θ hθ))

/-- The order-4 sup hypotheses (`NumFabL2.*_a4`, `*_b4`). -/
def Sups4 (M0 a4 b4 : ℝ) : Prop := ∀ q : ℝ, |q| ≤ M0 → |cA4 q| ≤ a4 ∧ |cB4 q| ≤ b4

/-- **The level-2 coefficient bounds** (`i ≤ 2`, `r ≤ 3`) at an interior point under a box: `PW1.coef_bounds1` (all
`r ≤ 2`) and the three `A_i‴`. -/
theorem coef_bounds2 (h : SAReg B τ') (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ}
    (hs : s ∈ Ioo lo hi) {M0 M1 Z0 Z1 Um : ℝ} (hb : BoxAt B M0 M1 Z0 Z1 τ (Real.exp s))
    (hU : |Usl B τ s| ≤ Um) (hUM0 : Um ≤ M0) (hUM1 : pExp * Um ≤ M1) (hM1 : 0 ≤ M1)
    {a b : ℕ → ℝ} {a4 b4 : ℝ} (ha : SupsA M0 a) (hbb : SupsB M0 b) (h4 : Sups4 M0 a4 b4) :
    ((|aJ B τ 0 0 s| ≤ PW0.Ab00 a b Um ∧ |aJ B τ 0 1 s| ≤ PW0.Ab01 a b M1 Um ∧
      |aJ B τ 0 2 s| ≤ PW0.Ab02 a b M1 Um + PW0.At02 a b Um * |zJ B τ' τ 2 s| ∧
      |aJ B τ 1 0 s| ≤ PW0.Ab10 a b M1 Um ∧ |aJ B τ 1 1 s| ≤ PW0.Ab11 a b M1 Um + PW0.At11 b * |zJ B τ' τ 2 s| ∧
      |aJ B τ 2 0 s| ≤ PW0.Ab20 a ∧ |aJ B τ 2 1 s| ≤ PW0.Ab21 a M1 ∧
      |aJ B τ 2 2 s| ≤ PW0.Ab22 a M1 Um + PW0.At22 a * |zJ B τ' τ 2 s| ∧
      ((1 + M0 ^ 2) ^ 2)⁻¹ ≤ aJ B τ 2 0 s) ∧
    |aJ B τ 1 2 s| ≤ PW1.Ab12 a b M1 Um + PW1.At12z2 a b M1 Um * |zJ B τ' τ 2 s| + PW1.At12z3 b * |zJ B τ' τ 3 s|) ∧
    |aJ B τ 0 3 s| ≤ Ab03 a b a4 b4 M1 Um + At03z2 a b M1 Um * |zJ B τ' τ 2 s| + At03z3 a b Um * |zJ B τ' τ 3 s| ∧
    |aJ B τ 1 3 s| ≤ Ab13 a b M1 Um + At13z2 a b M1 Um * |zJ B τ' τ 2 s| + At13z3 a b M1 Um * |zJ B τ' τ 3 s|
      + At13z4 b * |zJ B τ' τ 4 s| + At13z22 b * |zJ B τ' τ 2 s| ^ 2 ∧
    |aJ B τ 2 3 s| ≤ Ab23 a M1 Um + At23z2 a M1 * |zJ B τ' τ 2 s| + At23z3 a * |zJ B τ' τ 3 s| := by
  refine ⟨PW1.coef_bounds1 h hlt hτ hs hb hU hUM0 hUM1 hM1 ha hbb, ?_, ?_, ?_⟩
  all_goals
    have hV0 := abs_V0_le hb
    have hV1 := abs_V1_le h hτ hs hb hM1
    obtain ⟨ha0, ha1, ha2, ha3⟩ := ha _ hV0
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hbb _ hV0
    have hp := pExp_pos
    have hUm0 : 0 ≤ Um := (abs_nonneg _).trans hU
    have hVk : ∀ k : ℕ, |Vk B τ k s| ≤ |zJ B τ' τ k s| + pExp ^ k * Um := fun k => by
      rw [Vk_eq h hlt hτ k hs]; exact ab_add le_rfl (ab_cmul (pow_pos pExp_pos k).le hU)
    have hUk : ∀ k : ℕ, |Uk B τ k s| ≤ pExp ^ k * Um := fun k => ab_cmul (pow_pos pExp_pos k).le hU
  · -- A₀‴
    have hc1 := c1_pos
    obtain ⟨gA0, gA1, gA2⟩ := Gq_bounds (f1 := coefA1) (f2 := coefA2) (f3 := Coef.coefA3) (τ' := τ') h hlt hτ hs hV0 hV1
      hU hUM0 hUM1 fun q hq => ⟨(ha q hq).2.1, (ha q hq).2.2.1, (ha q hq).2.2.2⟩
    obtain ⟨gB0, gB1, gB2⟩ := Gq_bounds (f1 := coefB1) (f2 := coefC4) (f3 := Coef.coefB3) (τ' := τ') h hlt hτ hs hV0 hV1
      hU hUM0 hUM1 fun q hq => ⟨(hbb q hq).2.1, (hbb q hq).2.2.1, (hbb q hq).2.2.2⟩
    have gA3 := Gq3_bound (f2 := coefA2) (f3 := Coef.coefA3) (f4 := cA4) (τ' := τ') h hlt hτ hs hV0 hV1 hU hUM0 hUM1
      fun q hq => ⟨(ha q hq).2.2.1, (ha q hq).2.2.2, (h4 q hq).1⟩
    have gB3 := Gq3_bound (f2 := coefC4) (f3 := Coef.coefB3) (f4 := cB4) (τ' := τ') h hlt hτ hs hV0 hV1 hU hUM0 hUM1
      fun q hq => ⟨(hbb q hq).2.2.1, (hbb q hq).2.2.2, (h4 q hq).2⟩
    have q1 : ∀ k : ℕ, |(pExp ^ 2 - pExp) * (pExp ^ k * Usl B τ s)| ≤ (pExp ^ 2 - pExp) * (pExp ^ k * Um) :=
      fun k => ab_cmul hc1.le (ab_cmul (pow_pos pExp_pos k).le hU)
    have q1' : |(pExp ^ 2 - pExp) * Usl B τ s| ≤ (pExp ^ 2 - pExp) * Um := ab_cmul hc1.le hU
    have q1p : |(pExp ^ 2 - pExp) * (pExp * Usl B τ s)| ≤ (pExp ^ 2 - pExp) * (pExp * Um) :=
      ab_cmul hc1.le (ab_cmul hp.le hU)
    have q2 : ∀ c : ℝ, 0 ≤ c → |c * (pExp ^ 2 * Usl B τ s ^ 2)| ≤ c * (pExp ^ 2 * Um ^ 2) :=
      fun c hc => ab_cmul hc (ab_cmul (pow_pos pExp_pos 2).le (ab_pow hU 2))
    have q2' : |pExp ^ 2 * Usl B τ s ^ 2| ≤ pExp ^ 2 * Um ^ 2 := ab_cmul (pow_pos pExp_pos 2).le (ab_pow hU 2)
    rw [A0_jet3 h hτ hs]
    unfold A0f3
    refine (ab_add (ab_add (ab_add (ab_add (ab_mul gA3 q1') (ab_cmul (by norm_num) (ab_mul gA2 q1p)))
      (ab_cmul (by norm_num) (ab_mul gA1 (q1 2)))) (ab_mul gA0 (q1 3)))
      (ab_add (ab_add (ab_add (ab_mul gB3 q2') (ab_cmul (by norm_num) (ab_mul gB2 (q2 _ (by unfold pExp; norm_num)))))
        (ab_cmul (by norm_num) (ab_mul gB1 (q2 _ (by unfold pExp; norm_num))))) (ab_mul gB0 (q2 _ (by unfold pExp; norm_num))))).trans
      (le_of_eq ?_)
    unfold Ab03 At03z2 At03z3; ring
  · -- A₁‴
    have hV1U : |Vk B τ 1 s + Uk B τ 1 s| ≤ M1 + pExp * Um := by
      refine ab_add hV1 ?_; simpa using hUk 1
    have hV2 := hVk 2; have hV3 := hVk 3; have hV4 := hVk 4
    have T1 : |A2j3 fun k => Vk B τ k s| ≤ a 3 * M1 ^ 3 + 3 * (a 2 * M1 * (|zJ B τ' τ 2 s| + pExp ^ 2 * Um))
        + a 1 * (|zJ B τ' τ 3 s| + pExp ^ 3 * Um) := by
      unfold A2j3
      exact ab_add (ab_add (ab_mul ha3 (ab_pow hV1 3)) (ab_cmul (by norm_num) (ab_mul (ab_mul ha2 hV1) hV2)))
        (ab_mul ha1 hV3)
    have T2 := ab_mul (ab_add (ab_add (ab_mul hb3 (ab_pow hV1 3)) (ab_cmul (by norm_num : (0 : ℝ) ≤ 3)
      (ab_mul (ab_mul hb2 hV1) hV2))) (ab_mul hb1 hV3)) hV1U
    have T3 := ab_cmul (by norm_num : (0 : ℝ) ≤ 3) (ab_mul (ab_add (ab_mul hb2 (ab_pow hV1 2)) (ab_mul hb1 hV2))
      (ab_add hV2 (hUk 2)))
    have T4 := ab_cmul (by norm_num : (0 : ℝ) ≤ 3) (ab_mul (ab_mul hb1 hV1) (ab_add hV3 (hUk 3)))
    have T5 := ab_mul hb0 (ab_add hV4 (hUk 4))
    rw [A1_jet3 h hτ hs]
    unfold A1j3
    have T1' : |-(A2j3 fun k => Vk B τ k s)| ≤ a 3 * M1 ^ 3 + 3 * (a 2 * M1 * (|zJ B τ' τ 2 s| + pExp ^ 2 * Um))
        + a 1 * (|zJ B τ' τ 3 s| + pExp ^ 3 * Um) := by rw [abs_neg]; exact T1
    refine (ab_add (ab_add (ab_add (ab_add T1' T2) T3) T4) T5).trans (le_of_eq ?_)
    unfold Ab13 At13z2 At13z3 At13z4 At13z22; ring
  · -- A₂‴
    have hV2 := hVk 2; have hV3 := hVk 3
    rw [A2_jet3 h hτ hs]
    unfold A2j3
    refine (ab_add (ab_add (ab_mul ha3 (ab_pow hV1 3)) (ab_cmul (by norm_num) (ab_mul (ab_mul ha2 hV1) hV2)))
      (ab_mul ha1 hV3)).trans (le_of_eq ?_)
    unfold Ab23 At23z2 At23z3; ring

/-! ### The order-4 sups of the four boxes (`NumFabL2` literals) -/

def Fa4C : ℝ := 7.2000097155571e1
def Fb4C : ℝ := 2.0635743236542e2
def Fa4S : ℝ := 7.2000180244446e1
def Fb4S : ℝ := 2.489495792389e2
def Fa4O : ℝ := 7.200200021267e1
def Fb4O : ℝ := 2.7069260835648e2
def Fa4R : ℝ := 7.200002000046e1
def Fb4R : ℝ := 1.0491266381741e2

theorem sups4_C (hF : NumD1L2.NumFabL2) : Sups4 (11 / 100) Fa4C Fb4C := fun q hq => ⟨hF.core_a4 q hq, hF.core_b4 q hq⟩
theorem sups4_S (hF : NumD1L2.NumFabL2) : Sups4 (3 / 20) Fa4S Fb4S := fun q hq => ⟨hF.seg_a4 q hq, hF.seg_b4 q hq⟩
theorem sups4_O (hF : NumD1L2.NumFabL2) : Sups4 (1 / 2) Fa4O Fb4O := fun q hq => ⟨hF.O_a4 q hq, hF.O_b4 q hq⟩
theorem sups4_R (hF : NumD1L2.NumFabL2) : Sups4 (1 / 20) Fa4R Fb4R := fun q hq => ⟨hF.ramp_a4 q hq, hF.ramp_b4 q hq⟩

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.B.coef_bounds2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms coef_bounds2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.B.A0_jet3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms A0_jet3

end CWFlow.Hairclip.Step3.SA.D1.PW2.B
