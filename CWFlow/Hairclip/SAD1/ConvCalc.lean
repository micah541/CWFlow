import CWFlow.Hairclip.SAD1.ConvStatement2

/-!
# WP-23a unit U7, proof part 1: generic tools for the conversion lemma

Records `writeup/lean_wp/G1_FIX/`. Used by `ConvCore.lean` (proof of `ConvCoreStatement`).

* `Dom a b μ f N`: "`‖f‖_{L²(μ; (a,b])} ≤ N`" in a **domination form** that needs neither measurability nor
  integrability of `μ` or `f`: for every `N′ > N` there is an integrable `g ≥ μ f²` on `(a, b]` with `∫ g ≤ N′²`.
  This is what the review asks for (REVIEW_G1 F-3: `β` and `χ` are arbitrary functions; only the bounding functions
  have to be integrable). Calculus: `dom_of_le`, `dom_mono`, `dom_congr`, `dom_zero`, `dom_add` (Minkowski),
  `dom_smul` (bounded coefficient), `dom_sum`, and the final integral bound `integral_le_of_dom` with
  `(a + b)² ≤ (1 + η)a² + (1 + η⁻¹)b²`.
* weighted Cauchy–Schwarz `(Σ wᵢxᵢ)² ≤ (Σ wᵢ)(Σ wᵢxᵢ²)`;
* Stirling form of `D^j = (σ d/dσ)^j`, `j ≤ 3`: `sDer j f (ln σ) = Σ_m S(j, m) σ^m f^{(m)}(σ)` (`sDer_stir`);
* Leibniz and additivity for `sDer` (`sDer_mul`, `sDer_add`);
* `ζ > 0` on `(xIR0, xOR1)` (`zeta_pos`).
-/

open Set Real MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Conv

/-! ### Elementary inequalities -/

/-- `(x + y)² ≤ (1 + t)x² + (1 + t⁻¹)y²`, `t > 0`. -/
theorem young_sq (x y : ℝ) {t : ℝ} (ht : 0 < t) : (x + y) ^ 2 ≤ (1 + t) * x ^ 2 + (1 + t⁻¹) * y ^ 2 := by
  have h0 : 0 ≤ (t * x - y) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  have e : (t * x - y) ^ 2 / t = t * x ^ 2 - 2 * (x * y) + t⁻¹ * y ^ 2 := by
    field_simp
    ring
  nlinarith [e, h0]

/-- Weighted Cauchy–Schwarz: `(Σ wᵢxᵢ)² ≤ (Σ wᵢ)(Σ wᵢxᵢ²)` for `wᵢ ≥ 0`. -/
theorem sq_sum_le_weighted {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * x i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * x i ^ 2 :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))

/-! ### Domination calculus -/

/-- **Weighted `L²` bound in domination form** on `(a, b]`. -/
def Dom (a b : ℝ) (μ f : ℝ → ℝ) (N : ℝ) : Prop :=
  ∀ N' : ℝ, N < N' → ∃ g : ℝ → ℝ, IntervalIntegrable g volume a b ∧
    (∀ σ ∈ Ioc a b, μ σ * f σ ^ 2 ≤ g σ) ∧ (∫ σ in a..b, g σ) ≤ N' ^ 2

theorem dom_of_le {a b : ℝ} {μ f h : ℝ → ℝ} {N : ℝ} (hN : 0 ≤ N)
    (hpt : ∀ σ ∈ Ioc a b, μ σ * f σ ^ 2 ≤ h σ) (hi : IntervalIntegrable h volume a b)
    (hI : (∫ σ in a..b, h σ) ≤ N ^ 2) : Dom a b μ f N := fun _ hN' =>
  ⟨h, hi, hpt, hI.trans (pow_le_pow_left₀ hN hN'.le 2)⟩

theorem dom_mono {a b : ℝ} {μ f : ℝ → ℝ} {N M : ℝ} (hNM : N ≤ M) (h : Dom a b μ f N) : Dom a b μ f M :=
  fun N' hN' => h N' (hNM.trans_lt hN')

theorem dom_congr {a b : ℝ} {μ f f' : ℝ → ℝ} {N : ℝ} (he : ∀ σ ∈ Ioc a b, f σ = f' σ) (h : Dom a b μ f N) :
    Dom a b μ f' N := by
  intro N' hN'
  obtain ⟨g, hi, hp, hI⟩ := h N' hN'
  exact ⟨g, hi, fun σ hσ => by rw [← he σ hσ]; exact hp σ hσ, hI⟩

theorem dom_zero (a b : ℝ) (μ : ℝ → ℝ) : Dom a b μ (fun _ => 0) 0 :=
  fun N' _ => ⟨fun _ => 0, intervalIntegrable_const, fun σ _ => by simp, by simp; positivity⟩

/-- **Minkowski** in domination form. -/
theorem dom_add {a b : ℝ} {μ f g : ℝ → ℝ} {N M : ℝ} (hμ : ∀ σ ∈ Ioc a b, 0 ≤ μ σ) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hf : Dom a b μ f N) (hg : Dom a b μ g M) : Dom a b μ (fun σ => f σ + g σ) (N + M) := by
  intro N'' hN''
  set δ := (N'' - (N + M)) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨g1, hi1, hp1, hI1⟩ := hf (N + δ) (by linarith)
  obtain ⟨g2, hi2, hp2, hI2⟩ := hg (M + δ) (by linarith)
  have hA : 0 < N + δ := by linarith
  have hB : 0 < M + δ := by linarith
  set t := (M + δ) / (N + δ) with ht
  have ht0 : 0 < t := div_pos hB hA
  refine ⟨fun σ => (1 + t) * g1 σ + (1 + t⁻¹) * g2 σ, (hi1.const_mul _).add (hi2.const_mul _), ?_, ?_⟩
  · intro σ hσ
    have hy := young_sq (f σ) (g σ) ht0
    have h1 : 0 ≤ 1 + t := by linarith
    have h2 : 0 ≤ 1 + t⁻¹ := by have := inv_pos.2 ht0; linarith
    calc μ σ * (f σ + g σ) ^ 2 ≤ μ σ * ((1 + t) * f σ ^ 2 + (1 + t⁻¹) * g σ ^ 2) :=
          mul_le_mul_of_nonneg_left hy (hμ σ hσ)
      _ = (1 + t) * (μ σ * f σ ^ 2) + (1 + t⁻¹) * (μ σ * g σ ^ 2) := by ring
      _ ≤ (1 + t) * g1 σ + (1 + t⁻¹) * g2 σ :=
          add_le_add (mul_le_mul_of_nonneg_left (hp1 σ hσ) h1) (mul_le_mul_of_nonneg_left (hp2 σ hσ) h2)
  · rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have h1 : 0 ≤ 1 + t := by linarith
    have h2 : 0 ≤ 1 + t⁻¹ := by have := inv_pos.2 ht0; linarith
    calc (1 + t) * (∫ σ in a..b, g1 σ) + (1 + t⁻¹) * (∫ σ in a..b, g2 σ)
        ≤ (1 + t) * (N + δ) ^ 2 + (1 + t⁻¹) * (M + δ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hI1 h1) (mul_le_mul_of_nonneg_left hI2 h2)
      _ = ((N + δ) + (M + δ)) ^ 2 := by
          rw [ht]; field_simp; ring
      _ = N'' ^ 2 := by congr 1; rw [hδ]; ring

/-- A coefficient bounded by `C` multiplies the bound by `C`. -/
theorem dom_smul {a b : ℝ} {μ c f : ℝ → ℝ} {C N : ℝ} (hμ : ∀ σ ∈ Ioc a b, 0 ≤ μ σ) (hC : 0 ≤ C)
    (hc : ∀ σ ∈ Ioc a b, |c σ| ≤ C) (hf : Dom a b μ f N) : Dom a b μ (fun σ => c σ * f σ) (C * N) := by
  intro N'' hN''
  rcases hC.eq_or_lt with hC0 | hCpos
  · refine ⟨fun _ => 0, intervalIntegrable_const, fun σ hσ => ?_, by simp; positivity⟩
    have h := hc σ hσ
    rw [← hC0] at h
    have : c σ = 0 := abs_nonpos_iff.mp h
    simp [this]
  · have hlt : N < N'' / C := by rw [lt_div_iff₀ hCpos]; linarith [mul_comm C N]
    obtain ⟨g, hi, hp, hI⟩ := hf (N'' / C) hlt
    refine ⟨fun σ => C ^ 2 * g σ, hi.const_mul _, fun σ hσ => ?_, ?_⟩
    · have h1 : c σ ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc σ hσ) 2
      have h2 : 0 ≤ μ σ * f σ ^ 2 := mul_nonneg (hμ σ hσ) (sq_nonneg _)
      calc μ σ * (c σ * f σ) ^ 2 = c σ ^ 2 * (μ σ * f σ ^ 2) := by ring
        _ ≤ C ^ 2 * (μ σ * f σ ^ 2) := mul_le_mul_of_nonneg_right h1 h2
        _ ≤ C ^ 2 * g σ := mul_le_mul_of_nonneg_left (hp σ hσ) (sq_nonneg _)
    · rw [intervalIntegral.integral_const_mul]
      calc C ^ 2 * (∫ σ in a..b, g σ) ≤ C ^ 2 * (N'' / C) ^ 2 := mul_le_mul_of_nonneg_left hI (sq_nonneg _)
        _ = N'' ^ 2 := by field_simp

/-- Minkowski for a finite sum. -/
theorem dom_sum {a b : ℝ} {μ : ℝ → ℝ} (hμ : ∀ σ ∈ Ioc a b, 0 ≤ μ σ) {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (N : ι → ℝ) (hN : ∀ i ∈ s, 0 ≤ N i) (h : ∀ i ∈ s, Dom a b μ (f i) (N i)) :
    Dom a b μ (fun σ => ∑ i ∈ s, f i σ) (∑ i ∈ s, N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dom_zero a b μ
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact dom_add hμ (hN j (Finset.mem_insert_self j s))
      (Finset.sum_nonneg fun i hi => hN i (Finset.mem_insert_of_mem hi))
      (h j (Finset.mem_insert_self j s))
      (ih (fun i hi => hN i (Finset.mem_insert_of_mem hi)) fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `∫ q ≤ ∫ G` for `0 ≤ q ≤ G` on `(a, b]`, `G` integrable (no integrability of `q` needed). -/
theorem integral_le_of_nonneg_le {a b : ℝ} (hab : a ≤ b) {q G : ℝ → ℝ} (hG : IntervalIntegrable G volume a b)
    (h : ∀ σ ∈ Ioc a b, 0 ≤ q σ ∧ q σ ≤ G σ) : (∫ σ in a..b, q σ) ≤ ∫ σ in a..b, G σ := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact integral_mono_of_nonneg
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun σ hσ => (h σ hσ).1))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hG)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun σ hσ => (h σ hσ).2))

/-- **The final step**: `∫ q ≤ (1 + η)N² + (1 + η⁻¹)M²` for `0 ≤ q ≤ μ(f + g)²` with `‖f‖ ≤ N`, `‖g‖ ≤ M`. -/
theorem integral_le_of_dom {a b : ℝ} (hab : a ≤ b) {μ f g q : ℝ → ℝ} {N M η : ℝ} (hη : 0 < η)
    (hμ : ∀ σ ∈ Ioc a b, 0 ≤ μ σ) (hq : ∀ σ ∈ Ioc a b, 0 ≤ q σ ∧ q σ ≤ μ σ * (f σ + g σ) ^ 2)
    (hf : Dom a b μ f N) (hg : Dom a b μ g M) :
    (∫ σ in a..b, q σ) ≤ (1 + η) * N ^ 2 + (1 + η⁻¹) * M ^ 2 := by
  have h1 : 0 ≤ 1 + η := by linarith
  have h2 : 0 ≤ 1 + η⁻¹ := by have := inv_pos.2 hη; linarith
  have key : ∀ δ : ℝ, 0 < δ → (∫ σ in a..b, q σ) ≤ (1 + η) * (N + δ) ^ 2 + (1 + η⁻¹) * (M + δ) ^ 2 := by
    intro δ hδ
    obtain ⟨g1, hi1, hp1, hI1⟩ := hf (N + δ) (by linarith)
    obtain ⟨g2, hi2, hp2, hI2⟩ := hg (M + δ) (by linarith)
    have hG : IntervalIntegrable (fun σ => (1 + η) * g1 σ + (1 + η⁻¹) * g2 σ) volume a b :=
      (hi1.const_mul _).add (hi2.const_mul _)
    refine (integral_le_of_nonneg_le hab hG fun σ hσ => ⟨(hq σ hσ).1, ?_⟩).trans ?_
    · have hy := young_sq (f σ) (g σ) hη
      calc q σ ≤ μ σ * (f σ + g σ) ^ 2 := (hq σ hσ).2
        _ ≤ μ σ * ((1 + η) * f σ ^ 2 + (1 + η⁻¹) * g σ ^ 2) := mul_le_mul_of_nonneg_left hy (hμ σ hσ)
        _ = (1 + η) * (μ σ * f σ ^ 2) + (1 + η⁻¹) * (μ σ * g σ ^ 2) := by ring
        _ ≤ (1 + η) * g1 σ + (1 + η⁻¹) * g2 σ :=
            add_le_add (mul_le_mul_of_nonneg_left (hp1 σ hσ) h1) (mul_le_mul_of_nonneg_left (hp2 σ hσ) h2)
    · rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hI1 h1) (mul_le_mul_of_nonneg_left hI2 h2)
  have hcont : Continuous fun δ : ℝ => (1 + η) * (N + δ) ^ 2 + (1 + η⁻¹) * (M + δ) ^ 2 := by fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)
  simpa using this

/-! ### Calculus for `D = σ d/dσ` -/

/-- Jets of a `C³` function on an open set. -/
theorem hasDerivAt_iD {u : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hu : ContDiffOn ℝ 3 u O) {y : ℝ} (hy : y ∈ O)
    {j : ℕ} (hj : j < 3) : HasDerivAt (iteratedDeriv j u) (iteratedDeriv (j + 1) u y) y := by
  have hd : DifferentiableOn ℝ (iteratedDerivWithin j u O) O :=
    hu.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj) hO.uniqueDiffOn
  have heq : iteratedDerivWithin j u O =ᶠ[𝓝 y] iteratedDeriv j u :=
    Filter.eventuallyEq_of_mem (hO.mem_nhds hy) (iteratedDerivWithin_of_isOpen hO)
  have hda : DifferentiableAt ℝ (iteratedDeriv j u) y :=
    ((hd y hy).differentiableAt (hO.mem_nhds hy)).congr_of_eventuallyEq heq.symm
  rw [iteratedDeriv_succ]
  exact hda.hasDerivAt

theorem continuousOn_iD {u : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hu : ContDiffOn ℝ 3 u O) {j : ℕ}
    (hj : j ≤ 3) : ContinuousOn (iteratedDeriv j u) O :=
  (hu.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) hO.uniqueDiffOn).congr
    fun _ hx => (iteratedDerivWithin_of_isOpen hO hx).symm

/-- `d/ds [e^{(m+1)s} g(e^s)] = (m+1)e^{(m+1)s} g(e^s) + e^{(m+2)s} g′(e^s)`. -/
theorem hasDerivAt_expPow {g : ℝ → ℝ} {g' s : ℝ} (m : ℕ) (hg : HasDerivAt g g' (Real.exp s)) :
    HasDerivAt (fun s => Real.exp s ^ (m + 1) * g (Real.exp s))
      ((m + 1) * Real.exp s ^ (m + 1) * g (Real.exp s) + Real.exp s ^ (m + 2) * g') s := by
  have h1 := (Real.hasDerivAt_exp s).fun_pow (m + 1)
  have h2 : HasDerivAt (fun s => g (Real.exp s)) (g' * Real.exp s) s := hg.comp s (Real.hasDerivAt_exp s)
  exact (h1.fun_mul h2).congr_deriv (by rw [Nat.add_sub_cancel]; push_cast; ring)

/-- The Stirling formulas for `D, D², D³` in the variable `s = ln σ`. -/
def stirF1 (f : ℝ → ℝ) (s : ℝ) : ℝ := Real.exp s ^ (0 + 1) * iteratedDeriv 1 f (Real.exp s)
def stirF2 (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp s ^ (0 + 1) * iteratedDeriv 1 f (Real.exp s) + Real.exp s ^ (1 + 1) * iteratedDeriv 2 f (Real.exp s)
def stirF3 (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (Real.exp s ^ (0 + 1) * iteratedDeriv 1 f (Real.exp s) + 3 * (Real.exp s ^ (1 + 1) * iteratedDeriv 2 f (Real.exp s)))
    + Real.exp s ^ (2 + 1) * iteratedDeriv 3 f (Real.exp s)

/-- **Stirling form of `D^j`**, `j ≤ 3`: `sDer j f (ln σ) = Σ_m S(j,m) σ^m f^{(m)}(σ)` for `f ∈ C³` near `σ > 0`. -/
theorem sDer_stir {f : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ 3 f O) {σ : ℝ} (hσ : σ ∈ O)
    (hσ0 : 0 < σ) {j : ℕ} (hj : j ≤ 3) :
    sDer j f (Real.log σ) = ∑ m ∈ Finset.range (j + 1), stir j m * σ ^ m * iteratedDeriv m f σ := by
  have hO' : IsOpen (Real.exp ⁻¹' O) := hO.preimage Real.continuous_exp
  have d0 : ∀ y ∈ O, HasDerivAt f (iteratedDeriv 1 f y) y := fun y hy => by
    simpa using hasDerivAt_iD hO hf hy (j := 0) (by norm_num)
  have d1 : ∀ y ∈ O, HasDerivAt (iteratedDeriv 1 f) (iteratedDeriv 2 f y) y := fun y hy =>
    hasDerivAt_iD hO hf hy (j := 1) (by norm_num)
  have d2 : ∀ y ∈ O, HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f y) y := fun y hy =>
    hasDerivAt_iD hO hf hy (j := 2) (by norm_num)
  have D0 : ∀ s ∈ Real.exp ⁻¹' O, HasDerivAt (fun s => f (Real.exp s)) (stirF1 f s) s := fun s hs =>
    ((d0 _ hs).comp s (Real.hasDerivAt_exp s)).congr_deriv (by simp only [stirF1]; ring)
  have D1 : ∀ s ∈ Real.exp ⁻¹' O, HasDerivAt (stirF1 f) (stirF2 f s) s := fun s hs =>
    (hasDerivAt_expPow 0 (d1 _ hs)).congr_deriv (by simp only [stirF2]; push_cast; ring)
  have D2 : ∀ s ∈ Real.exp ⁻¹' O, HasDerivAt (stirF2 f) (stirF3 f s) s := fun s hs =>
    ((hasDerivAt_expPow 0 (d1 _ hs)).add (hasDerivAt_expPow 1 (d2 _ hs))).congr_deriv
      (by simp only [stirF3]; push_cast; ring)
  have I1 : EqOn (iteratedDeriv 1 fun s => f (Real.exp s)) (stirF1 f) (Real.exp ⁻¹' O) := fun s hs => by
    rw [iteratedDeriv_one]; exact (D0 s hs).deriv
  have I2 : EqOn (iteratedDeriv 2 fun s => f (Real.exp s)) (stirF2 f) (Real.exp ⁻¹' O) := fun s hs => by
    rw [iteratedDeriv_succ]
    have hev : (iteratedDeriv 1 fun s => f (Real.exp s)) =ᶠ[𝓝 s] stirF1 f :=
      Filter.eventuallyEq_of_mem (hO'.mem_nhds hs) I1
    rw [hev.deriv_eq]; exact (D1 s hs).deriv
  have I3 : EqOn (iteratedDeriv 3 fun s => f (Real.exp s)) (stirF3 f) (Real.exp ⁻¹' O) := fun s hs => by
    rw [iteratedDeriv_succ]
    have hev : (iteratedDeriv 2 fun s => f (Real.exp s)) =ᶠ[𝓝 s] stirF2 f :=
      Filter.eventuallyEq_of_mem (hO'.mem_nhds hs) I2
    rw [hev.deriv_eq]; exact (D2 s hs).deriv
  have hs : Real.log σ ∈ Real.exp ⁻¹' O := by rw [mem_preimage, Real.exp_log hσ0]; exact hσ
  have he : Real.exp (Real.log σ) = σ := Real.exp_log hσ0
  unfold sDer
  interval_cases j
  · simp [stir, he]
  · rw [I1 hs]; simp [stirF1, stir, Finset.sum_range_succ, he]
  · rw [I2 hs]; simp [stirF2, stir, Finset.sum_range_succ, he]
  · rw [I3 hs]; simp [stirF3, stir, Finset.sum_range_succ, he]; ring

/-- `C³` near `σ > 0` gives `C³` of `s ↦ f(e^s)` at `ln σ`. -/
theorem contDiffAt_comp_exp {f : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ 3 f O) {σ : ℝ}
    (hσ : σ ∈ O) (hσ0 : 0 < σ) : ContDiffAt ℝ 3 (fun s => f (Real.exp s)) (Real.log σ) := by
  have h1 : ContDiffAt ℝ 3 f (Real.exp (Real.log σ)) := by
    rw [Real.exp_log hσ0]; exact hf.contDiffAt (hO.mem_nhds hσ)
  exact h1.comp (Real.log σ) Real.contDiff_exp.contDiffAt

/-- **Leibniz for `D`**, `i ≤ 3`. -/
theorem sDer_mul {g v : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hg : ContDiffOn ℝ 3 g O) (hv : ContDiffOn ℝ 3 v O)
    {σ : ℝ} (hσ : σ ∈ O) (hσ0 : 0 < σ) {i : ℕ} (hi : i ≤ 3) :
    sDer i (fun x => g x * v x) (Real.log σ)
      = ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * sDer l g (Real.log σ) * sDer (i - l) v (Real.log σ) := by
  have hG : ContDiffAt ℝ i (fun s => g (Real.exp s)) (Real.log σ) :=
    (contDiffAt_comp_exp hO hg hσ hσ0).of_le (by exact_mod_cast hi)
  have hV : ContDiffAt ℝ i (fun s => v (Real.exp s)) (Real.log σ) :=
    (contDiffAt_comp_exp hO hv hσ hσ0).of_le (by exact_mod_cast hi)
  show iteratedDeriv i (fun s => g (Real.exp s) * v (Real.exp s)) (Real.log σ) = _
  rw [iteratedDeriv_fun_mul hG hV]
  rfl

/-- **Additivity of `D^j`**, `j ≤ 3`. -/
theorem sDer_add {f g : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ 3 f O) (hg : ContDiffOn ℝ 3 g O)
    {σ : ℝ} (hσ : σ ∈ O) (hσ0 : 0 < σ) {j : ℕ} (hj : j ≤ 3) :
    sDer j (fun x => f x + g x) (Real.log σ) = sDer j f (Real.log σ) + sDer j g (Real.log σ) := by
  have hF : ContDiffAt ℝ j (fun s => f (Real.exp s)) (Real.log σ) :=
    (contDiffAt_comp_exp hO hf hσ hσ0).of_le (by exact_mod_cast hj)
  have hG : ContDiffAt ℝ j (fun s => g (Real.exp s)) (Real.log σ) :=
    (contDiffAt_comp_exp hO hg hσ hσ0).of_le (by exact_mod_cast hj)
  show iteratedDeriv j (fun s => f (Real.exp s) + g (Real.exp s)) (Real.log σ) = _
  rw [iteratedDeriv_fun_add hF hG]
  rfl

/-- `D^j` sees only a neighbourhood. -/
theorem sDer_congr {f g : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (he : EqOn f g O) {σ : ℝ} (hσ : σ ∈ O)
    (hσ0 : 0 < σ) (j : ℕ) : sDer j f (Real.log σ) = sDer j g (Real.log σ) := by
  have hO' : IsOpen (Real.exp ⁻¹' O) := hO.preimage Real.continuous_exp
  have hs : Real.log σ ∈ Real.exp ⁻¹' O := by rw [mem_preimage, Real.exp_log hσ0]; exact hσ
  exact Filter.EventuallyEq.iteratedDeriv_eq j
    (Filter.eventuallyEq_of_mem (hO'.mem_nhds hs) fun s hs' => he hs')

/-! ### Stirling and Bell numbers -/

theorem bell_eq_sum {j : ℕ} (hj : j ≤ 3) : bell j = ∑ m ∈ Finset.range (j + 1), stir j m := by
  interval_cases j <;> simp [bell, stir, Finset.sum_range_succ] <;> norm_num

theorem stir_nonneg (j m : ℕ) : 0 ≤ stir j m := by
  unfold stir; split <;> norm_num

theorem bell_nonneg {j : ℕ} (hj : j ≤ 3) : 0 ≤ bell j := by
  rw [bell_eq_sum hj]; exact Finset.sum_nonneg fun m _ => stir_nonneg j m

/-- `convBase` in the uniform range form (the `m = 0` term of `k ≥ 1` has `S(k, 0) = 0`). -/
theorem convBase_eq_sum (a J : ℕ → ℝ) {j : ℕ} (hj : j ≤ 3) :
    convBase a J j = bell j * ∑ m ∈ Finset.range (j + 1), stir j m * a m * J m := by
  interval_cases j <;> simp [convBase, bell, stir, Finset.sum_range_succ, Finset.sum_Icc_succ_top]

/-! ### The cutoff `ζ` is positive inside -/

theorem smooth7_pos {t : ℝ} (ht : 0 < t) : 0 < smooth7 t := by
  unfold smooth7 smooth7Poly
  have h1 : 0 < min t 1 := lt_min ht one_pos
  have h2 : min t 1 ≤ 1 := min_le_right _ _
  rw [max_eq_right h1.le]
  set u := min t 1
  have hq : 0 < 35 - 84 * u + 70 * u ^ 2 - 20 * u ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20)
      (sq_nonneg (u - 5 / 4))) (by norm_num : (0 : ℝ) ≤ 11 / 4))]
  positivity

theorem zeta_pos {x : ℝ} (hx : x ∈ Ioo xIR0 xOR1) : 0 < Step3.zeta x := by
  unfold Step3.zeta
  exact mul_pos (smooth7_pos (by have := hx.1; linarith)) (smooth7_pos (by have := hx.2; linarith))

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Conv.dom_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dom_add
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Conv.integral_le_of_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms integral_le_of_dom
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Conv.sDer_stir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sDer_stir
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Conv.sDer_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sDer_mul
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Conv.zeta_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zeta_pos

end CWFlow.Hairclip.Step3.SA.D1.Conv
