import CWFlow.Hairclip.SAD1.Jets

/-!
# WP-23a unit U5 (first part): cutoff calculus of the weight `Ξ = ω η_A²`

Design `writeup/lean_wp/WP23a_DESIGN/DESIGN_D1.md` §2.6 (`rem_jets`), §2.4 (the flux vanishes at both ends).
Text `SA:55–60` (`lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`): `ω = 28/y`, `η_A = η_in η_o`,
`η_in = S(t)`, `y = 14·2^t`, `η_o = 1 − S(t′)`, `y = 350·2^{t′}`; `S` the quintic smoothstep (`LemmaO.sstep`).

In `s = ln y`: `t = (s − ln 14)/ln 2`, `t′ = (s − ln 350)/ln 2` (`ln 2` kept symbolic), `η(s) = η_A(e^s)`, and
`Ξ = wA = ω η²` (the weight of `energyA`). Proved here, for every `s` (no break points: `S ∈ C²`):

* `etaA_exp`: `η_A(e^s) = S(t)(1 − S(t′))`; the jets `eta1`, `eta2` with `HasDerivAt`;
* `Xi0 = wA`, `Xi1`, `Xi2` with `D Ξ_m = Ξ_{m+1}` (`m ≤ 1`), in the form of the design,
  `Ξ^{(m)} = (−1)^m Ξ + ω·rem_m`, `rem₁ = 2ηη′`, `rem₂ = −4ηη′ + 2η′² + 2ηη″` (`Xi1_eq`, `Xi2_eq`);
* `Xi_end_14`, `Xi_end_700`: `Ξ₀ = Ξ₁ = Ξ₂ = 0` at `s = ln 14` and `s = ln 700`, so every flux `Φ_j` (each monomial
  carries one factor `Ξ_m`, `m ≤ 2`; U0 §6) vanishes at both ends of the `s`-interval;
* `rem_core`: `η = 1`, `η′ = η″ = 0` on `[ln 28, ln 350]`, so `Ξ_m = (−1)^m ω` there (no cutoff terms on the core).

`Ξ₃` (only in `C_{j,j+1}`, U0 §6) is not treated here: it exists off `{ln 14, ln 28, ln 350, ln 700}` only.
-/

open Set Real Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Cut

open LemmaO (sstep sstep1 sstep2 hasDerivAt_sstep hasDerivAt_sstep1 continuous_sstep1 continuous_sstep2)

/-- `t = (s − ln 14)/ln 2`. -/
def tin (s : ℝ) : ℝ := (s - Real.log 14) / Real.log 2
/-- `t′ = (s − ln 350)/ln 2`. -/
def tout (s : ℝ) : ℝ := (s - Real.log 350) / Real.log 2

/-- `η(s) = S(t)(1 − S(t′))`. -/
def eta (s : ℝ) : ℝ := sstep (tin s) * (1 - sstep (tout s))
/-- `η′`. -/
def eta1 (s : ℝ) : ℝ :=
  sstep1 (tin s) / Real.log 2 * (1 - sstep (tout s)) - sstep (tin s) * (sstep1 (tout s) / Real.log 2)
/-- `η″`. -/
def eta2 (s : ℝ) : ℝ :=
  sstep2 (tin s) / Real.log 2 ^ 2 * (1 - sstep (tout s))
    - 2 * (sstep1 (tin s) / Real.log 2) * (sstep1 (tout s) / Real.log 2)
    - sstep (tin s) * (sstep2 (tout s) / Real.log 2 ^ 2)

/-- `ω = 28 e^{−s}`. -/
def om (s : ℝ) : ℝ := 28 * Real.exp (-s)

/-- `rem₁ = 2ηη′`. -/
def rem1 (s : ℝ) : ℝ := 2 * eta s * eta1 s
/-- `rem₂ = −4ηη′ + 2η′² + 2ηη″`. -/
def rem2 (s : ℝ) : ℝ := -4 * eta s * eta1 s + 2 * eta1 s ^ 2 + 2 * eta s * eta2 s

/-- `Ξ′ = −Ξ + ω rem₁`. -/
def Xi1 (s : ℝ) : ℝ := -(om s * eta s ^ 2) + om s * rem1 s
/-- `Ξ″ = Ξ + ω rem₂`. -/
def Xi2 (s : ℝ) : ℝ := om s * eta s ^ 2 + om s * rem2 s

theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem etaA_exp (s : ℝ) : etaA (Real.exp s) = eta s := by
  have h14 : Real.log (Real.exp s / 14) = s - Real.log 14 := by
    rw [Real.log_div (Real.exp_pos s).ne' (by norm_num), Real.log_exp]
  have h350 : Real.log (Real.exp s / 350) = s - Real.log 350 := by
    rw [Real.log_div (Real.exp_pos s).ne' (by norm_num), Real.log_exp]
  simp only [etaA, etaIn, etaOut, eta, tin, tout, h14, h350]

theorem wA_eq (s : ℝ) : wA s = om s * eta s ^ 2 := by
  simp only [wA, om, etaA_exp, Real.exp_neg, div_eq_mul_inv]

theorem hasDerivAt_tin (s : ℝ) : HasDerivAt tin (1 / Real.log 2) s := by
  exact ((hasDerivAt_id s).sub_const (Real.log 14)).div_const (Real.log 2)

theorem hasDerivAt_tout (s : ℝ) : HasDerivAt tout (1 / Real.log 2) s := by
  exact ((hasDerivAt_id s).sub_const (Real.log 350)).div_const (Real.log 2)

theorem hasDerivAt_eta (s : ℝ) : HasDerivAt eta (eta1 s) s := by
  have a := (hasDerivAt_sstep (tin s)).comp s (hasDerivAt_tin s)
  have b := (hasDerivAt_sstep (tout s)).comp s (hasDerivAt_tout s)
  have := a.mul (b.const_sub 1)
  refine this.congr_deriv ?_
  simp only [eta1, Function.comp]; ring

theorem hasDerivAt_eta1 (s : ℝ) : HasDerivAt eta1 (eta2 s) s := by
  have a := (hasDerivAt_sstep (tin s)).comp s (hasDerivAt_tin s)
  have b := (hasDerivAt_sstep (tout s)).comp s (hasDerivAt_tout s)
  have a1 := (hasDerivAt_sstep1 (tin s)).comp s (hasDerivAt_tin s)
  have b1 := (hasDerivAt_sstep1 (tout s)).comp s (hasDerivAt_tout s)
  have := ((a1.div_const (Real.log 2)).mul (b.const_sub 1)).sub (a.mul (b1.div_const (Real.log 2)))
  refine this.congr_deriv ?_
  simp only [eta2, Function.comp]; ring

theorem hasDerivAt_om (s : ℝ) : HasDerivAt om (-om s) s := by
  have := ((hasDerivAt_neg s).exp).const_mul (28 : ℝ)
  exact this.congr_deriv (by simp only [om]; ring)

/-- `D Ξ₀ = Ξ₁` (`Ξ₀ = wA`). -/
theorem hasDerivAt_Xi0 (s : ℝ) : HasDerivAt wA (Xi1 s) s := by
  have h := (hasDerivAt_om s).mul ((hasDerivAt_eta s).mul (hasDerivAt_eta s))
  have e : wA = fun s => om s * (eta s * eta s) := funext fun y => by rw [wA_eq]; ring
  rw [e]
  refine h.congr_deriv ?_
  simp only [Xi1, rem1, Pi.mul_apply]; ring

/-- `D Ξ₁ = Ξ₂`. -/
theorem hasDerivAt_Xi1 (s : ℝ) : HasDerivAt Xi1 (Xi2 s) s := by
  have ho := hasDerivAt_om s
  have he := hasDerivAt_eta s
  have he1 := hasDerivAt_eta1 s
  have h := ((ho.mul (he.mul he)).neg).add (ho.mul ((he.const_mul 2).mul he1))
  have e : Xi1 = fun s => -(om s * (eta s * eta s)) + om s * (2 * eta s * eta1 s) := by
    funext y; simp only [Xi1, rem1]; ring
  rw [e]
  refine h.congr_deriv ?_
  simp only [Xi2, rem2, Pi.mul_apply]; ring

theorem continuous_Xi1 : Continuous Xi1 := continuous_iff_continuousAt.2 fun s => (hasDerivAt_Xi1 s).continuousAt

theorem continuous_eta : Continuous eta := continuous_iff_continuousAt.2 fun s => (hasDerivAt_eta s).continuousAt
theorem continuous_eta1 : Continuous eta1 :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_eta1 s).continuousAt

theorem continuous_eta2 : Continuous eta2 := by
  have ht : Continuous tin := continuous_iff_continuousAt.2 fun s => (hasDerivAt_tin s).continuousAt
  have hu : Continuous tout := continuous_iff_continuousAt.2 fun s => (hasDerivAt_tout s).continuousAt
  have hs := LemmaO.contDiff_sstep.continuous
  unfold eta2
  have := continuous_sstep1; have := continuous_sstep2
  fun_prop

theorem continuous_om : Continuous om := by unfold om; fun_prop

theorem continuous_Xi2 : Continuous Xi2 := by
  unfold Xi2 rem2
  have := continuous_om; have := continuous_eta; have := continuous_eta1; have := continuous_eta2
  fun_prop

/-! ### End values -/

theorem sstep_zero : sstep 0 = 0 := by simp [sstep, LemmaO.clamp01, LemmaO.sPoly]
theorem sstep1_zero : sstep1 0 = 0 := by simp [sstep1, LemmaO.clamp01, LemmaO.sPoly1]
theorem sstep2_zero : sstep2 0 = 0 := by simp [sstep2, LemmaO.clamp01, LemmaO.sPoly2]
theorem sstep_one : sstep 1 = 1 := by norm_num [sstep, LemmaO.clamp01, LemmaO.sPoly]
theorem sstep1_one : sstep1 1 = 0 := by norm_num [sstep1, LemmaO.clamp01, LemmaO.sPoly1]
theorem sstep2_one : sstep2 1 = 0 := by norm_num [sstep2, LemmaO.clamp01, LemmaO.sPoly2]

theorem tin_14 : tin (Real.log 14) = 0 := by simp [tin]
theorem tout_700 : tout (Real.log 700) = 1 := by
  have h : Real.log 700 - Real.log 350 = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [tout, h, div_self log2_pos.ne']

theorem eta_14 : eta (Real.log 14) = 0 ∧ eta1 (Real.log 14) = 0 ∧ eta2 (Real.log 14) = 0 := by
  simp only [eta, eta1, eta2, tin_14, sstep_zero, sstep1_zero, sstep2_zero]
  refine ⟨by ring, by ring, by ring⟩

theorem eta_700 : eta (Real.log 700) = 0 ∧ eta1 (Real.log 700) = 0 ∧ eta2 (Real.log 700) = 0 := by
  simp only [eta, eta1, eta2, tout_700, sstep_one, sstep1_one, sstep2_one]
  refine ⟨by ring, by ring, by ring⟩

/-- **`Ξ₀ = Ξ₁ = Ξ₂ = 0` at `s = ln 14`.** -/
theorem Xi_end_14 : wA (Real.log 14) = 0 ∧ Xi1 (Real.log 14) = 0 ∧ Xi2 (Real.log 14) = 0 := by
  obtain ⟨h0, h1, h2⟩ := eta_14
  refine ⟨by rw [wA_eq, h0]; ring, by simp only [Xi1, rem1, h0, h1]; ring, by simp only [Xi2, rem2, h0, h1, h2]; ring⟩

/-- **`Ξ₀ = Ξ₁ = Ξ₂ = 0` at `s = ln 700`.** -/
theorem Xi_end_700 : wA (Real.log 700) = 0 ∧ Xi1 (Real.log 700) = 0 ∧ Xi2 (Real.log 700) = 0 := by
  obtain ⟨h0, h1, h2⟩ := eta_700
  refine ⟨by rw [wA_eq, h0]; ring, by simp only [Xi1, rem1, h0, h1]; ring, by simp only [Xi2, rem2, h0, h1, h2]; ring⟩

/-! ### The core: no cutoff terms -/

theorem tin_ge_one {s : ℝ} (hs : Real.log 28 ≤ s) : 1 ≤ tin s := by
  have h : Real.log 28 - Real.log 14 = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [tin, le_div_iff₀ log2_pos, one_mul]; linarith

theorem tout_le_zero {s : ℝ} (hs : s ≤ Real.log 350) : tout s ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith) log2_pos.le

theorem sstep_ge_one {σ : ℝ} (h : 1 ≤ σ) : sstep σ = 1 := by
  simp [sstep, LemmaO.clamp01_of_one_le h, LemmaO.sPoly]; norm_num
theorem sstep1_ge_one {σ : ℝ} (h : 1 ≤ σ) : sstep1 σ = 0 := by
  simp [sstep1, LemmaO.clamp01_of_one_le h, LemmaO.sPoly1]
theorem sstep2_ge_one {σ : ℝ} (h : 1 ≤ σ) : sstep2 σ = 0 := by
  simp [sstep2, LemmaO.clamp01_of_one_le h, LemmaO.sPoly2]
theorem sstep_le_zero {σ : ℝ} (h : σ ≤ 0) : sstep σ = 0 := by
  simp [sstep, LemmaO.clamp01_of_nonpos h, LemmaO.sPoly]
theorem sstep1_le_zero {σ : ℝ} (h : σ ≤ 0) : sstep1 σ = 0 := by
  simp [sstep1, LemmaO.clamp01_of_nonpos h, LemmaO.sPoly1]
theorem sstep2_le_zero {σ : ℝ} (h : σ ≤ 0) : sstep2 σ = 0 := by
  simp [sstep2, LemmaO.clamp01_of_nonpos h, LemmaO.sPoly2]

/-- **On the core `[ln 28, ln 350]`: `η = 1`, `η′ = η″ = 0`, hence `rem₁ = rem₂ = 0` and `Ξ_m = (−1)^m ω`.** -/
theorem rem_core {s : ℝ} (h1 : Real.log 28 ≤ s) (h2 : s ≤ Real.log 350) :
    eta s = 1 ∧ eta1 s = 0 ∧ eta2 s = 0 ∧ wA s = om s ∧ Xi1 s = -om s ∧ Xi2 s = om s := by
  have a := tin_ge_one h1; have b := tout_le_zero h2
  have e0 : eta s = 1 := by simp only [eta, sstep_ge_one a, sstep_le_zero b]; ring
  have e1 : eta1 s = 0 := by simp only [eta1, sstep1_ge_one a, sstep_le_zero b, sstep1_le_zero b]; ring
  have e2 : eta2 s = 0 := by
    simp only [eta2, sstep2_ge_one a, sstep1_ge_one a, sstep_ge_one a, sstep_le_zero b, sstep1_le_zero b,
      sstep2_le_zero b]; ring
  refine ⟨e0, e1, e2, by rw [wA_eq, e0]; ring, by simp only [Xi1, rem1, e0, e1]; ring,
    by simp only [Xi2, rem2, e0, e1, e2]; ring⟩

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Cut.hasDerivAt_Xi1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_Xi1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Cut.Xi_end_700' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Xi_end_700
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Cut.rem_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rem_core

end CWFlow.Hairclip.Step3.SA.D1.Cut
