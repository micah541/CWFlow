import CWFlow.Hairclip.SAD1.DivCut
import CWFlow.Hairclip.SAD1.Transport

/-!
# WP-23a: the level-`j` energy identity (`j = 0, 1`)

Design `writeup/lean_wp/WP23a_DESIGN/DESIGN_D1.md` §2.1–2.5; text `SA:117, 145–160, 205–206, 281–284`
(`lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`). Records `lean_wp/WP23a_L2/`.

At an interior time `τ ∈ (τ₁, τ′)`, with `z_k = ζ_k(τ, ·)` (`Jets.zeta`, within-jets on the closed rectangle):

  `d/dτ E^A_j = ∫ (−cΞ + cωrem₁ + (1 − 2j)Ξc_s) z_j²  +  Σ_{i ≤ 2} ∫ CZ_{j,i}(ε, Ξ, A_i-jets, z)  +  ∫ Ξ·2z_j ∂_s^jR`

(`energy_id_0`, `energy_id_1`; `Ξ = ωη_A²`, `ε = e^{−4s}`, `R = Rforc`, the quadratic forms `CZ_{j,i}` of
`DivAlg.lean` with the real cutoff `XiJ`). Ingredients:

* the coefficients `A_i` as functions on `[ln 14, ln 700]` built from **within**-derivatives of `V` (`A1W` uses
  `derivWithin V`), so that their jets `aJ i r = ∂^r_{within} A_i` are continuous on the closed interval
  (`jetOn_within`), and agree with `calG_decomp`'s two-sided forms inside (`calG_jets`);
* `Gj r = Σ_i (A_i z_i)^{(r)}` (Leibniz, `r ≤ 3`) and `lop_of_jets`: `L𝒢 = Gj 2 − 5Gj 1 + 6Gj 0` and
  `D(iteratedDeriv 2 𝒢) = Gj 3` inside;
* `zetaT0_eq`: `∂_τ z_0 = −c z_1 − ε L𝒢 + R` (uniqueness of the `τ`-derivative: `vA_hasDerivAt_t`, `u_equation`);
  `zetaT1_eq`: `∂_τ z_1 = ∂_s(∂_τ z_0)` (mixed partials, `zetaT_hasDerivAt_s`) computed from the same identity;
* `Rforc_contDiff`: `R` is `C^∞` in `s` (`∂_sR = deriv R`);
* the integrand identities (`ring`), `Cut.transport_id_j`, `Cut.divCut_j_i`.

Hypothesis: `SAHyp` and the slope equation with a fixed `cθ` (the form `SAHyp.slope` provides).
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1

open LemmaO (coefA coefB)
open Cut (JetOn XiJ epsF)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

/-! ### Generic jet lemmas -/

/-- Within-jets of a `C^∞` function on `[ln 14, ln 700]` form a `JetOn` family of every order. -/
theorem jetOn_within {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc lo hi)) (n : ℕ) :
    JetOn (fun k => iteratedDerivWithin k f (Icc lo hi)) n lo hi := by
  have hu := uniqueDiffOn_Icc log14_lt_log700
  refine ⟨fun k _ => hf.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) hu, fun k _ s hs => ?_⟩
  have hn : Icc lo hi ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hd := hf.differentiableOn_iteratedDerivWithin (m := k) (by exact_mod_cast ENat.natCast_lt_top k) hu s
    (Ioo_subset_Icc_self hs)
  have h1 := (hd.differentiableAt hn).hasDerivAt
  have e : iteratedDerivWithin (k + 1) f (Icc lo hi) s = deriv (iteratedDerivWithin k f (Icc lo hi)) s := by
    rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds hn]
  show HasDerivAt (iteratedDerivWithin k f (Icc lo hi)) (iteratedDerivWithin (k + 1) f (Icc lo hi) s) s
  rw [e]; exact h1

/-- If `g = G 0` on an open set and `D(G r) = G(r+1)` there (`r ≤ 2`), then `g′ = G 1`, `g″ = G 2` and
`D g″ = G 3` there. -/
theorem lop_of_jets {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (h0 : ∀ s ∈ O, g s = G 0 s)
    (hd : ∀ r < 3, ∀ s ∈ O, HasDerivAt (G r) (G (r + 1) s) s) :
    ∀ s ∈ O, deriv g s = G 1 s ∧ iteratedDeriv 2 g s = G 2 s ∧ HasDerivAt (iteratedDeriv 2 g) (G 3 s) s := by
  have e0 : ∀ s ∈ O, g =ᶠ[𝓝 s] G 0 := fun s hs =>
    Filter.eventually_of_mem (hO.mem_nhds hs) fun y hy => h0 y hy
  have d1 : ∀ s ∈ O, deriv g s = G 1 s := fun s hs => ((hd 0 (by norm_num) s hs).congr_of_eventuallyEq (e0 s hs)).deriv
  have e1 : ∀ s ∈ O, deriv g =ᶠ[𝓝 s] G 1 := fun s hs =>
    Filter.eventually_of_mem (hO.mem_nhds hs) fun y hy => d1 y hy
  have d2 : ∀ s ∈ O, iteratedDeriv 2 g s = G 2 s := fun s hs => by
    rw [iteratedDeriv_two_eq]
    exact ((hd 1 (by norm_num) s hs).congr_of_eventuallyEq (e1 s hs)).deriv
  have e2 : ∀ s ∈ O, iteratedDeriv 2 g =ᶠ[𝓝 s] G 2 := fun s hs =>
    Filter.eventually_of_mem (hO.mem_nhds hs) fun y hy => d2 y hy
  exact fun s hs => ⟨d1 s hs, d2 s hs, (hd 2 (by norm_num) s hs).congr_of_eventuallyEq (e2 s hs)⟩

/-- Leibniz jets of `a · z_{i+·}` to order 3: `P a z i r = (a z_i)^{(r)}`. -/
def P (a z : ℕ → ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => a 0 * z i
  | 1 => a 1 * z i + a 0 * z (i + 1)
  | 2 => a 2 * z i + 2 * a 1 * z (i + 1) + a 0 * z (i + 2)
  | 3 => a 3 * z i + 3 * a 2 * z (i + 1) + 3 * a 1 * z (i + 2) + a 0 * z (i + 3)
  | _ => 0

theorem hasDerivAt_P {a z : ℕ → ℝ → ℝ} {s : ℝ} (i : ℕ) (ha : ∀ k < 3, HasDerivAt (a k) (a (k + 1) s) s)
    (hz : ∀ k < i + 3, HasDerivAt (z k) (z (k + 1) s) s) (r : ℕ) (hr : r < 3) :
    HasDerivAt (fun t => P (fun k => a k t) (fun k => z k t) i r)
      (P (fun k => a k s) (fun k => z k s) i (r + 1)) s := by
  have a0 := ha 0 (by norm_num); have a1 := ha 1 (by norm_num); have a2 := ha 2 (by norm_num)
  have z0 := hz i (by omega); have z1 := hz (i + 1) (by omega); have z2 := hz (i + 2) (by omega)
  interval_cases r
  · show HasDerivAt (fun t => a 0 t * z i t) _ s
    exact (a0.mul z0).congr_deriv (by simp only [P])
  · show HasDerivAt (fun t => a 1 t * z i t + a 0 t * z (i + 1) t) _ s
    exact ((a1.mul z0).add (a0.mul z1)).congr_deriv (by simp only [P]; ring)
  · show HasDerivAt (fun t => a 2 t * z i t + 2 * a 1 t * z (i + 1) t + a 0 t * z (i + 2) t) _ s
    exact (((a2.mul z0).add ((a1.const_mul 2).mul z1)).add (a0.mul z2)).congr_deriv (by simp only [P]; ring)

/-! ### The coefficients `A_i` on the closed interval -/

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

theorem Vsl_smooth_Icc (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (Vsl B τ) (Icc lo hi) :=
  h.smooth.comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => ((τ, s) : ℝ × ℝ)).contDiffOn fun s hs => ⟨hτ, hs⟩

/-- `A₂ = 𝔞(V)`. -/
def A2W (B : BSData) (τ s : ℝ) : ℝ := coefA (Vsl B τ s)
/-- `A₁ = −𝔞(V) + 𝔟(V)(V_s + U_s)`, with the within-derivative of `V` (`U_s = pU`). -/
def A1W (B : BSData) (τ s : ℝ) : ℝ :=
  -coefA (Vsl B τ s) + coefB (Vsl B τ s) * (derivWithin (Vsl B τ) (Icc lo hi) s + pExp * Usl B τ s)
/-- `A₀ = Δ̄𝔞(U_ss − U_s) + Δ̄𝔟U_s²` (`U_s = pU`, `U_ss = p²U`). -/
def A0W (B : BSData) (τ s : ℝ) : ℝ :=
  Coef.A0pt (Usl B τ s) (pExp * Usl B τ s) (pExp ^ 2 * Usl B τ s) (Vsl B τ s)

/-- `A_i`, `i = 0, 1, 2`. -/
def AW (B : BSData) (τ : ℝ) : ℕ → ℝ → ℝ
  | 0 => A0W B τ
  | 1 => A1W B τ
  | _ => A2W B τ

/-- The jets `a_{i,r} = ∂^r_{within} A_i`. -/
def aJ (B : BSData) (τ : ℝ) (i r : ℕ) (s : ℝ) : ℝ := iteratedDerivWithin r (AW B τ i) (Icc lo hi) s

/-- The jets `z_k = ζ_k(τ, ·)`. -/
def zJ (B : BSData) (τ' τ : ℝ) (k : ℕ) (s : ℝ) : ℝ := zeta B τ' k (τ, s)

/-- `Gj r = Σ_i (A_i z_i)^{(r)}`. -/
def Gj (B : BSData) (τ' τ : ℝ) (r : ℕ) (s : ℝ) : ℝ :=
  P (fun k => aJ B τ 2 k s) (fun k => zJ B τ' τ k s) 2 r + P (fun k => aJ B τ 1 k s) (fun k => zJ B τ' τ k s) 1 r
    + P (fun k => aJ B τ 0 k s) (fun k => zJ B τ' τ k s) 0 r

/-- Generic: `Δ̄𝔞(U, V)`, `Δ̄𝔟(U, V)` are `C^∞` along `C^∞` paths (kept abstract in `U, V` so that elaboration never
unfolds `Usl`, a real power). -/
theorem comp2_contDiffOn {F : ℝ → ℝ → ℝ} {U V : ℝ → ℝ} {I : Set ℝ}
    (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 q.2) (hU : ContDiffOn ℝ ∞ U I) (hV : ContDiffOn ℝ ∞ V I) :
    ContDiffOn ℝ ∞ (fun s => F (U s) (V s)) I :=
  hF.comp_contDiffOn (hU.prodMk hV)

theorem dq_comp {U V : ℝ → ℝ} {I : Set ℝ} (hU : ContDiffOn ℝ ∞ U I) (hV : ContDiffOn ℝ ∞ V I) :
    ContDiffOn ℝ ∞ (fun s => Coef.dqA (U s) (V s)) I ∧ ContDiffOn ℝ ∞ (fun s => Coef.dqB (U s) (V s)) I :=
  ⟨comp2_contDiffOn (F := Coef.dqA) (Coef.contDiff_dqA.of_le le_top) hU hV,
    comp2_contDiffOn (F := Coef.dqB) (Coef.contDiff_dqB.of_le le_top) hU hV⟩

theorem dq_smooth (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (fun s => Coef.dqA (Usl B τ s) (Vsl B τ s)) (Icc lo hi) ∧
      ContDiffOn ℝ ∞ (fun s => Coef.dqB (Usl B τ s) (Vsl B τ s)) (Icc lo hi) :=
  dq_comp (Usl_contDiff B τ).contDiffOn (Vsl_smooth_Icc h hτ)

theorem A0W_smooth (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (A0W B τ) (Icc lo hi) := by
  obtain ⟨hq, hq'⟩ := dq_smooth h hτ
  have hU : ContDiffOn ℝ ∞ (Usl B τ) (Icc lo hi) := (Usl_contDiff B τ).contDiffOn
  have e : A0W B τ = fun s => Coef.dqA (Usl B τ s) (Vsl B τ s) * (pExp ^ 2 * Usl B τ s - pExp * Usl B τ s)
      + Coef.dqB (Usl B τ s) (Vsl B τ s) * (pExp * Usl B τ s) ^ 2 := by
    funext s; simp only [A0W, Coef.A0pt]
  rw [e]
  exact (hq.mul ((contDiffOn_const.mul hU).sub (contDiffOn_const.mul hU))).add
    (hq'.mul ((contDiffOn_const.mul hU).pow 2))

theorem A1W_smooth (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (A1W B τ) (Icc lo hi) := by
  have hV := Vsl_smooth_Icc h hτ
  have hU : ContDiffOn ℝ ∞ (Usl B τ) (Icc lo hi) := (Usl_contDiff B τ).contDiffOn
  have hA : ContDiffOn ℝ ∞ (fun s => coefA (Vsl B τ s)) (Icc lo hi) := contDiff_coefA.comp_contDiffOn hV
  have hB : ContDiffOn ℝ ∞ (fun s => coefB (Vsl B τ s)) (Icc lo hi) := contDiff_coefB.comp_contDiffOn hV
  have hd : ContDiffOn ℝ ∞ (derivWithin (Vsl B τ) (Icc lo hi)) (Icc lo hi) :=
    hV.derivWithin (uniqueDiffOn_Icc log14_lt_log700) (by exact_mod_cast le_top)
  exact hA.neg.add (hB.mul (hd.add (contDiffOn_const.mul hU)))

theorem A2W_smooth (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (A2W B τ) (Icc lo hi) :=
  contDiff_coefA.comp_contDiffOn (Vsl_smooth_Icc h hτ)

theorem AW_smooth (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ∀ i : ℕ, ContDiffOn ℝ ∞ (AW B τ i) (Icc lo hi)
  | 0 => A0W_smooth h hτ
  | 1 => A1W_smooth h hτ
  | (_ + 2) => A2W_smooth h hτ

theorem jetOn_aJ (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (i n : ℕ) :
    JetOn (aJ B τ i) n lo hi :=
  jetOn_within (AW_smooth h hτ i) n

theorem jetOn_zJ (h : SAHyp S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (n : ℕ) :
    JetOn (zJ B τ' τ) n lo hi :=
  ⟨fun k _ => (zeta_continuousOn h hlt k).comp (by fun_prop : Continuous fun s : ℝ => ((τ, s) : ℝ × ℝ)).continuousOn
      fun s hs => ⟨hτ, hs⟩,
    fun k _ s hs => zeta_hasDerivAt_s h hlt k hτ hs⟩

/-- `D(Gj r) = Gj (r+1)` inside, `r ≤ 2`. -/
theorem hasDerivAt_Gj (h : SAHyp S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ∀ r < 3, ∀ s ∈ Ioo lo hi, HasDerivAt (Gj B τ' τ r) (Gj B τ' τ (r + 1) s) s := by
  intro r hr s hs
  have hz := (jetOn_zJ h hlt hτ 5).2
  have ha : ∀ i, ∀ k < 3, HasDerivAt (aJ B τ i k) (aJ B τ i (k + 1) s) s :=
    fun i k hk => (jetOn_aJ h hτ i 3).2 k hk s hs
  have H2 := hasDerivAt_P (a := aJ B τ 2) (z := zJ B τ' τ) 2 (ha 2) (fun k hk => hz k (by omega) s hs) r hr
  have H1 := hasDerivAt_P (a := aJ B τ 1) (z := zJ B τ' τ) 1 (ha 1) (fun k hk => hz k (by omega) s hs) r hr
  have H0 := hasDerivAt_P (a := aJ B τ 0) (z := zJ B τ' τ) 0 (ha 0) (fun k hk => hz k (by omega) s hs) r hr
  exact (H2.add H1).add H0

theorem iteratedDeriv_two_Usl (B : BSData) (τ s : ℝ) : iteratedDeriv 2 (Usl B τ) s = pExp ^ 2 * Usl B τ s := by
  rw [iteratedDeriv_two_eq]
  have e : deriv (Usl B τ) = fun s => pExp * Usl B τ s := funext (deriv_Usl B τ)
  rw [e, ((hasDerivAt_Usl B τ s).const_mul pExp).deriv]; ring

/-- **`G(V) − G(U) = Gj 0` inside** (`calG_decomp` in the jets of the closed interval). -/
theorem calG_jets (h : SAHyp S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ∀ s ∈ Ioo lo hi, slopeG (Vsl B τ) s - slopeG (Usl B τ) s = Gj B τ' τ 0 s := by
  intro s hs
  rw [calG_decomp h hτ hs, zeta_eq h hlt hτ 2 hs, zeta_eq h hlt hτ 1 hs, zeta_eq h hlt hτ 0 hs,
    deriv_Usl, iteratedDeriv_two_Usl, ← derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  simp only [Gj, P, aJ, AW, iteratedDerivWithin_zero, A2W, A1W, A0W, zJ]

/-! ### The time derivatives of `z₀`, `z₁` -/

/-- **`∂_τ z₀ = −c z₁ − ε L𝒢 + R`** at interior `(τ, s)`. -/
theorem zetaT0_eq (h : SAHyp S D B τ' N2) {cθ : ℝ}
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi) :
    zetaT B τ' 0 (τ, s) = -(cOf (B.a τ) (B.b τ) cθ s * zJ B τ' τ 1 s)
      - epsF s * (Gj B τ' τ 2 s - 5 * Gj B τ' τ 1 s + 6 * Gj B τ' τ 0 s) + Rforc B cθ τ s := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hu := (vA_hasDerivAt_t h hτ hs).unique (u_equation h hsl hτ hs)
  obtain ⟨d1, d2, _⟩ := lop_of_jets isOpen_Ioo (calG_jets h hlt hτI) (hasDerivAt_Gj h hlt hτI) s hs
  rw [hu, zeta_eq h hlt hτI 1 hs]
  simp only [Lop, d1, d2, calG_jets h hlt hτI s hs, zJ, epsF]

theorem Rforc_contDiff (B : BSData) (cθ τ : ℝ) : ContDiff ℝ ∞ (Rforc B cθ τ) := by
  have hU := Usl_contDiff B τ
  have hA := contDiff_coefA; have hB := contDiff_coefB
  have eG : slopeG (Usl B τ) = fun s => coefA (Usl B τ s) * (pExp ^ 2 * Usl B τ s - pExp * Usl B τ s)
      + coefB (Usl B τ s) * (pExp * Usl B τ s) ^ 2 := by
    funext s; simp only [slopeG, iteratedDeriv_two_Usl, deriv_Usl]
  have hG : ContDiff ℝ ∞ (slopeG (Usl B τ)) := by rw [eG]; fun_prop
  have h2 : ContDiff ℝ ∞ (iteratedDeriv 2 (slopeG (Usl B τ))) := by
    rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv 2 hG
  have h1 : ContDiff ℝ ∞ (deriv (slopeG (Usl B τ))) := by
    simpa using ContDiff.iterate_deriv 1 hG
  have e : Rforc B cθ τ = fun s => -(cU * deriv B.alpha τ * Real.exp (s * pExp))
      - (1 / 4 - B.a τ - B.b τ * cθ * Real.exp (-s)) * (pExp * Usl B τ s)
      - Real.exp (-(4 * s)) * (iteratedDeriv 2 (slopeG (Usl B τ)) s - 5 * deriv (slopeG (Usl B τ)) s
        + 6 * slopeG (Usl B τ) s) := by
    funext s; simp only [Rforc, Lop, deriv_Usl, cOf, ← Real.exp_mul]
  rw [e]; fun_prop

/-- **`∂_τ z₁ = −(c z₂ + c_s z₁) − D(ε L𝒢) + ∂_sR`** at interior `(τ, s)`. -/
theorem zetaT1_eq (h : SAHyp S D B τ' N2) {cθ : ℝ}
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi) :
    zetaT B τ' 1 (τ, s) = -(Cut.c1Of (B.b τ) cθ s * zJ B τ' τ 1 s + cOf (B.a τ) (B.b τ) cθ s * zJ B τ' τ 2 s)
      - (-4 * epsF s * (Gj B τ' τ 2 s - 5 * Gj B τ' τ 1 s + 6 * Gj B τ' τ 0 s)
        + epsF s * (Gj B τ' τ 3 s - 5 * Gj B τ' τ 2 s + 6 * Gj B τ' τ 1 s))
      + deriv (Rforc B cθ τ) s := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hG := hasDerivAt_Gj h hlt hτI
  have hc := Cut.hasDerivAt_cOf (B.a τ) (B.b τ) cθ s
  have hz1 := (jetOn_zJ h hlt hτI 2).2 1 (by norm_num) s hs
  have he := Cut.hasDerivAt_epsF s
  have hR := ((Rforc_contDiff B cθ τ).differentiable (by simp) s).hasDerivAt
  have H := (((hc.mul hz1).neg.sub (he.mul (((hG 2 (by norm_num) s hs).sub ((hG 1 (by norm_num) s hs).const_mul 5)).add
    ((hG 0 (by norm_num) s hs).const_mul 6)))).add hR)
  have hZ := zetaT_hasDerivAt_s h hlt 0 hτI hs
  have ev : (fun s' => zetaT B τ' 0 (τ, s')) =ᶠ[𝓝 s] fun s' => -(cOf (B.a τ) (B.b τ) cθ s' * zJ B τ' τ 1 s')
      - epsF s' * (Gj B τ' τ 2 s' - 5 * Gj B τ' τ 1 s' + 6 * Gj B τ' τ 0 s') + Rforc B cθ τ s' :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun y hy => zetaT0_eq h hsl hτ hy
  have := hZ.unique (H.congr_of_eventuallyEq ev)
  rw [this]
  simp only [Pi.add_apply, Pi.sub_apply]

/-! ### The energy identities -/

theorem lohi' : lo ≤ hi := log14_lt_log700.le

/-- **The level-0 energy identity.** -/
theorem energy_id_0 (h : SAHyp S D B τ' N2) {cθ : ℝ}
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
  have hz := jetOn_zJ h hlt hτI 5
  have ha := fun i => jetOn_aJ h hτI i 3
  set a := B.a τ; set b := B.b τ
  -- the integrand
  have hpt : ∀ s ∈ Ioo lo hi, wA s * (2 * zeta B τ' 0 (τ, s) * zetaT B τ' 0 (τ, s)) =
      -2 * wA s * zJ B τ' τ 0 s * (cOf a b cθ s * zJ B τ' τ 1 s)
      + (Div.T_0_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s)
        + Div.T_0_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s)
        + Div.T_0_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s))
      + wA s * (2 * zJ B τ' τ 0 s * Rforc B cθ τ s) := by
    intro s hs
    rw [zetaT0_eq h hsl hτ hs]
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
theorem energy_id_1 (h : SAHyp S D B τ' N2) {cθ : ℝ}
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
  have hz := jetOn_zJ h hlt hτI 5
  have ha := fun i => jetOn_aJ h hτI i 3
  set a := B.a τ; set b := B.b τ
  have hpt : ∀ s ∈ Ioo lo hi, wA s * (2 * zeta B τ' 1 (τ, s) * zetaT B τ' 1 (τ, s)) =
      -2 * wA s * zJ B τ' τ 1 s * (cOf a b cθ s * zJ B τ' τ 2 s + Cut.c1Of b cθ s * zJ B τ' τ 1 s)
      + (Div.T_1_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s)
        + Div.T_1_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s)
        + Div.T_1_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s))
      + wA s * (2 * zJ B τ' τ 1 s * deriv (Rforc B cθ τ) s) := by
    intro s hs
    rw [zetaT1_eq h hsl hτ hs]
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

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.energy_id_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energy_id_0
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.energy_id_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energy_id_1

end CWFlow.Hairclip.Step3.SA.D1
