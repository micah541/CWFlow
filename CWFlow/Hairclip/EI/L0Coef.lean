import CWFlow.Hairclip.EI.L0Common
import CWFlow.Hairclip.K6.CLink
import CWFlow.Hairclip.EIS.KUDerive

/-!
# WP-21a: the quasilinear coefficient `c = 1 − J⁻⁴` along the state; `c^a`, `c^b` of `EIS` = K6's `cA`, `cU1`

`ei:44`, `ei:131–132`: `|c′| ≤ c_a + c_b|g′|`. In `EIS` the table rows `c_a`, `c_b` are stated through the generic
total derivative `Dtot` and `∂/∂U₁` (`dU1`) of the coefficient `cC` (`EIS/Defs.lean`, design D4); K6 used the closed
forms `cA`, `cU1` (`K6/CLinkDefs.lean`). RC1 (`REVIEW_RC1.md` §2.2, last row) owes their equality to WP-21a:
`Dtot cC = cA` and `dU1 cC = cU1` wherever `Q = (1 − kU₀)² + U₁² ≠ 0` (`dtot_cC`, `dU1_cC`); and `Q ≠ 0` holds on every
zone box by the `kU` fields (`Qc_ne_of_ku`). Consequences:

* `ctables_of_numEIT`: K6's `CTables` (used by `K6.t3_state`) follows from `NumEIT` at `eiC`;
* `hasDerivAt_cAt`: along the state, `c′ = c^a + c^b w″` with `c^a = atBa cC`, `c^b = atBb cC` at `(ω₀, ω₁) = (w, w′)`.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS NumK6

theorem hasDerivAt_cQ_k {k U0 U1 : ℝ} (hQ : Qc k U0 U1 ≠ 0) :
    HasDerivAt (fun t => cQ t U0 U1) (cK k U0 U1) k := by
  have dQ : HasDerivAt (fun t => Qc t U0 U1) (2 * (1 - k * U0) * (-(1 * U0))) k := by
    unfold Qc
    have := (((hasDerivAt_id k).mul_const U0).const_sub 1).pow 2 |>.add_const (U1 ^ 2)
    simpa using this
  have h := ((dQ.pow 2).inv (pow_ne_zero 2 hQ)).const_sub 1
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  unfold cK; field_simp; ring

theorem hasDerivAt_cQ_U0 {k U0 U1 : ℝ} (hQ : Qc k U0 U1 ≠ 0) :
    HasDerivAt (fun t => cQ k t U1) (cU0 k U0 U1) U0 := by
  have dQ : HasDerivAt (fun t => Qc k t U1) (2 * (1 - k * U0) * (-(k * 1))) U0 := by
    unfold Qc
    have := (((hasDerivAt_id U0).const_mul k).const_sub 1).pow 2 |>.add_const (U1 ^ 2)
    simpa using this
  have h := ((dQ.pow 2).inv (pow_ne_zero 2 hQ)).const_sub 1
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  unfold cU0; field_simp; ring

theorem hasDerivAt_cQ_U1 {k U0 U1 : ℝ} (hQ : Qc k U0 U1 ≠ 0) :
    HasDerivAt (fun t => cQ k U0 t) (cU1 k U0 U1) U1 := by
  have dQ : HasDerivAt (fun t => Qc k U0 t) (2 * U1) U1 := by
    unfold Qc
    have := ((hasDerivAt_id U1).pow 2).const_add ((1 - k * U0) ^ 2)
    simpa using this
  have h := ((dQ.pow 2).inv (pow_ne_zero 2 hQ)).const_sub 1
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  unfold cU1; field_simp; ring

/-- **RC1 owed item: `c^a` of `EIS` is K6's `cA`** (where `Q ≠ 0`). -/
theorem dtot_cC {k m p q U0 U1 a2 a3 a4 a5 : ℝ} (hQ : Qc k U0 U1 ≠ 0) :
    Dtot cC k m p q U0 U1 a2 a3 a4 a5 = cA k m U0 U1 a2 := by
  unfold Dtot cC
  simp only [deriv_const', zero_mul, add_zero, zero_add]
  rw [(hasDerivAt_cQ_k hQ).deriv, (hasDerivAt_cQ_U0 hQ).deriv, (hasDerivAt_cQ_U1 hQ).deriv]
  rfl

/-- **RC1 owed item: `c^b` of `EIS` is K6's `cU1`** (where `Q ≠ 0`). -/
theorem dU1_cC {k m p q U0 U1 a2 a3 a4 : ℝ} (hQ : Qc k U0 U1 ≠ 0) :
    dU1 cC k m p q U0 U1 a2 a3 a4 = cU1 k U0 U1 := by
  unfold dU1 cC
  exact (hasDerivAt_cQ_U1 hQ).deriv

/-- `|kU₀| < 1 ⇒ Q ≠ 0`. -/
theorem Qc_ne_of_ku {k U0 U1 : ℝ} (h : |k * U0| < 1) : Qc k U0 U1 ≠ 0 := by
  have h1 : 0 < 1 - k * U0 := by have := (abs_lt.1 h).2; linarith
  unfold Qc; positivity

theorem u0d_eq_u0j (D : SlowData) (α x : ℝ) (j : ℕ) : u0d D α x j = u0j D α x j := rfl

theorem u0j_zero (D : SlowData) (α x : ℝ) : u0j D α x 0 = u0 D α x := by simp [u0j]
theorem u0j_one (D : SlowData) (α x : ℝ) : u0j D α x 1 = deriv (u0 D α) x := by simp [u0j]

/-- A `kU` table bound `< 1` gives `Q ≠ 0` at the box point. -/
theorem Qc_ne_of_atKU {S : Shrinker} {D : SlowData} {α x ω0 U1 K : ℝ} (h : atKU S D α x ω0 ≤ K) (hK : K < 1) :
    Qc (S.k x) (u0j D α x 0 + ω0) U1 ≠ 0 := by
  rw [atKU_eq] at h
  rw [u0j_zero]
  exact Qc_ne_of_ku (lt_of_le_of_lt h hK)

/-- **K6's `CTables` from the `EIS` fields at the verifier's constants** (RC1: "`K6.NumK6.CTables` is superseded by
`NumEIT` IR/ZA/ZB `c*` fields"). So `K6.t3_state` applies under `NumEIT S D B eiC`. -/
theorem ctables_of_numEIT {S : Shrinker} {D : SlowData} {B : Finset ℝ} (hT : NumEIT S D B eiC) :
    CTables S D := by
  have hA := eiArith_eiC
  refine ⟨fun x hx α ω0 ω1 hb => ?_, fun x hx α ω0 ω1 hb => ?_, fun x hx α ω0 ω1 hb => ?_⟩
  · obtain ⟨hα, h0, h1⟩ := hb
    have bI : BoxIR α ω0 ω1 := ⟨hα, h0, h1⟩
    have hQ := Qc_ne_of_atKU (U1 := u0j D α x 1 + ω1) (hT.IR_kU x hx α ω0 ω1 bI) hA.2.1
    have c1 := hT.IR_c x hx α ω0 ω1 bI
    have c2 := hT.IR_c_a x hx α ω0 ω1 bI
    have c3 := hT.IR_c_b x hx α ω0 ω1 bI
    simp only [atB, atBa, atBb, cC, u0d_eq_u0j] at c1 c2 c3
    rw [dtot_cC hQ] at c2; rw [dU1_cC hQ] at c3
    exact ⟨c1, c2, c3⟩
  · obtain ⟨hα, h0, h1⟩ := hb
    have bF : BoxF x α ω0 ω1 := ⟨hα, h0, h1⟩
    have hQ := Qc_ne_of_atKU (U1 := u0j D α x 1 + ω1) (hT.ZA_kU x hx α ω0 ω1 bF) hA.2.2.2.1
    have c1 := hT.ZA_c x hx α ω0 ω1 bF
    have c2 := hT.ZA_c_a x hx α ω0 ω1 bF
    have c3 := hT.ZA_c_b x hx α ω0 ω1 bF
    simp only [atB, atBa, atBb, cC, u0d_eq_u0j] at c1 c2 c3
    rw [dtot_cC hQ] at c2; rw [dU1_cC hQ] at c3
    exact ⟨c1, c2, c3⟩
  · obtain ⟨hα, h0, h1⟩ := hb
    have hn26 : ¬ x < 26 := by have := hx.1; norm_num at this ⊢; linarith
    have h0' : |ω0| ≤ (if x < 26 then 0.02 else 0.5) := by rw [if_neg hn26]; exact h0
    have bF : BoxF x α ω0 ω1 := ⟨hα, h0', h1⟩
    have hQ := Qc_ne_of_atKU (U1 := u0j D α x 1 + ω1) (hT.ZB_kU x hx α ω0 ω1 bF) hA.2.2.2.2.1
    have c1 := hT.ZB_c x hx α ω0 ω1 bF
    have c2 := hT.ZB_c_a x hx α ω0 ω1 bF
    have c3 := hT.ZB_c_b x hx α ω0 ω1 bF
    simp only [atB, atBa, atBb, cC, u0d_eq_u0j] at c1 c2 c3
    rw [dtot_cC hQ] at c2; rw [dU1_cC hQ] at c3
    exact ⟨c1, c2, c3⟩

/-- **`c′` along the state** (`c2_t3d.py:32`): at `x ∈ (−1, 61)` with `Q ≠ 0`,
`(cAt)′ = c^a + c^b w″` with `c^a = cA`, `c^b = cU1` at `U = u₀ + w`, `U₁ = u₀′ + w′`, `a₂ = u₀″`. -/
theorem hasDerivAt_cAt {S : Shrinker} {D : SlowData} {B : Finset ℝ} {α : ℝ} {w : ℝ → ℝ} (hw : EIReg D B w)
    {x : ℝ} (hx : x ∈ O61) (hQ : Qc (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) ≠ 0) :
    HasDerivAt (cAt S D α w)
      (cA (S.k x) (S.m x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) (u0j D α x 2)
        + cU1 (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) * iteratedDeriv 2 w x) x := by
  have he : cAt S D α w = fun y => cQ (S.k y) (u0j D α y 0 + w y) (u0j D α y 1 + deriv w y) :=
    funext (K6.cAt_eq S D α w)
  rw [he]
  have dk := GraphOp.Fr.hasDerivAt_k S x
  have dU0 : HasDerivAt (fun y => u0j D α y 0 + w y) (u0j D α x 1 + deriv w x) x :=
    (hasDerivAt_u0j D α x 0 (by norm_num)).add (hasDerivAt_w hw hx)
  have dU1 : HasDerivAt (fun y => u0j D α y 1 + deriv w y) (u0j D α x 2 + iteratedDeriv 2 w x) x :=
    (hasDerivAt_u0j D α x 1 (by norm_num)).add (hasDerivAt_w1 hw hx)
  have dQ := ((dk.mul dU0).const_sub 1).pow 2 |>.add (dU1.pow 2)
  have dc := ((dQ.pow 2).inv (pow_ne_zero 2 hQ)).const_sub 1
  refine dc.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]
  simp only [Qc] at hQ ⊢
  simp only [cA, cK, cU0, cU1, Qc]
  field_simp
  ring

end CWFlow.Hairclip.EI
