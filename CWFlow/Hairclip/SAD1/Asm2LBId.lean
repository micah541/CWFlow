import CWFlow.Hairclip.SAD1.Asm2LBDiv
import CWFlow.Hairclip.SAD1.EnergyIdT

/-!
# D1_L2 fork A: the level-2 energy identity (`SA:117, 205–206` at `j = 2`)

Records `writeup/lean_wp/D1_L2/LOG_A.md`. New file; nothing existing is edited. Level-2 analogue of `energy_id_1R`
(`EnergyIdT.lean`), for `h : SAReg B τ'`:

* `P4`, `hasDerivAt_P3`, `Gj4`, `hasDerivAt_Gj3`: `D(Gj 3) = Gj4 = Σ_i (A_i z_i)⁗` inside (`EnergyId.P` stops at order 3);
* `hasDerivAt_c1Of`: `c_ss = −c_s` (`c_s = b cθ e^{−s}`);
* `zetaT2_eqR`: `∂_τ z₂ = −(−c_s z₁ + 2c_s z₂ + c z₃) − D²(ε L𝒢) + ∂²_sR` (`∂_s` of `zetaT1_eqR`, mixed partials);
* `transport_id_2`: `−2∫Ξz₂(cz₃ + 2c_sz₂) = ∫(−cΞ + cω rem₁ − 3Ξc_s)z₂²` (one integration by parts, flux `−cΞz₂²`);
* `energy_id_2R`: `d/dτ E^A_2 = ∫(−cΞ + cω rem₁ − 3Ξc_s)z₂² + ∫Ξ·2c_s z₁z₂ + Σ_i ∫CZ_{2,i} + ∫Ξ·2z₂∂²_sR`; the second
  term is the `c_ss` cross term `−2∫Ξc_ss z₁z₂` of `SA:206`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm2.A

open CWFlow.Hairclip.Step3.SA.D1.Cut (JetOn XiJ epsF om rem1 c1Of)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

/-- `D⁴(a·z_i)` (Leibniz). -/
def P4 (a z : ℕ → ℝ) (i : ℕ) : ℝ :=
  a 4 * z i + 4 * a 3 * z (i + 1) + 6 * a 2 * z (i + 2) + 4 * a 1 * z (i + 3) + a 0 * z (i + 4)

theorem hasDerivAt_P3 {a z : ℕ → ℝ → ℝ} {s : ℝ} (i : ℕ) (ha : ∀ k < 4, HasDerivAt (a k) (a (k + 1) s) s)
    (hz : ∀ k < i + 4, HasDerivAt (z k) (z (k + 1) s) s) :
    HasDerivAt (fun t => P (fun k => a k t) (fun k => z k t) i 3) (P4 (fun k => a k s) (fun k => z k s) i) s := by
  have a0 := ha 0 (by norm_num); have a1 := ha 1 (by norm_num); have a2 := ha 2 (by norm_num)
  have a3 := ha 3 (by norm_num)
  have z0 := hz i (by omega); have z1 := hz (i + 1) (by omega); have z2 := hz (i + 2) (by omega)
  have z3 := hz (i + 3) (by omega)
  show HasDerivAt (fun t => a 3 t * z i t + 3 * a 2 t * z (i + 1) t + 3 * a 1 t * z (i + 2) t + a 0 t * z (i + 3) t) _ s
  exact ((((a3.mul z0).add ((a2.const_mul 3).mul z1)).add ((a1.const_mul 3).mul z2)).add (a0.mul z3)).congr_deriv
    (by simp only [P4]; ring)

variable {B : BSData} {τ' : ℝ}

/-- `Gj4 = Σ_i (A_i z_i)⁗`. -/
def Gj4 (B : BSData) (τ' τ s : ℝ) : ℝ :=
  P4 (fun k => aJ B τ 2 k s) (fun k => zJ B τ' τ k s) 2 + P4 (fun k => aJ B τ 1 k s) (fun k => zJ B τ' τ k s) 1
    + P4 (fun k => aJ B τ 0 k s) (fun k => zJ B τ' τ k s) 0

/-- `D(Gj 3) = Gj4` inside. -/
theorem hasDerivAt_Gj3 (h : SAReg B τ') (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ}
    (hs : s ∈ Ioo lo hi) : HasDerivAt (Gj B τ' τ 3) (Gj4 B τ' τ s) s := by
  have hz := (jetOn_zJR h hlt hτ 6).2
  have ha : ∀ i, ∀ k < 4, HasDerivAt (aJ B τ i k) (aJ B τ i (k + 1) s) s :=
    fun i k hk => (jetOn_aJR h hτ i 4).2 k hk s hs
  have H2 := hasDerivAt_P3 (a := aJ B τ 2) (z := zJ B τ' τ) 2 (ha 2) (fun k hk => hz k (by omega) s hs)
  have H1 := hasDerivAt_P3 (a := aJ B τ 1) (z := zJ B τ' τ) 1 (ha 1) (fun k hk => hz k (by omega) s hs)
  have H0 := hasDerivAt_P3 (a := aJ B τ 0) (z := zJ B τ' τ) 0 (ha 0) (fun k hk => hz k (by omega) s hs)
  exact (H2.add H1).add H0

/-- `c_ss = −c_s`. -/
theorem hasDerivAt_c1Of (b cθ s : ℝ) : HasDerivAt (c1Of b cθ) (-c1Of b cθ s) s := by
  have h := (((hasDerivAt_id s).neg).exp).const_mul (b * cθ)
  have e : c1Of b cθ = fun x => b * cθ * Real.exp (-id x) := by funext x; simp [c1Of]
  rw [e]
  exact h.congr_deriv (by simp)

theorem iteratedDeriv_two_eq (f : ℝ → ℝ) (s : ℝ) : iteratedDeriv 2 f s = deriv (deriv f) s := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- **`∂_τ z₂ = −(−c_s z₁ + 2c_s z₂ + c z₃) − D²(ε L𝒢) + ∂²_sR`** at interior `(τ, s)`. -/
theorem zetaT2_eqR (h : SAReg B τ') {cθ : ℝ}
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi) :
    zetaT B τ' 2 (τ, s) = -(-(c1Of (B.b τ) cθ s * zJ B τ' τ 1 s) + 2 * (c1Of (B.b τ) cθ s * zJ B τ' τ 2 s)
        + cOf (B.a τ) (B.b τ) cθ s * zJ B τ' τ 3 s)
      - (16 * epsF s * (Gj B τ' τ 2 s - 5 * Gj B τ' τ 1 s + 6 * Gj B τ' τ 0 s)
        - 8 * epsF s * (Gj B τ' τ 3 s - 5 * Gj B τ' τ 2 s + 6 * Gj B τ' τ 1 s)
        + epsF s * (Gj4 B τ' τ s - 5 * Gj B τ' τ 3 s + 6 * Gj B τ' τ 2 s))
      + iteratedDeriv 2 (Rforc B cθ τ) s := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hG := hasDerivAt_GjR h hlt hτI
  have hG3 := hasDerivAt_Gj3 h hlt hτI hs
  have hc := Cut.hasDerivAt_cOf (B.a τ) (B.b τ) cθ s
  have hc1 := hasDerivAt_c1Of (B.b τ) cθ s
  have hz1 := (jetOn_zJR h hlt hτI 3).2 1 (by norm_num) s hs
  have hz2 := (jetOn_zJR h hlt hτI 3).2 2 (by norm_num) s hs
  have he := Cut.hasDerivAt_epsF s
  have hRd : ContDiff ℝ ∞ (deriv (Rforc B cθ τ)) := by
    simpa using (Rforc_contDiff B cθ τ).iterate_deriv 1
  have hR2 := (hRd.differentiable (by simp) s).hasDerivAt
  have hL0 := ((hG 2 (by norm_num) s hs).sub ((hG 1 (by norm_num) s hs).const_mul 5)).add
    ((hG 0 (by norm_num) s hs).const_mul 6)
  have hL1 := (hG3.sub ((hG 2 (by norm_num) s hs).const_mul 5)).add ((hG 1 (by norm_num) s hs).const_mul 6)
  have H := ((((hc1.mul hz1).add (hc.mul hz2)).neg.sub (((he.const_mul (-4)).mul hL0).add (he.mul hL1))).add hR2)
  have hZ := zetaT_hasDerivAt_sR h hlt 1 hτI hs
  have ev : (fun s' => zetaT B τ' 1 (τ, s')) =ᶠ[𝓝 s] fun s' =>
      -(c1Of (B.b τ) cθ s' * zJ B τ' τ 1 s' + cOf (B.a τ) (B.b τ) cθ s' * zJ B τ' τ 2 s')
      - (-4 * epsF s' * (Gj B τ' τ 2 s' - 5 * Gj B τ' τ 1 s' + 6 * Gj B τ' τ 0 s')
        + epsF s' * (Gj B τ' τ 3 s' - 5 * Gj B τ' τ 2 s' + 6 * Gj B τ' τ 1 s'))
      + deriv (Rforc B cθ τ) s' :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun y hy => zetaT1_eqR h hsl hτ hy
  have := hZ.unique (H.congr_of_eventuallyEq ev)
  rw [this, iteratedDeriv_two_eq]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- **Step 1 identity, level 2.** -/
theorem transport_id_2 (a b cθ : ℝ) {z2 z3 : ℝ → ℝ} (hc2 : ContinuousOn z2 (Icc lo hi))
    (hc3 : ContinuousOn z3 (Icc lo hi)) (hd : ∀ s ∈ Ioo lo hi, HasDerivAt z2 (z3 s) s) :
    ∫ s in lo..hi, -2 * wA s * z2 s * (cOf a b cθ s * z3 s + 2 * (c1Of b cθ s * z2 s))
      = ∫ s in lo..hi, (-(cOf a b cθ s * wA s) + cOf a b cθ s * om s * rem1 s + (-3) * (wA s * c1Of b cθ s))
          * z2 s ^ 2 := by
  have hc := (Cut.continuous_cOf a b cθ).continuousOn (s := Icc lo hi)
  have hw := continuous_wA.continuousOn (s := Icc lo hi)
  have hc' := (Cut.continuous_c1Of b cθ).continuousOn (s := Icc lo hi)
  refine K6.integral_eq_of_flux Cut.lo_le_hi ∅ (R := fun s => -(cOf a b cθ s * (wA s * (z2 s * z2 s)))) ?_ ?_ ?_ ?_
    ?_ ?_
  · exact (hc.mul (hw.mul (hc2.mul hc2))).neg
  · simp [Cut.Xi_end_14.1]
  · simp [Cut.Xi_end_700.1]
  · intro s hs _
    have h := ((Cut.hasDerivAt_cOf a b cθ s).mul ((Cut.hasDerivAt_Xi0 s).mul ((hd s hs).mul (hd s hs)))).neg
    refine h.congr_deriv ?_
    simp only [Cut.Xi1, Pi.mul_apply, Cut.wA_eq]; ring
  · exact (((continuous_const.mul continuous_wA).continuousOn.mul hc2).mul
      ((hc.mul hc3).add (continuousOn_const.mul (hc'.mul hc2)))).intervalIntegrable_of_Icc Cut.lo_le_hi
  · have := Cut.continuous_om; have := Cut.continuous_rem1; have := Cut.continuous_c1Of b cθ
    have := Cut.continuous_cOf a b cθ; have := continuous_wA
    exact ((by fun_prop : Continuous fun s => -(cOf a b cθ s * wA s) + cOf a b cθ s * om s * rem1 s
      + (-3) * (wA s * c1Of b cθ s)).continuousOn.mul (hc2.pow 2)).intervalIntegrable_of_Icc Cut.lo_le_hi

/-- **The level-2 energy identity** (with the `c_ss` cross term `∫Ξ·2c_s z₁z₂ = −2∫Ξc_ss z₁z₂`). -/
theorem energy_id_2R (h : SAReg B τ') {cθ : ℝ}
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') :
    EAd B τ' 2 τ =
      (∫ s in lo..hi, (-(cOf (B.a τ) (B.b τ) cθ s * wA s) + cOf (B.a τ) (B.b τ) cθ s * om s * rem1 s
          + (-3) * (wA s * c1Of (B.b τ) cθ s)) * zJ B τ' τ 2 s ^ 2)
      + (∫ s in lo..hi, wA s * (2 * c1Of (B.b τ) cθ s * zJ B τ' τ 1 s * zJ B τ' τ 2 s))
      + ((∫ s in lo..hi, Div.CZ_2_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_2_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_2_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
      + (∫ s in lo..hi, wA s * (2 * zJ B τ' τ 2 s * iteratedDeriv 2 (Rforc B cθ τ) s)) := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hz := jetOn_zJR h hlt hτI 6
  have ha := fun i => jetOn_aJR h hτI i 4
  set a := B.a τ; set b := B.b τ
  have hpt : ∀ s ∈ Ioo lo hi, wA s * (2 * zeta B τ' 2 (τ, s) * zetaT B τ' 2 (τ, s)) =
      -2 * wA s * zJ B τ' τ 2 s * (cOf a b cθ s * zJ B τ' τ 3 s + 2 * (c1Of b cθ s * zJ B τ' τ 2 s))
      + wA s * (2 * c1Of b cθ s * zJ B τ' τ 1 s * zJ B τ' τ 2 s)
      + (Div.T_2_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s)
        + Div.T_2_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s)
        + Div.T_2_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s))
      + wA s * (2 * zJ B τ' τ 2 s * iteratedDeriv 2 (Rforc B cθ τ) s) := by
    intro s hs
    rw [zetaT2_eqR h hsl hτ hs]
    simp only [Div.T_2_0, Div.T_2_1, Div.T_2_2, XiJ, Gj, Gj4, P, P4, zJ]
    ring
  have e1 : EAd B τ' 2 τ = ∫ s in lo..hi, (-2 * wA s * zJ B τ' τ 2 s * (cOf a b cθ s * zJ B τ' τ 3 s
        + 2 * (c1Of b cθ s * zJ B τ' τ 2 s))
      + wA s * (2 * c1Of b cθ s * zJ B τ' τ 1 s * zJ B τ' τ 2 s)
      + (Div.T_2_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s)
        + Div.T_2_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s)
        + Div.T_2_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s))
      + wA s * (2 * zJ B τ' τ 2 s * iteratedDeriv 2 (Rforc B cθ τ) s)) :=
    intervalIntegral.integral_congr_Ioo_of_le lohi' fun s hs => hpt s hs
  have hc1 := hz.1 1 (by norm_num); have hc2 := hz.1 2 (by norm_num); have hc3 := hz.1 3 (by norm_num)
  have hcw := continuous_wA.continuousOn (s := Icc lo hi)
  have hcc := (Cut.continuous_cOf a b cθ).continuousOn (s := Icc lo hi)
  have hcc' := (Cut.continuous_c1Of b cθ).continuousOn (s := Icc lo hi)
  have hRd : ContDiff ℝ ∞ (deriv (Rforc B cθ τ)) := by
    simpa using (Rforc_contDiff B cθ τ).iterate_deriv 1
  have hcR : ContinuousOn (iteratedDeriv 2 (Rforc B cθ τ)) (Icc lo hi) := by
    have e : iteratedDeriv 2 (Rforc B cθ τ) = deriv (deriv (Rforc B cθ τ)) := funext (iteratedDeriv_two_eq _)
    rw [e]; exact (hRd.continuous_deriv (by simp)).continuousOn
  have i1 : IntervalIntegrable (fun s => -2 * wA s * zJ B τ' τ 2 s * (cOf a b cθ s * zJ B τ' τ 3 s
      + 2 * (c1Of b cθ s * zJ B τ' τ 2 s))) volume lo hi :=
    (((continuousOn_const.mul hcw).mul hc2).mul ((hcc.mul hc3).add
      (continuousOn_const.mul (hcc'.mul hc2)))).intervalIntegrable_of_Icc lohi'
  have ix : IntervalIntegrable (fun s => wA s * (2 * c1Of b cθ s * zJ B τ' τ 1 s * zJ B τ' τ 2 s)) volume lo hi :=
    (hcw.mul (((continuousOn_const.mul hcc').mul hc1).mul hc2)).intervalIntegrable_of_Icc lohi'
  have i3 : IntervalIntegrable (fun s => wA s * (2 * zJ B τ' τ 2 s * iteratedDeriv 2 (Rforc B cθ τ) s))
      volume lo hi :=
    (hcw.mul ((continuousOn_const.mul hc2).mul hcR)).intervalIntegrable_of_Icc lohi'
  have t0 := tInt_2_0 (ha 0) hz; have t1 := tInt_2_1 (ha 1) hz; have t2 := tInt_2_2 (ha 2) hz
  rw [e1, intervalIntegral.integral_add ((i1.add ix).add ((t0.add t1).add t2)) i3,
    intervalIntegral.integral_add (i1.add ix) ((t0.add t1).add t2), intervalIntegral.integral_add i1 ix,
    intervalIntegral.integral_add (t0.add t1) t2, intervalIntegral.integral_add t0 t1,
    transport_id_2 a b cθ hc2 hc3 (fun s hs => (hz.2 2 (by norm_num) s hs)),
    divCut_2_0 (ha 0) hz, divCut_2_1 (ha 1) hz, divCut_2_2 (ha 2) hz]

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.A.zetaT2_eqR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zetaT2_eqR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.A.transport_id_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transport_id_2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.A.energy_id_2R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energy_id_2R

end CWFlow.Hairclip.Step3.SA.D1.Asm2.A
