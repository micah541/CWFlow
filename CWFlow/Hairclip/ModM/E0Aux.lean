import CWFlow.Hairclip.ModM.E0Row
import CWFlow.Hairclip.ModM.E0LeadFF

/-!
# Unit M (M3b): auxiliary lemmas of the E0 proof

* `specClass_g0`: `g₀ = χψ̂₃` is in the spectral class (`ψ̂₃ ∈ C⁴`, even);
* `rank1`: `−⟨w, u⟩⟨g, w⟩ ≤ ½(εn + X)‖w‖²` for `‖u‖ ≤ ε`, `‖g‖ ≤ n`, `|⟨u, g⟩| ≤ X` (E0 lemma (ii),
  rank-one symmetrisation, the scale `T = n/ε`); `u` only `L²(ρ)`;
* `psd2`, `y_norm_le`: `|y| ≤ Y_lead·A` for the 2×2 lead `y = M⁻¹(R^lin₁, R^lin₂)` (`λ_max(M⁻ᵀG′M⁻¹) ≤ lamY`);
* `cs2`: `|p₁y₁ + p₂y₂| ≤ (p₁² + p₂²)^{1/2}(y₁² + y₂²)^{1/2}`;
* `step_E0`: `(c₀ + c₁α)α ≤ (c₀ + c₁α_E)α_E` for `0 ≤ α ≤ α_E`, `c₀, c₁ ≥ 0` (RM5 F-3: own `N_route`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.K6
  CWFlow.Hairclip.Toolkit

variable {S : Shrinker} {D : SlowData}

/-- `g₀ = χψ̂₃ ∈ SpecClass`. -/
theorem specClass_g0 (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) : SpecClass S (g0 S D) := by
  have h1 := E02S.xChi1_le hlo
  have hsub : Ioo (-1 : ℝ) (S.xChi1 + 1) ⊆ Ioo (-1) 61 := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hw4 : ContDiffOn ℝ 4 D.psi3 (Ioo (-1) 61) := D.psi3_contDiff.contDiffOn
  have heq : g0 S D = fun x => S.chi x * D.psi3 x := rfl
  have heq' : g0 S D = wTilde S D.psi3 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [heq]
    exact (EI.contDiff_chi S).contDiffOn.mul ((hw4.of_le (by norm_num)).mono hsub)
  · refine ⟨{S.xChi0, S.xChi1}, fun x hx hxB => ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxB
      rw [heq]
      exact (EI.contDiffAt_chi S hxB.1 hxB.2 4).mul (hw4.contDiffAt (isOpen_Ioo.mem_nhds (hsub hx)))
    · set g2 : ℝ → ℝ := fun y => smooth7Poly ((32 - (y + S.sigmaTip)) / 3) * D.psi3 y
      have hg2 : ContDiffOn ℝ 4 g2 (Ioo (-1) 61) :=
        (EI.contDiff_smooth7Poly.comp (by fun_prop : ContDiff ℝ 4 fun y : ℝ => (32 - (y + S.sigmaTip)) / 3)).contDiffOn.mul hw4
      have hIcc : ∀ a b : ℝ, -1 < a → b < 61 → Icc a b ⊆ Ioo (-1) 61 := fun a b ha hb x hx =>
        ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
      obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := 0) (b := S.xChi0)).exists_bound_of_continuousOn
        ((EI.continuousOn_iteratedDeriv_of isOpen_Ioo hw4 (le_refl 4)).mono (hIcc _ _ (by norm_num) (by
          unfold Shrinker.xChi0; linarith)))
      obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := S.xChi0) (b := S.xChi1)).exists_bound_of_continuousOn
        ((EI.continuousOn_iteratedDeriv_of isOpen_Ioo hg2 (le_refl 4)).mono (hIcc _ _ (by
          unfold Shrinker.xChi0; linarith) (by linarith)))
      refine ⟨max M1 M2, fun x hx hxB => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxB
      rw [heq']
      rcases lt_or_gt_of_ne hxB.1 with hl | hl
      · rw [EI.iteratedDeriv_wTilde_of_ltL0 S hl 4]
        have := hM1 x ⟨hx.1, hl.le⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      · have hr : x < S.xChi1 := lt_of_le_of_ne hx.2 hxB.2
        have he : iteratedDeriv 4 (wTilde S D.psi3) x = iteratedDeriv 4 g2 x := by
          refine Filter.EventuallyEq.iteratedDeriv_eq 4 ?_
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hl, hr⟩] with y hy
          have hy0 : 0 ≤ (32 - (y + S.sigmaTip)) / 3 := by
            have := hy.2; unfold Shrinker.xChi1 at this; linarith
          have hy1 : (32 - (y + S.sigmaTip)) / 3 ≤ 1 := by
            have := hy.1; unfold Shrinker.xChi0 at this; linarith
          show S.chi y * D.psi3 y = g2 y
          simp only [g2]
          rw [show S.chi y = smooth7 ((32 - (y + S.sigmaTip)) / 3) from rfl, smooth7_of_mem ⟨hy0, hy1⟩]
        rw [he]
        have := hM2 x ⟨hl.le, hx.2⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_right _ _)
  · have h0pos : 1 < S.xChi0 := by unfold Shrinker.xChi0; linarith
    rw [heq']
    refine (hw4.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩).congr fun x hx => ?_
    exact wTilde_of_le S _ (by linarith [hx.2])
  · have h0pos : 1 < S.xChi0 := by unfold Shrinker.xChi0; linarith
    intro x hx
    rw [heq', wTilde_of_le S _ (by linarith [hx.1]), wTilde_of_le S _ (by linarith [hx.2]), D.psi3_even x]
  · intro x hx
    rw [heq']; exact wTilde_of_ge S _ hx

/-- **Rank-one symmetrisation** (E0 lemma (ii)). -/
theorem rank1 (hhi : S.sigmaTip ≤ -2.249) {w u g : ℝ → ℝ} (gw : GA S.xChi1 w) (gg : GA S.xChi1 g)
    (hu2 : IntervalIntegrable (fun x => rho x * u x ^ 2) volume 0 S.xChi1)
    (hum : AEStronglyMeasurable u (volume.restrict (Ioc 0 S.xChi1))) {ε n X : ℝ} (hε : 0 < ε) (hn : 0 < n)
    (hU : nrm S u ≤ ε) (hG : nrm S g ≤ n) (hX : |ipRho S u g| ≤ X) :
    -(ipRho S w u * ipRho S g w) ≤ 1 / 2 * (ε * n + X) * nrm S w ^ 2 := by
  have hb := xChi1_nonneg' hhi
  set T := n / ε with hT
  have hT0 : 0 < T := div_pos hn hε
  set k : ℝ → ℝ := fun x => u x - g x / T with hk
  have iwu : IntervalIntegrable (fun x => rho x * w x * u x) volume 0 S.xChi1 := ii_rho_mul_L2 hb gw hu2 hum
  have iwg : IntervalIntegrable (fun x => rho x * w x * g x) volume 0 S.xChi1 := ii_of_ga hhi gw gg
  have iug : IntervalIntegrable (fun x => rho x * g x * u x) volume 0 S.xChi1 := ii_rho_mul_L2 hb gg hu2 hum
  have igg : IntervalIntegrable (fun x => rho x * g x * g x) volume 0 S.xChi1 := ii_of_ga hhi gg gg
  -- ⟨w, k⟩
  have ewk : ipRho S w k = ipRho S w u - ipRho S w g / T := by
    unfold ipRho
    have e : (fun x => rho x * w x * k x) = fun x => rho x * w x * u x - T⁻¹ * (rho x * w x * g x) := by
      funext x; simp only [hk]; field_simp
    rw [e, intervalIntegral.integral_sub iwu (iwg.const_mul _), intervalIntegral.integral_const_mul]
    field_simp
  -- ‖k‖²
  have ik2 : IntervalIntegrable (fun x => rho x * k x ^ 2) volume 0 S.xChi1 := by
    have := (hu2.sub ((iug.const_mul (2 / T)))).add (igg.const_mul (1 / T ^ 2))
    refine this.congr fun x _ => ?_
    simp only [hk]; field_simp; ring
  have ek2 : normRhoSq S k = normRhoSq S u - 2 / T * ipRho S g u + 1 / T ^ 2 * normRhoSq S g := by
    unfold normRhoSq ipRho
    have igg' : IntervalIntegrable (fun x => rho x * g x ^ 2) volume 0 S.xChi1 := igg.congr fun x _ => by ring
    have e : (fun x => rho x * k x ^ 2)
        = fun x => rho x * u x ^ 2 - 2 / T * (rho x * g x * u x) + 1 / T ^ 2 * (rho x * g x ^ 2) := by
      funext x; simp only [hk]; field_simp; ring
    rw [e, intervalIntegral.integral_add (hu2.sub (iug.const_mul _)) (igg'.const_mul _),
      intervalIntegral.integral_sub hu2 (iug.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have km : AEStronglyMeasurable k (volume.restrict (Ioc 0 S.xChi1)) := by
    have := hum.sub (gg.1.mul_const T⁻¹)
    exact this.congr (Filter.Eventually.of_forall fun x => by simp only [hk, Pi.sub_apply, div_eq_mul_inv])
  have cs := ipRho_cs_L2 hhi gw ik2 km
  -- squares
  have nk0 : 0 ≤ normRhoSq S k := intervalIntegral.integral_nonneg hb fun x _ =>
    mul_nonneg (rho_pos' x).le (sq_nonneg _)
  have nu0 : 0 ≤ normRhoSq S u := intervalIntegral.integral_nonneg hb fun x _ =>
    mul_nonneg (rho_pos' x).le (sq_nonneg _)
  have ng0 : 0 ≤ normRhoSq S g := intervalIntegral.integral_nonneg hb fun x _ =>
    mul_nonneg (rho_pos' x).le (sq_nonneg _)
  have sk : nrm S k ^ 2 = normRhoSq S k := Real.sq_sqrt nk0
  have su : nrm S u ^ 2 = normRhoSq S u := Real.sq_sqrt nu0
  have sg : nrm S g ^ 2 = normRhoSq S g := Real.sq_sqrt ng0
  have cs2 : (ipRho S w k) ^ 2 ≤ nrm S w ^ 2 * normRhoSq S k := by
    have := sq_le_sq' (by linarith [abs_le.mp cs |>.1, abs_nonneg (ipRho S w k)]) (abs_le.mp cs).2
    rw [mul_pow, sk] at this; exact this
  set p := ipRho S w u
  set q := ipRho S g w
  have qe : ipRho S w g = q := ipRho_comm S w g
  have ce : ipRho S g u = ipRho S u g := ipRho_comm S g u
  rw [ewk, qe] at cs2
  rw [ek2, ce] at cs2
  have hU2 : normRhoSq S u ≤ ε ^ 2 := by rw [← su]; exact pow_le_pow_left₀ (nrm_nonneg' u) hU 2
  have hG2 : normRhoSq S g ≤ n ^ 2 := by rw [← sg]; exact pow_le_pow_left₀ (nrm_nonneg' g) hG 2
  have hXa := (abs_le.mp hX).1
  set W2 := nrm S w ^ 2
  have hW2 : 0 ≤ W2 := sq_nonneg _
  -- T(p − q/T)² ≥ −4pq·… : T·(p − q/T)² + (Tp + q)²/T = 2(Tp² + q²/T) … use (Tp + q)² ≥ 0
  have key : -(4 * p * q) ≤ T * (p - q / T) ^ 2 := by
    have h1 : T * (p - q / T) ^ 2 = (T * p - q) ^ 2 / T := by field_simp
    have h2 : -(4 * p * q) = ((T * p - q) ^ 2 - (T * p + q) ^ 2) / T := by field_simp; ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (T * p + q)]) hT0.le
  have b1 : T * (p - q / T) ^ 2 ≤ T * (W2 * (ε ^ 2 - 2 / T * ipRho S u g + 1 / T ^ 2 * n ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ hT0.le
    refine cs2.trans (mul_le_mul_of_nonneg_left ?_ hW2)
    have : 1 / T ^ 2 * normRhoSq S g ≤ 1 / T ^ 2 * n ^ 2 := mul_le_mul_of_nonneg_left hG2 (by positivity)
    linarith
  have e3 : T * (W2 * (ε ^ 2 - 2 / T * ipRho S u g + 1 / T ^ 2 * n ^ 2))
      = W2 * (2 * (ε * n) - 2 * ipRho S u g) := by
    rw [hT]; field_simp; ring
  have b2 : W2 * (2 * (ε * n) - 2 * ipRho S u g) ≤ W2 * (2 * (ε * n) + 2 * X) :=
    mul_le_mul_of_nonneg_left (by linarith) hW2
  nlinarith

/-- `a z₁² − 2c z₁z₂ + b z₂² ≥ 0` for `a, b ≥ 0`, `c² ≤ ab`. -/
theorem psd2 {a b c z1 z2 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c * c ≤ a * b) :
    0 ≤ a * z1 ^ 2 - 2 * c * (z1 * z2) + b * z2 ^ 2 := by
  rcases eq_or_lt_of_le ha with h0 | hpos
  · subst h0
    have : c = 0 := by nlinarith [sq_nonneg c]
    subst this; nlinarith [sq_nonneg z2]
  · have e : a * (a * z1 ^ 2 - 2 * c * (z1 * z2) + b * z2 ^ 2) = (a * z1 - c * z2) ^ 2 + (a * b - c * c) * z2 ^ 2 := by ring
    have : 0 ≤ a * (a * z1 ^ 2 - 2 * c * (z1 * z2) + b * z2 ^ 2) := by
      rw [e]; nlinarith [sq_nonneg (a * z1 - c * z2), sq_nonneg z2]
    exact (mul_nonneg_iff_of_pos_left hpos).mp this

/-- Two-dimensional Cauchy–Schwarz. -/
theorem cs2 (p1 p2 y1 y2 : ℝ) :
    |p1 * y1 + p2 * y2| ≤ Real.sqrt (p1 ^ 2 + p2 ^ 2) * Real.sqrt (y1 ^ 2 + y2 ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (p1 * y2 - p2 * y1)]

/-- The step to `α_E` (`c₀, c₁ ≥ 0`). -/
theorem step_E0 {c0 c1 al aE : ℝ} (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (ha : 0 ≤ al) (hE : al ≤ aE) :
    (c0 + c1 * al) * al ≤ (c0 + c1 * aE) * aE := by
  have : c1 * al ≤ c1 * aE := mul_le_mul_of_nonneg_left hE h1
  exact mul_le_mul (by linarith) hE ha (by nlinarith)

/-- **`|y| ≤ Y_lead·A`** for the 2×2 lead (`y = M⁻¹(l₀, l₁)`, the `G′` form of `MPieces.lin`). -/
theorem y_norm_le {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) {v : GV} (g : GramMem C v) {m : MS}
    (P : MPieces C C2 v m) (hA : 0 ≤ m.A) :
    Real.sqrt ((Mi00 v * m.l0 + Mi01 v * m.l1) ^ 2 + (Mi01 v * m.l0 + Mi11 v * m.l1) ^ 2) ≤ C.Ylead * m.A := by
  have o := g.out h
  set y1 := Mi00 v * m.l0 + Mi01 v * m.l1
  set y2 := Mi01 v * m.l0 + Mi11 v * m.l1
  set h1 := y1 * Mi00 v + y2 * Mi01 v
  set h2 := y1 * Mi01 v + y2 * Mi11 v
  have hl := P.lin h1 h2
  have e1 : h1 * m.l0 + h2 * m.l1 = y1 ^ 2 + y2 ^ 2 := by simp only [h1, h2, y1, y2]; ring
  set s00 := Mi00 v * v.gp00 * Mi00 v + Mi00 v * v.gp01 * Mi01 v + Mi01 v * v.gp01 * Mi00 v + Mi01 v * v.gp11 * Mi01 v
  set s01 := Mi00 v * v.gp00 * Mi01 v + Mi00 v * v.gp01 * Mi11 v + Mi01 v * v.gp01 * Mi01 v + Mi01 v * v.gp11 * Mi11 v
  set s11 := Mi01 v * v.gp00 * Mi01 v + Mi01 v * v.gp01 * Mi11 v + Mi11 v * v.gp01 * Mi01 v + Mi11 v * v.gp11 * Mi11 v
  have e2 : v.gp00 * h1 ^ 2 + 2 * v.gp01 * (h1 * h2) + v.gp11 * h2 ^ 2
      = s00 * y1 ^ 2 + 2 * s01 * (y1 * y2) + s11 * y2 ^ 2 := by simp only [h1, h2, s00, s01, s11]; ring
  have q00 : s00 ≤ C.lamY := o.o_Sy_00.2.trans h.lamY_p
  have q11 : s11 ≤ C.lamY := o.o_Sy_11.2.trans h.lamY_r
  have q01 : s01 * s01 ≤ (C.lamY - s00) * (C.lamY - s11) := by
    have a1 := o.o_Sym01
    have a2 := h.lamY_q
    have b1 : C.lamY - C.kY00s2hi ≤ C.lamY - s00 := by linarith [o.o_Sy_00.2]
    have b2 : C.lamY - C.kY11s2hi ≤ C.lamY - s11 := by linarith [o.o_Sy_11.2]
    have c0 : 0 ≤ C.lamY - C.kY00s2hi := by linarith [h.lamY_p]
    have c1 : 0 ≤ C.lamY - C.kY11s2hi := by linarith [h.lamY_r]
    have : s01 * s01 ≤ C.Sym01 * C.Sym01 := by
      rw [← abs_mul_abs_self s01]; exact mul_le_mul a1 a1 (abs_nonneg _) ((abs_nonneg _).trans a1)
    nlinarith [mul_le_mul b1 b2 c1 (c0.trans b1)]
  have ps := psd2 (z1 := y1) (z2 := y2) (by linarith) (by linarith) q01
  have hq : s00 * y1 ^ 2 + 2 * s01 * (y1 * y2) + s11 * y2 ^ 2 ≤ C.lamY * (y1 ^ 2 + y2 ^ 2) := by linarith
  set r := y1 ^ 2 + y2 ^ 2
  have r0 : 0 ≤ r := by positivity
  rw [e1, e2] at hl
  have hm : r * r ≤ r * (C.lamY * m.A ^ 2) := by
    have := mul_le_mul_of_nonneg_right hq (sq_nonneg m.A)
    have e3 : r ^ 2 = r * r := sq r
    have e4 : C.lamY * r * m.A ^ 2 = r * (C.lamY * m.A ^ 2) := by ring
    linarith
  have hr : r ≤ C.lamY * m.A ^ 2 := by
    rcases eq_or_lt_of_le r0 with hz | hp
    · rw [← hz]; exact mul_nonneg h.lamY_nn (sq_nonneg _)
    · exact le_of_mul_le_mul_left hm hp
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg h.Ylead_n hA, ?_⟩
  have := mul_le_mul_of_nonneg_right h.Ylead_sq (sq_nonneg m.A)
  have e5 : (C.Ylead * m.A) ^ 2 = C.Ylead * C.Ylead * m.A ^ 2 := by ring
  linarith

/-- info: 'CWFlow.Hairclip.ModM.specClass_g0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms specClass_g0

/-- info: 'CWFlow.Hairclip.ModM.rank1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rank1

/-- info: 'CWFlow.Hairclip.ModM.y_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms y_norm_le

/-- info: 'CWFlow.Hairclip.ModM.step_E0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_E0

end CWFlow.Hairclip.ModM
