import CWFlow.Hairclip.ModM.NlPairPt
import CWFlow.Hairclip.ModM.NlPairLin
import CWFlow.Hairclip.E02S.NlCore

/-!
# Unit M6a: the reduction `NumNl ∧ NlIBP ∧ QRAlg → NlPair` (`nlPair_reduction`)

Records: `writeup/lean_wp/UNITM_M6/`. For one component `Ψ` (`comp_bound`), with `a = x_χ₀`, `b = x_χ₁`:

  `Ψ-pairing − ∫₀ᵃ wΛ = ∫ₐᵇ wΛ + ∫₀ᵃ QR + ∫ₐᵇ QR`                                   (`NlIBP`, split at `a`)

* core `[0, a]`: `qr_abs_le` with `RemBox` at `M·ρ(x)` and `|γ_kl| ≤ g_kl ρ(x)` gives `|QR| ≤ ρ·qf(p)(w, w′, w″)`,
  and `E02S.NlJ.int_qf_le` with the core norms `‖w^{(j)}‖_{ρ,[0,a]} ≤ A, W₁, B` (`core_norm'`) gives `qfN p A W₁ B`
  (= `Core.Jq_i`);
* strip `[a, b]`: `qr_abs_le` with the majorants `K_r(x)` and `|w^{(r)}| ≤ S_r ≤ 0.02`, integrated against the
  `GamL1`/`RemL1` bounds, then linearised (`S_kS_l ≤ 0.02 S_k`): the `Core.nlS*` coefficients;
* linear strip part: `|∫ₐᵇ wΛ| ≤ S₀ ∫ₐᵇ|Λ| ≤ sl|α|S₀`;
* the `α`-linear part `λ_i = ∫₀ᵃ wΛ_i`: `lam_gram`, `lam_one` (`0 ≤ off` from the field at `α = 5·10⁻⁴`,
  `0 ≤ mI2` the hypothesis added by review RM2 R-1).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S
  CWFlow.Hairclip.Toolkit CWFlow.Hairclip.K6 CWFlow.Hairclip.E02S.NlJ

/-! ### Geometry, continuity, core norms -/

section geo

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}

theorem geoX (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) :
    0 < S.xChi0 ∧ S.xChi0 < S.xChi1 ∧ S.xChi1 ≤ 34.25 := by
  unfold Shrinker.xChi0 Shrinker.xChi1
  exact ⟨by linarith, by linarith, by linarith⟩

theorem mem61X (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {x : ℝ} (hx : x ∈ Icc 0 S.xChi1) :
    x ∈ EI.O61 := by
  obtain ⟨-, -, h1⟩ := geoX hlo hhi
  show x ∈ Ioo (-1 : ℝ) 61
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem contOnX (hreg : EIReg D B w) (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {j : ℕ} (hj : j ≤ 4) :
    ContinuousOn (iteratedDeriv j w) (Icc 0 S.xChi1) :=
  (EI.continuousOn_wj hreg hj).mono fun _ hx => mem61X hlo hhi hx

theorem contDiffOn_wTildeX (hreg : EIReg D B w) : ContDiffOn ℝ 3 (wTilde S w) EI.O61 :=
  ((EI.contDiff_chi S).contDiffOn).mul (hreg.w4.of_le (by norm_num))

theorem wTilde_coreX (hreg : EIReg D B w) (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {j : ℕ}
    (hj : j ≤ 3) {x : ℝ} (hx : x ≤ S.xChi0) : iteratedDeriv j (wTilde S w) x = iteratedDeriv j w x := by
  rcases lt_or_eq_of_le hx with hl | he
  · exact EI.iteratedDeriv_wTilde_of_ltL0 S hl j
  · subst he
    obtain ⟨h0, h01, h1⟩ := geoX hlo hhi
    have hO : S.xChi0 ∈ EI.O61 := mem61X hlo hhi ⟨h0.le, h01.le⟩
    refine eq_of_left ?_ ?_ fun y hy => EI.iteratedDeriv_wTilde_of_ltL0 S hy j
    · exact (EI.continuousOn_iteratedDeriv_of EI.isOpen_O61 (contDiffOn_wTildeX hreg) hj).continuousAt
        (EI.isOpen_O61.mem_nhds hO)
    · exact (EI.continuousOn_wj hreg (by omega)).continuousAt (EI.isOpen_O61.mem_nhds hO)

/-- `‖w^{(j)}‖_{ρ,[0,x_χ₀]} ≤ ‖w̃^{(j)}‖_{ρ,[0,x_χ₁]}`. -/
theorem core_normX (hreg : EIReg D B w) (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {j : ℕ}
    (hj : j ≤ 2) : wl2 rho 0 S.xChi0 (iteratedDeriv j w) ≤ wl2 rho 0 S.xChi1 (iteratedDeriv j (wTilde S w)) := by
  obtain ⟨h0, h01, h1⟩ := geoX hlo hhi
  have e : wl2 rho 0 S.xChi0 (iteratedDeriv j w) = wl2 rho 0 S.xChi0 (iteratedDeriv j (wTilde S w)) := by
    unfold wl2; congr 1
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le h0.le] at hx
    simp only [wTilde_coreX hreg hlo hhi (hj.trans (by norm_num)) hx.2]
  rw [e]
  refine wl2_mono_interval le_rfl h0.le h01.le (fun x _ => (rho_pos x).le) ?_
  refine ii_W_sq_of_continuousOn (h0.le.trans h01.le) EI.continuous_rho.continuousOn ?_
  exact (EI.continuousOn_iteratedDeriv_of (n := 3) EI.isOpen_O61 (contDiffOn_wTildeX hreg)
    (hj.trans (by norm_num))).mono fun x hx => mem61X hlo hhi hx

/-- **The three core norms** (M6a-1): `‖w‖, ‖w′‖, ‖w″‖` in `L²(ρ, [0, x_χ₀])` are at most `A, W₁, B`. -/
theorem core_normsX (hreg : EIReg D B w) (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) :
    wl2 rho 0 S.xChi0 w ≤ (normsOf S w).A ∧ wl2 rho 0 S.xChi0 (deriv w) ≤ (normsOf S w).W1 ∧
      wl2 rho 0 S.xChi0 (iteratedDeriv 2 w) ≤ (normsOf S w).B := by
  have nA : wl2 rho 0 S.xChi1 (iteratedDeriv 0 (wTilde S w)) = (normsOf S w).A := by
    simp [normsOf, shapeRhoSq, normRhoSq, wl2]
  have nW1 : wl2 rho 0 S.xChi1 (iteratedDeriv 1 (wTilde S w)) = (normsOf S w).W1 := by
    simp [normsOf, shapeRhoSq, normRhoSq, wl2]
  have nB : wl2 rho 0 S.xChi1 (iteratedDeriv 2 (wTilde S w)) = (normsOf S w).B := by
    simp [normsOf, shapeRhoSq, normRhoSq, wl2]
  have c0 := core_normX hreg hlo hhi (j := 0) (by norm_num)
  have c1 := core_normX hreg hlo hhi (j := 1) (by norm_num)
  have c2 := core_normX hreg hlo hhi (j := 2) (by norm_num)
  rw [iteratedDeriv_zero] at c0
  rw [iteratedDeriv_one] at c1
  exact ⟨c0.trans nA.le, c1.trans nW1.le, c2.trans nB.le⟩

theorem wl2_sq_le {W f : ℝ → ℝ} {a b N : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x) (h : wl2 W a b f ≤ N) :
    ∫ x in a..b, W x * f x ^ 2 ≤ N ^ 2 := by
  rw [← wl2_sq hab hW]; exact pow_le_pow_left₀ (wl2_nonneg _ _ _ _) h 2

end geo

/-! ### Integration helpers -/

section ihelp

variable {a b : ℝ}

theorem int_add_leX {f g : ℝ → ℝ} {cf cg : ℝ} (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) (h1 : ∫ x in a..b, f x ≤ cf) (h2 : ∫ x in a..b, g x ≤ cg) :
    ∫ x in a..b, (f x + g x) ≤ cf + cg := by
  rw [integral_add hf hg]; linarith

theorem int_abs_mul_leX {f : ℝ → ℝ} {c K : ℝ} (hc : 0 ≤ c) (h : ∫ x in a..b, |f x| ≤ K) :
    ∫ x in a..b, |f x| * c ≤ K * c := by
  rw [intervalIntegral.integral_mul_const]; exact mul_le_mul_of_nonneg_right h hc

theorem nonneg_of_L1le {f : ℝ → ℝ} {c : ℝ} (hab : a ≤ b) (h : L1le f a b c) : 0 ≤ c :=
  (intervalIntegral.integral_nonneg hab fun x _ => abs_nonneg (f x)).trans h.2

end ihelp

/-! ### One component -/

/-- The quadratic coefficients `(γ + η C(M))` of `Core.Jq*` as a `PC`. -/
def pcq (g00 g01 g11 g02 g12 g22 M1 M2 M3 : ℝ) : PC where
  aa := g00 + 0.02 * (M3 / 3)
  aw := g01 + 0.02 * (2 * M3 / 3)
  ww := g11 + 0.02 * (M3 / 3)
  ab := g02 + 0.02 * M2
  wb := g12 + 0.02 * M2
  bb := g22 + 0.02 * (2 * M1)

section comp

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ} {α S0 S1 S2 S3 : ℝ}

theorem nonneg_of_mul_rho {g : ℝ → ℝ} {c : ℝ} (h : |g 0| ≤ c * rho 0) : 0 ≤ c :=
  le_of_mul_le_mul_right (by simpa using (abs_nonneg _).trans h) (rho_pos 0)

/-- **The core part** (M6a-2): `|∫₀^{x_χ₀} QR| ≤ qfN p A W₁ B`. -/
theorem core_qr_le (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hreg : EIReg D B w)
    (hbox : NlBox S α w S0 S1 S2 S3) {Ψ : ℝ → ℝ} {g00 g01 g11 g02 g12 g22 M1 M2 M3 : ℝ}
    (hq : ∀ x ∈ Icc (0 : ℝ) S.xChi1, QRAt S D Ψ α x)
    (hg : ∀ x ∈ Icc (0 : ℝ) S.xChi0, GamPt S D Ψ α x (g00 * rho x) (g01 * rho x) (g11 * rho x) (g02 * rho x)
      (g12 * rho x) (g22 * rho x))
    (hm : ∀ x ∈ Icc (0 : ℝ) S.xChi0, RemBox S D Ψ α x (M1 * rho x) (M2 * rho x) (M3 * rho x))
    (iQ : IntervalIntegrable (fun x => QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x)) volume 0 S.xChi1) :
    |∫ x in (0 : ℝ)..S.xChi0, QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x)|
      ≤ qfN (pcq g00 g01 g11 g02 g12 g22 M1 M2 M3) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B := by
  obtain ⟨h0, h01, h1⟩ := geoX hlo hhi
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) S.xChi0 := ⟨le_rfl, h0.le⟩
  obtain ⟨b00, b01, b11, b02, b12, b22⟩ := hg 0 m0
  obtain ⟨n1, n2, n3⟩ := remBox_nonneg S D (hm 0 m0)
  have q1 : 0 ≤ M1 := le_of_mul_le_mul_right (by simpa using n1) (rho_pos 0)
  have q2 : 0 ≤ M2 := le_of_mul_le_mul_right (by simpa using n2) (rho_pos 0)
  have q3 : 0 ≤ M3 := le_of_mul_le_mul_right (by simpa using n3) (rho_pos 0)
  have hp : (pcq g00 g01 g11 g02 g12 g22 M1 M2 M3).Nonneg := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [pcq]
    · have := nonneg_of_mul_rho b00; positivity
    · have := nonneg_of_mul_rho b01; positivity
    · have := nonneg_of_mul_rho b11; positivity
    · have := nonneg_of_mul_rho b02; positivity
    · have := nonneg_of_mul_rho b12; positivity
    · have := nonneg_of_mul_rho b22; positivity
  set p := pcq g00 g01 g11 g02 g12 g22 M1 M2 M3 with hpd
  have cw0 : ContinuousOn w (Icc 0 S.xChi0) := by
    have := (contOnX hreg hlo hhi (j := 0) (by norm_num)).mono (Icc_subset_Icc le_rfl h01.le)
    simpa [iteratedDeriv_zero] using this
  have cw1 : ContinuousOn (deriv w) (Icc 0 S.xChi0) := by
    have := (contOnX hreg hlo hhi (j := 1) (by norm_num)).mono (Icc_subset_Icc le_rfl h01.le)
    simpa [iteratedDeriv_one] using this
  have cw2 : ContinuousOn (iteratedDeriv 2 w) (Icc 0 S.xChi0) :=
    (contOnX hreg hlo hhi (j := 2) (by norm_num)).mono (Icc_subset_Icc le_rfl h01.le)
  obtain ⟨nA, nW, nB⟩ := core_normsX hreg hlo hhi
  have hint := int_qf_le (W := rho) h0.le (fun x _ => (rho_pos x).le) EI.continuous_rho.continuousOn cw0 cw1 cw2
    hp nA nW nB
  -- pointwise
  have hpt : ∀ x ∈ Icc (0 : ℝ) S.xChi0, |QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x)|
      ≤ rho x * qf p (w x) (deriv w x) (iteratedDeriv 2 w x) := by
    intro x hx
    obtain ⟨j0, j1⟩ := hbox.2.2.2.1 x hx
    have hqx := qr_abs_le S D (hq x ⟨hx.1, hx.2.trans h01.le⟩) (hm x hx) j0 j1 (iteratedDeriv 2 w x)
    obtain ⟨c00, c01, c11, c02, c12, c22⟩ := hg x hx
    have r := (rho_pos x).le
    set z0 := w x; set z1 := deriv w x; set z2 := iteratedDeriv 2 w x
    have e0 : 0 ≤ z0 ^ 2 := sq_nonneg _
    have e1 : 0 ≤ |z0| * |z1| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have e2 : 0 ≤ z1 ^ 2 := sq_nonneg _
    have e3 : 0 ≤ |z0| * |z2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have e4 : 0 ≤ |z1| * |z2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have e5 : 0 ≤ z2 ^ 2 := sq_nonneg _
    have t0 := mul_le_mul_of_nonneg_right (show |gam00 S D Ψ α x| + 0.02 * (M3 * rho x / 3)
      ≤ rho x * (g00 + 0.02 * (M3 / 3)) by linarith) e0
    have t1 := mul_le_mul_of_nonneg_right (show |gam01 S D Ψ α x| + 0.02 * (2 * (M3 * rho x) / 3)
      ≤ rho x * (g01 + 0.02 * (2 * M3 / 3)) by linarith) e1
    have t2 := mul_le_mul_of_nonneg_right (show |gam11 S D Ψ α x| + 0.02 * (M3 * rho x / 3)
      ≤ rho x * (g11 + 0.02 * (M3 / 3)) by linarith) e2
    have t3 := mul_le_mul_of_nonneg_right (show |gam02 S D Ψ α x| + 0.02 * (M2 * rho x)
      ≤ rho x * (g02 + 0.02 * M2) by linarith) e3
    have t4 := mul_le_mul_of_nonneg_right (show |gam12 S D Ψ α x| + 0.02 * (M2 * rho x)
      ≤ rho x * (g12 + 0.02 * M2) by linarith) e4
    have t5 := mul_le_mul_of_nonneg_right (show |gam22 S D Ψ α x| + 0.02 * (2 * (M1 * rho x))
      ≤ rho x * (g22 + 0.02 * (2 * M1)) by linarith) e5
    have eq : rho x * qf p z0 z1 z2 = rho x * (g00 + 0.02 * (M3 / 3)) * z0 ^ 2
        + rho x * (g01 + 0.02 * (2 * M3 / 3)) * (|z0| * |z1|) + rho x * (g11 + 0.02 * (M3 / 3)) * z1 ^ 2
        + rho x * (g02 + 0.02 * M2) * (|z0| * |z2|) + rho x * (g12 + 0.02 * M2) * (|z1| * |z2|)
        + rho x * (g22 + 0.02 * (2 * M1)) * z2 ^ 2 := by
      simp only [qf, hpd, pcq]; ring
    rw [eq]; linarith
  have i0 : IntervalIntegrable (fun x => QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x)) volume 0 S.xChi0 :=
    ii_mono le_rfl h0.le h01.le iQ
  have iq : IntervalIntegrable (fun x => rho x * qf p (w x) (deriv w x) (iteratedDeriv 2 w x)) volume 0 S.xChi0 := by
    refine ContinuousOn.intervalIntegrable_of_Icc h0.le (EI.continuous_rho.continuousOn.mul ?_)
    simp only [qf]
    exact ((((((continuousOn_const.mul (cw0.pow 2)).add (continuousOn_const.mul (cw0.abs.mul cw1.abs))).add
      (continuousOn_const.mul (cw1.pow 2))).add (continuousOn_const.mul (cw0.abs.mul cw2.abs))).add
      (continuousOn_const.mul (cw1.abs.mul cw2.abs))).add (continuousOn_const.mul (cw2.pow 2)))
  calc _ ≤ ∫ x in (0 : ℝ)..S.xChi0, |QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x)| :=
        intervalIntegral.abs_integral_le_integral_abs h0.le
    _ ≤ ∫ x in (0 : ℝ)..S.xChi0, rho x * qf p (w x) (deriv w x) (iteratedDeriv 2 w x) :=
        intervalIntegral.integral_mono_on h0.le i0.abs iq hpt
    _ ≤ _ := hint

/-- Abstract pointwise strip bound (from the `qr_abs_le` form, `|z_r| ≤ S_r`, `K_r ≥ 0`). -/
theorem strip_pt_abs {Q g00 g01 g11 g02 g12 g22 K1 K2 K3 z0 z1 z2 S0 S1 S2 : ℝ}
    (hQ : |Q| ≤ (|g00| + 0.02 * (K3 / 3)) * z0 ^ 2 + (|g01| + 0.02 * (2 * K3 / 3)) * (|z0| * |z1|)
      + (|g11| + 0.02 * (K3 / 3)) * z1 ^ 2 + (|g02| + 0.02 * K2) * (|z0| * |z2|)
      + (|g12| + 0.02 * K2) * (|z1| * |z2|) + (|g22| + 0.02 * (2 * K1)) * z2 ^ 2)
    (r1 : 0 ≤ K1) (r2 : 0 ≤ K2) (r3 : 0 ≤ K3) (b0 : |z0| ≤ S0) (b1 : |z1| ≤ S1) (b2 : |z2| ≤ S2) :
    |Q| ≤ |g00| * S0 ^ 2 + |g01| * (S0 * S1) + |g11| * S1 ^ 2 + |g02| * (S0 * S2) + |g12| * (S1 * S2)
      + |g22| * S2 ^ 2 + |K3| * (0.02 * ((S0 + S1) ^ 2 / 3)) + |K2| * (0.02 * (S2 * (S0 + S1)))
      + |K1| * (0.02 * (2 * S2 ^ 2)) := by
  have p0 : 0 ≤ S0 := (abs_nonneg _).trans b0
  have p1 : 0 ≤ S1 := (abs_nonneg _).trans b1
  have y0 : z0 ^ 2 ≤ S0 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b0 2
  have y2 : z1 ^ 2 ≤ S1 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
  have y5 : z2 ^ 2 ≤ S2 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b2 2
  have y1 : |z0| * |z1| ≤ S0 * S1 := mul_le_mul b0 b1 (abs_nonneg _) p0
  have y3 : |z0| * |z2| ≤ S0 * S2 := mul_le_mul b0 b2 (abs_nonneg _) p0
  have y4 : |z1| * |z2| ≤ S1 * S2 := mul_le_mul b1 b2 (abs_nonneg _) p1
  have t0 := mul_le_mul_of_nonneg_left y0 (add_nonneg (abs_nonneg g00) (by linarith : (0 : ℝ) ≤ 0.02 * (K3 / 3)))
  have t1 := mul_le_mul_of_nonneg_left y1
    (add_nonneg (abs_nonneg g01) (by linarith : (0 : ℝ) ≤ 0.02 * (2 * K3 / 3)))
  have t2 := mul_le_mul_of_nonneg_left y2 (add_nonneg (abs_nonneg g11) (by linarith : (0 : ℝ) ≤ 0.02 * (K3 / 3)))
  have t3 := mul_le_mul_of_nonneg_left y3 (add_nonneg (abs_nonneg g02) (by linarith : (0 : ℝ) ≤ 0.02 * K2))
  have t4 := mul_le_mul_of_nonneg_left y4 (add_nonneg (abs_nonneg g12) (by linarith : (0 : ℝ) ≤ 0.02 * K2))
  have t5 := mul_le_mul_of_nonneg_left y5
    (add_nonneg (abs_nonneg g22) (by linarith : (0 : ℝ) ≤ 0.02 * (2 * K1)))
  rw [abs_of_nonneg r1, abs_of_nonneg r2, abs_of_nonneg r3]
  have eq : (|g00| + 0.02 * (K3 / 3)) * S0 ^ 2 + (|g01| + 0.02 * (2 * K3 / 3)) * (S0 * S1)
      + (|g11| + 0.02 * (K3 / 3)) * S1 ^ 2 + (|g02| + 0.02 * K2) * (S0 * S2) + (|g12| + 0.02 * K2) * (S1 * S2)
      + (|g22| + 0.02 * (2 * K1)) * S2 ^ 2
      = |g00| * S0 ^ 2 + |g01| * (S0 * S1) + |g11| * S1 ^ 2 + |g02| * (S0 * S2) + |g12| * (S1 * S2)
        + |g22| * S2 ^ 2 + K3 * (0.02 * ((S0 + S1) ^ 2 / 3)) + K2 * (0.02 * (S2 * (S0 + S1)))
        + K1 * (0.02 * (2 * S2 ^ 2)) := by ring
  linarith

/-- Abstract: integrability and integral bound of `Σ_{r ≤ 9} |u_r| c_r` from `∫|u_r| ≤ k_r`, `c_r ≥ 0`. -/
theorem int9_le {a b : ℝ} {u1 u2 u3 u4 u5 u6 u7 u8 u9 : ℝ → ℝ} {k1 k2 k3 k4 k5 k6 k7 k8 k9 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℝ}
    (i1 : IntervalIntegrable u1 volume a b) (i2 : IntervalIntegrable u2 volume a b)
    (i3 : IntervalIntegrable u3 volume a b) (i4 : IntervalIntegrable u4 volume a b)
    (i5 : IntervalIntegrable u5 volume a b) (i6 : IntervalIntegrable u6 volume a b)
    (i7 : IntervalIntegrable u7 volume a b) (i8 : IntervalIntegrable u8 volume a b)
    (i9 : IntervalIntegrable u9 volume a b)
    (j1 : ∫ x in a..b, |u1 x| ≤ k1) (j2 : ∫ x in a..b, |u2 x| ≤ k2) (j3 : ∫ x in a..b, |u3 x| ≤ k3)
    (j4 : ∫ x in a..b, |u4 x| ≤ k4) (j5 : ∫ x in a..b, |u5 x| ≤ k5) (j6 : ∫ x in a..b, |u6 x| ≤ k6)
    (j7 : ∫ x in a..b, |u7 x| ≤ k7) (j8 : ∫ x in a..b, |u8 x| ≤ k8) (j9 : ∫ x in a..b, |u9 x| ≤ k9)
    (n1 : 0 ≤ c1) (n2 : 0 ≤ c2) (n3 : 0 ≤ c3) (n4 : 0 ≤ c4) (n5 : 0 ≤ c5) (n6 : 0 ≤ c6) (n7 : 0 ≤ c7)
    (n8 : 0 ≤ c8) (n9 : 0 ≤ c9) :
    IntervalIntegrable (fun x => |u1 x| * c1 + |u2 x| * c2 + |u3 x| * c3 + |u4 x| * c4 + |u5 x| * c5
      + |u6 x| * c6 + |u7 x| * c7 + |u8 x| * c8 + |u9 x| * c9) volume a b ∧
    ∫ x in a..b, (|u1 x| * c1 + |u2 x| * c2 + |u3 x| * c3 + |u4 x| * c4 + |u5 x| * c5
      + |u6 x| * c6 + |u7 x| * c7 + |u8 x| * c8 + |u9 x| * c9)
      ≤ k1 * c1 + k2 * c2 + k3 * c3 + k4 * c4 + k5 * c5 + k6 * c6 + k7 * c7 + k8 * c8 + k9 * c9 := by
  have a1 := i1.abs.mul_const c1
  have a2 := i2.abs.mul_const c2
  have a3 := i3.abs.mul_const c3
  have a4 := i4.abs.mul_const c4
  have a5 := i5.abs.mul_const c5
  have a6 := i6.abs.mul_const c6
  have a7 := i7.abs.mul_const c7
  have a8 := i8.abs.mul_const c8
  have a9 := i9.abs.mul_const c9
  have s2 := a1.add a2
  have s3 := s2.add a3
  have s4 := s3.add a4
  have s5 := s4.add a5
  have s6 := s5.add a6
  have s7 := s6.add a7
  have s8 := s7.add a8
  refine ⟨s8.add a9, ?_⟩
  refine int_add_leX s8 a9 ?_ (int_abs_mul_leX n9 j9)
  refine int_add_leX s7 a8 ?_ (int_abs_mul_leX n8 j8)
  refine int_add_leX s6 a7 ?_ (int_abs_mul_leX n7 j7)
  refine int_add_leX s5 a6 ?_ (int_abs_mul_leX n6 j6)
  refine int_add_leX s4 a5 ?_ (int_abs_mul_leX n5 j5)
  refine int_add_leX s3 a4 ?_ (int_abs_mul_leX n4 j4)
  refine int_add_leX s2 a3 ?_ (int_abs_mul_leX n3 j3)
  exact int_add_leX a1 a2 (int_abs_mul_leX n1 j1) (int_abs_mul_leX n2 j2)

/-- Abstract linearisation `S_kS_l ≤ 0.02 S_k` (`Core.nlS*`). -/
theorem lin_strip {S0 S1 S2 s00 s01 s11 s02 s12 s22 sM1 sM2 sM3 : ℝ} (p0 : 0 ≤ S0) (p1 : 0 ≤ S1) (p2 : 0 ≤ S2)
    (hS0 : S0 ≤ 0.02) (hS1 : S1 ≤ 0.02) (hS2 : S2 ≤ 0.02) (n00 : 0 ≤ s00) (n01 : 0 ≤ s01) (n11 : 0 ≤ s11)
    (n02 : 0 ≤ s02) (n12 : 0 ≤ s12) (n22 : 0 ≤ s22) (nM1 : 0 ≤ sM1) (nM2 : 0 ≤ sM2) (nM3 : 0 ≤ sM3) :
    s00 * S0 ^ 2 + s01 * (S0 * S1) + s11 * S1 ^ 2 + s02 * (S0 * S2) + s12 * (S1 * S2) + s22 * S2 ^ 2
        + sM3 * (0.02 * ((S0 + S1) ^ 2 / 3)) + sM2 * (0.02 * (S2 * (S0 + S1))) + sM1 * (0.02 * (2 * S2 ^ 2))
      ≤ (0.02 * (s00 + s01 + s02) + 0.02 * (0.04 * sM3 / 3 + 0.02 * sM2)) * S0
        + (0.02 * (s11 + s12) + 0.02 * (0.04 * sM3 / 3 + 0.02 * sM2)) * S1
        + (0.02 * s22 + 2 * 0.02 * 0.02 * sM1) * S2 := by
  have q00 : S0 ^ 2 ≤ 0.02 * S0 := by rw [sq]; linarith [mul_le_mul_of_nonneg_left hS0 p0]
  have q11 : S1 ^ 2 ≤ 0.02 * S1 := by rw [sq]; linarith [mul_le_mul_of_nonneg_left hS1 p1]
  have q22 : S2 ^ 2 ≤ 0.02 * S2 := by rw [sq]; linarith [mul_le_mul_of_nonneg_left hS2 p2]
  have q01 : S0 * S1 ≤ 0.02 * S0 := by linarith [mul_le_mul_of_nonneg_left hS1 p0]
  have q02 : S0 * S2 ≤ 0.02 * S0 := by linarith [mul_le_mul_of_nonneg_left hS2 p0]
  have q12 : S1 * S2 ≤ 0.02 * S1 := by linarith [mul_le_mul_of_nonneg_left hS2 p1]
  have q3 : (S0 + S1) ^ 2 ≤ 0.04 * (S0 + S1) := by
    rw [sq]; linarith [mul_le_mul_of_nonneg_left (show S0 + S1 ≤ 0.04 by linarith) (add_nonneg p0 p1)]
  have q2 : S2 * (S0 + S1) ≤ 0.02 * (S0 + S1) := mul_le_mul_of_nonneg_right hS2 (add_nonneg p0 p1)
  have l00 := mul_le_mul_of_nonneg_left q00 n00
  have l11 := mul_le_mul_of_nonneg_left q11 n11
  have l22 := mul_le_mul_of_nonneg_left q22 n22
  have l01 := mul_le_mul_of_nonneg_left q01 n01
  have l02 := mul_le_mul_of_nonneg_left q02 n02
  have l12 := mul_le_mul_of_nonneg_left q12 n12
  have l3 := mul_le_mul_of_nonneg_left q3 nM3
  have l2 := mul_le_mul_of_nonneg_left q2 nM2
  have l1 := mul_le_mul_of_nonneg_left q22 nM1
  have e : sM3 * (0.02 * ((S0 + S1) ^ 2 / 3)) + sM2 * (0.02 * (S2 * (S0 + S1))) + sM1 * (0.02 * (2 * S2 ^ 2))
      = 0.02 / 3 * (sM3 * (S0 + S1) ^ 2) + 0.02 * (sM2 * (S2 * (S0 + S1))) + 0.04 * (sM1 * S2 ^ 2) := by ring
  linarith [l00, l11, l22, l01, l02, l12, l3, l2, l1, e]

/-- **The strip part** (M6a-3): `|∫_{x_χ₀}^{x_χ₁} QR| ≤ nlS₀S₀ + nlS₁S₁ + nlS₂S₂` (the `Core.nlS*` form). -/
theorem strip_qr_le (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (hbox : NlBox S α w S0 S1 S2 S3) {Ψ : ℝ → ℝ} {s00 s01 s11 s02 s12 s22 sM1 sM2 sM3 : ℝ}
    (hq : ∀ x ∈ Icc (0 : ℝ) S.xChi1, QRAt S D Ψ α x)
    (hsg : GamL1 S D Ψ α s00 s01 s11 s02 s12 s22) (hsm : RemL1 S D Ψ α sM1 sM2 sM3)
    (iQ : IntervalIntegrable (fun x => QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x)) volume 0 S.xChi1) :
    |∫ x in S.xChi0..S.xChi1, QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x)|
      ≤ (0.02 * (s00 + s01 + s02) + 0.02 * (0.04 * sM3 / 3 + 0.02 * sM2)) * S0
        + (0.02 * (s11 + s12) + 0.02 * (0.04 * sM3 / 3 + 0.02 * sM2)) * S1
        + (0.02 * s22 + 2 * 0.02 * 0.02 * sM1) * S2 := by
  obtain ⟨h0, h01, -⟩ := geoX hlo hhi
  obtain ⟨-, -, -, -, hss, hS0, hS1, hS2⟩ := hbox
  obtain ⟨g00, g01, g11, g02, g12, g22⟩ := hsg
  obtain ⟨K1, K2, K3, k1, k2, k3, hK⟩ := hsm
  have ab := h01.le
  obtain ⟨a0, a1, a2, -⟩ := hss _ ⟨le_rfl, ab⟩
  have p0 : 0 ≤ S0 := (abs_nonneg _).trans a0
  have p1 : 0 ≤ S1 := (abs_nonneg _).trans a1
  have p2 : 0 ≤ S2 := (abs_nonneg _).trans a2
  have hI := int9_le g00.1 g01.1 g11.1 g02.1 g12.1 g22.1 k3.1 k2.1 k1.1 g00.2 g01.2 g11.2 g02.2 g12.2 g22.2
    k3.2 k2.2 k1.2 (sq_nonneg S0) (mul_nonneg p0 p1) (sq_nonneg S1) (mul_nonneg p0 p2) (mul_nonneg p1 p2)
    (sq_nonneg S2) (by positivity : (0 : ℝ) ≤ 0.02 * ((S0 + S1) ^ 2 / 3))
    (by positivity : (0 : ℝ) ≤ 0.02 * (S2 * (S0 + S1))) (by positivity : (0 : ℝ) ≤ 0.02 * (2 * S2 ^ 2))
  have hpt : ∀ x ∈ Icc S.xChi0 S.xChi1, |QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x)|
      ≤ |gam00 S D Ψ α x| * S0 ^ 2 + |gam01 S D Ψ α x| * (S0 * S1) + |gam11 S D Ψ α x| * S1 ^ 2
        + |gam02 S D Ψ α x| * (S0 * S2) + |gam12 S D Ψ α x| * (S1 * S2) + |gam22 S D Ψ α x| * S2 ^ 2
        + |K3 x| * (0.02 * ((S0 + S1) ^ 2 / 3)) + |K2 x| * (0.02 * (S2 * (S0 + S1)))
        + |K1 x| * (0.02 * (2 * S2 ^ 2)) := by
    intro x hx
    obtain ⟨b0, b1, b2, -⟩ := hss x hx
    obtain ⟨r1, r2, r3⟩ := remBox_nonneg S D (hK x hx)
    exact strip_pt_abs (qr_abs_le S D (hq x ⟨h0.le.trans hx.1, hx.2⟩) (hK x hx) (b0.trans hS0) (b1.trans hS1) _)
      r1 r2 r3 b0 b1 b2
  have iQs : IntervalIntegrable (fun x => QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x)) volume
      S.xChi0 S.xChi1 := ii_mono h0.le ab le_rfl iQ
  have hlin := lin_strip p0 p1 p2 hS0 hS1 hS2 (nonneg_of_L1le ab g00) (nonneg_of_L1le ab g01)
    (nonneg_of_L1le ab g11) (nonneg_of_L1le ab g02) (nonneg_of_L1le ab g12) (nonneg_of_L1le ab g22)
    (nonneg_of_L1le ab k1) (nonneg_of_L1le ab k2) (nonneg_of_L1le ab k3)
  calc _ ≤ ∫ x in S.xChi0..S.xChi1, |QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x)| :=
        intervalIntegral.abs_integral_le_integral_abs ab
    _ ≤ ∫ x in S.xChi0..S.xChi1, (|gam00 S D Ψ α x| * S0 ^ 2 + |gam01 S D Ψ α x| * (S0 * S1)
          + |gam11 S D Ψ α x| * S1 ^ 2 + |gam02 S D Ψ α x| * (S0 * S2) + |gam12 S D Ψ α x| * (S1 * S2)
          + |gam22 S D Ψ α x| * S2 ^ 2 + |K3 x| * (0.02 * ((S0 + S1) ^ 2 / 3))
          + |K2 x| * (0.02 * (S2 * (S0 + S1))) + |K1 x| * (0.02 * (2 * S2 ^ 2))) :=
        intervalIntegral.integral_mono_on ab iQs.abs hI.1 hpt
    _ ≤ _ := hI.2
    _ ≤ _ := hlin

/-- **The linear strip part**: `|∫_{x_χ₀}^{x_χ₁} wΛ| ≤ sl|α|S₀`. -/
theorem strip_lin_le (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (hbox : NlBox S α w S0 S1 S2 S3) {L : ℝ → ℝ} {sl : ℝ} (hsl : L1le L S.xChi0 S.xChi1 (sl * |α|))
    (iL : IntervalIntegrable (fun x => w x * L x) volume 0 S.xChi1) :
    |∫ x in S.xChi0..S.xChi1, w x * L x| ≤ sl * (|α| * S0) := by
  obtain ⟨h0, h01, h1⟩ := geoX hlo hhi
  obtain ⟨-, -, -, -, hss, -, -, -⟩ := hbox
  have ab := h01.le
  obtain ⟨a0, -, -, -⟩ := hss _ ⟨le_rfl, ab⟩
  have p0 : 0 ≤ S0 := (abs_nonneg _).trans a0
  have iLs : IntervalIntegrable (fun x => w x * L x) volume S.xChi0 S.xChi1 := ii_mono h0.le ab le_rfl iL
  calc _ ≤ ∫ x in S.xChi0..S.xChi1, |w x * L x| := intervalIntegral.abs_integral_le_integral_abs ab
    _ ≤ ∫ x in S.xChi0..S.xChi1, S0 * |L x| := by
        refine intervalIntegral.integral_mono_on ab iLs.abs (hsl.1.abs.const_mul S0) fun x hx => ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hss x hx).1 (abs_nonneg _)
    _ = S0 * ∫ x in S.xChi0..S.xChi1, |L x| := intervalIntegral.integral_const_mul _ _
    _ ≤ S0 * (sl * |α|) := mul_le_mul_of_nonneg_left hsl.2 p0
    _ = sl * (|α| * S0) := by ring

/-- **One component** (M6a-4): `|(∫₀ᵇ wΛ + ∫₀ᵇ QR) − ∫₀ᵃ wΛ| ≤ qfN p A W₁ B + nlS-form + sl|α|S₀`. -/
theorem comp_bound (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hreg : EIReg D B w)
    (hbox : NlBox S α w S0 S1 S2 S3) {Ψ : ℝ → ℝ} {g00 g01 g11 g02 g12 g22 M1 M2 M3 : ℝ}
    {s00 s01 s11 s02 s12 s22 sM1 sM2 sM3 sl : ℝ}
    (hq : ∀ x ∈ Icc (0 : ℝ) S.xChi1, QRAt S D Ψ α x)
    (hg : ∀ x ∈ Icc (0 : ℝ) S.xChi0, GamPt S D Ψ α x (g00 * rho x) (g01 * rho x) (g11 * rho x) (g02 * rho x)
      (g12 * rho x) (g22 * rho x))
    (hm : ∀ x ∈ Icc (0 : ℝ) S.xChi0, RemBox S D Ψ α x (M1 * rho x) (M2 * rho x) (M3 * rho x))
    (hsg : GamL1 S D Ψ α s00 s01 s11 s02 s12 s22) (hsm : RemL1 S D Ψ α sM1 sM2 sM3)
    (hsl : L1le (Lam S D Ψ α) S.xChi0 S.xChi1 (sl * |α|))
    (iL : IntervalIntegrable (fun x => w x * Lam S D Ψ α x) volume 0 S.xChi1)
    (iQ : IntervalIntegrable (fun x => QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x)) volume 0 S.xChi1) :
    |((∫ x in (0 : ℝ)..S.xChi1, w x * Lam S D Ψ α x)
        + ∫ x in (0 : ℝ)..S.xChi1, QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x))
        - ∫ x in (0 : ℝ)..S.xChi0, w x * Lam S D Ψ α x|
      ≤ qfN (pcq g00 g01 g11 g02 g12 g22 M1 M2 M3) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B
        + (0.02 * (s00 + s01 + s02) + 0.02 * (0.04 * sM3 / 3 + 0.02 * sM2)) * S0
        + (0.02 * (s11 + s12) + 0.02 * (0.04 * sM3 / 3 + 0.02 * sM2)) * S1
        + (0.02 * s22 + 2 * 0.02 * 0.02 * sM1) * S2 + sl * (|α| * S0) := by
  obtain ⟨h0, h01, h1⟩ := geoX hlo hhi
  have sL : ∫ x in (0 : ℝ)..S.xChi1, w x * Lam S D Ψ α x
      = (∫ x in (0 : ℝ)..S.xChi0, w x * Lam S D Ψ α x) + ∫ x in S.xChi0..S.xChi1, w x * Lam S D Ψ α x :=
    (integral_add_adjacent_intervals (ii_mono le_rfl h0.le h01.le iL) (ii_mono h0.le h01.le le_rfl iL)).symm
  have sQ : ∫ x in (0 : ℝ)..S.xChi1, QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x)
      = (∫ x in (0 : ℝ)..S.xChi0, QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x))
        + ∫ x in S.xChi0..S.xChi1, QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x) :=
    (integral_add_adjacent_intervals (ii_mono le_rfl h0.le h01.le iQ) (ii_mono h0.le h01.le le_rfl iQ)).symm
  rw [sL, sQ]
  have c := core_qr_le hlo hhi hreg hbox hq hg hm iQ
  have s := strip_qr_le hlo hhi hbox hq hsg hsm iQ
  have l := strip_lin_le hlo hhi hbox hsl iL
  set I1 := (∫ x in (0 : ℝ)..S.xChi0, w x * Lam S D Ψ α x)
  set I2 := (∫ x in S.xChi0..S.xChi1, w x * Lam S D Ψ α x)
  set I3 := (∫ x in (0 : ℝ)..S.xChi0, QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x))
  set I4 := (∫ x in S.xChi0..S.xChi1, QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x))
  have e : I1 + I2 + (I3 + I4) - I1 = I3 + I4 + I2 := by ring
  rw [e]
  have t1 := abs_add_le (I3 + I4) I2
  have t2 := abs_add_le I3 I4
  linarith

end comp

/-! ### The reduction -/

theorem psiPair_eq0 (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) (S0 S1 S2 S3 : ℝ) :
    Psi0 (gvOf S D (0, 0, 0)) (msOf S D α 0 0 0 w S0 S1 S2 S3) = PsiPair S D 0 α w := rfl
theorem psiPair_eq1 (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) (S0 S1 S2 S3 : ℝ) :
    Psi1 (gvOf S D (0, 0, 0)) (msOf S D α 0 0 0 w S0 S1 S2 S3) = PsiPair S D 1 α w := rfl
theorem psiPair_eq2 (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) (S0 S1 S2 S3 : ℝ) :
    Psi2 (gvOf S D (0, 0, 0)) (msOf S D α 0 0 0 w S0 S1 S2 S3) = PsiPair S D 2 α w := rfl

/-- **M6a: `nlPair_reduction`.** -/
theorem nlPair_reduction : nlPair_reduction_statement := by
  intro S D C B hlo hhi hm2 hN hI hQ α w S0 S1 S2 S3 hreg htip hcons hbox
  have hα : |α| ≤ 5e-4 := hbox.1
  obtain ⟨h0, h01, h1⟩ := geoX hlo hhi
  obtain ⟨iL0, iQ0, e0⟩ := hI α w S0 S1 S2 S3 hreg htip hcons hbox 0
  obtain ⟨iL1, iQ1, e1⟩ := hI α w S0 S1 S2 S3 hreg htip hcons hbox 1
  obtain ⟨iL2, iQ2, e2⟩ := hI α w S0 S1 S2 S3 hreg htip hcons hbox 2
  have cw : ContinuousOn w (Icc 0 S.xChi0) := by
    have := (contOnX hreg hlo hhi (j := 0) (by norm_num)).mono (Icc_subset_Icc le_rfl h01.le)
    simpa [iteratedDeriv_zero] using this
  have hA : 0 ≤ (normsOf S w).A := Real.sqrt_nonneg _
  have hwA : ∫ x in (0 : ℝ)..S.xChi0, rho x * w x ^ 2 ≤ (normsOf S w).A ^ 2 :=
    wl2_sq_le h0.le (fun x _ => (rho_pos x).le) (core_normsX hreg hlo hhi).1
  have hoff : 0 ≤ C.offab := by
    have h := (hN.off 5e-4 (by norm_num)).2
    have : 0 ≤ C.offab * (5e-4 : ℝ) ^ 2 := (abs_nonneg _).trans h
    exact le_of_mul_le_mul_right (by simpa using this) (by norm_num)
  unfold NlPairV
  refine ⟨∫ x in (0 : ℝ)..S.xChi0, w x * Lam S D (PsiI S D 0) α x,
    ∫ x in (0 : ℝ)..S.xChi0, w x * Lam S D (PsiI S D 1) α x,
    ∫ x in (0 : ℝ)..S.xChi0, w x * Lam S D (PsiI S D 2) α x, ?_, ?_, ?_, ?_, ?_⟩
  · exact lam_gram hoff h0.le cw hA hwA (hN.lin0 α hα) (hN.lin1 α hα) (hN.off α hα)
  · exact lam_one hm2 h0.le cw hA hwA (hN.lin2 α hα)
  · rw [psiPair_eq0, e0]
    refine (comp_bound hlo hhi hreg hbox (fun x hx => hQ 0 α hα x hx) (hN.gq0 α hα) (hN.mc0 α hα) (hN.sg0 α hα)
      (hN.sm0 α hα) (hN.sl0 α hα) iL0 iQ0).trans (le_of_eq ?_)
    simp only [qfN, pcq, Jq0, nlS00, nlS01, nlS02, msOf]
  · rw [psiPair_eq1, e1]
    refine (comp_bound hlo hhi hreg hbox (fun x hx => hQ 1 α hα x hx) (hN.gq1 α hα) (hN.mc1 α hα) (hN.sg1 α hα)
      (hN.sm1 α hα) (hN.sl1 α hα) iL1 iQ1).trans (le_of_eq ?_)
    simp only [qfN, pcq, Jq1, nlS10, nlS11, nlS12, msOf]
  · rw [psiPair_eq2, e2]
    refine (comp_bound hlo hhi hreg hbox (fun x hx => hQ 2 α hα x hx) (hN.gq2 α hα) (hN.mc2 α hα) (hN.sg2 α hα)
      (hN.sm2 α hα) (hN.sl2 α hα) iL2 iQ2).trans (le_of_eq ?_)
    simp only [qfN, pcq, Jq2, nlS20, nlS21, nlS22, msOf]

/-- info: 'CWFlow.Hairclip.ModM.comp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms comp_bound

/-- info: 'CWFlow.Hairclip.ModM.nlPair_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nlPair_reduction

end CWFlow.Hairclip.ModM
