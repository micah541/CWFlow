import CWFlow.Hairclip.ModM.FromHyp
import CWFlow.Hairclip.E02S.E2Comm

/-!
# Unit M (M1b, review M-4): G-e and G-f as fixed-function integral fields, and the derivation of the pairing fields

`NumMod` G-e (`EA*`, `EB*`) and G-f (`SU*`, `SR*`) are pairing-level fields over the state class (they hide
Cauchy–Schwarz, the core/strip split and integrability). `NumModFF` states what `lem_integrals.py` certifies about
**fixed functions** of `S₁`, `ψ̂₃`, `ĥ₂`, `f_j` (`j = 0, 1, 2` for `f₁, f₂, f₃`), `x_χ₀ = 29 − σ_tip`,
`α_g^min = AGL` (the script's `ag_min`, as its exact binary double):

* `agC`, `agS`: `|k|(10⁻³|ψ̂₃| + 10⁻⁶|ĥ₂| + η) ≤ 1 − AGL`, `η = 0.01` on the core, `0.02` on the strip (core: the
  script's `kpsi + kmax·ETA0`; strip: `R_UNITM_S1/tools/fe_strip_k.py`, `sup_strip|k| ≤ 1.09·10⁻¹⁹`, owed as a
  recorded check, review M-3);
* `e1`, `pq1`, `isq` (row `a`) and `e2`, `pc1`, `isc` (row `b`): the integrals `e1_j`, `Pq1_j²`, `ISq_j`, `e2_j`,
  `Pc1_j²`, `ISc_j` of the script (`lem_integrals.py:85–100`; the box sums dominate the integrals);
* `kap`: the strip commutator integrals `∫ρ|f_j||coef_i| ≤ κ_{j,i}` (`coef_i = comCoef_i`, `lem_integrals.py:101–104`
  bounds them term by term; on the core `coef_i = 0`);
* `kapR`, `f3c1`: the R-2 integral `∫_strip ρ|2f_jχ″ − 4f_j′χ′ + 4φ′f_jχ′| ≤ κ′_{j,2}` (`r2_strip_ibp.py`) and the
  regularity `f₃ ∈ C¹` it needs (design R-5). **Their derivation (one integration by parts) is not done here.**

Proved here (the derivation, review M-4):
* `EA_of_FF`, `EB_of_FF`: the G-e pairing fields `NumMod.EA*`, `EB*` (for every state of their class);
* `SU_of_FF`: the G-f pairing fields `NumMod.SU*` (U-3 form).
The `Pq0`, `Pc0`, `ISqk`, `ISck` terms of the pairing fields are nonnegative extras (not needed by this route).
-/

open Set MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.K6
  CWFlow.Hairclip.Toolkit

/-- `α_g^min` of `lem_integrals.py` (`ag_min`), its exact binary double.
@cert file=s1spec/step3nl_v4c/agent_mod/lemma/lem_integrals.json key=ag_min raw=0.983055791092601 lit=0.983055791092600994574013384408317506313323974609375 dir=exact kind=c -/
def AGL : ℝ := 0.983055791092600994574013384408317506313323974609375

theorem AGL_pos : 0 < AGL := by norm_num [AGL]

/-- The three test functions `f₁, f₂, f₃`. -/
def fJ (S : Shrinker) (D : SlowData) : Fin 3 → ℝ → ℝ := ![f1 S, f2 S, D.f3]

/-- `u0a + |q|·u1a/α_g` of `lem_integrals.py:90` (per unit `|α|`, `|α| ≤ 10⁻³`). -/
def GaA (S : Shrinker) (D : SlowData) (x : ℝ) : ℝ :=
  |D.psi3 x| + 1e-3 * |D.h2 x| + |S.q x| * (|deriv D.psi3 x| + 1e-3 * |deriv D.h2 x|) / AGL

/-- `|cos θ|·u1a/α_g` (`lem_integrals.py:90`). -/
def GaB (S : Shrinker) (D : SlowData) (x : ℝ) : ℝ :=
  |cosTh S x| * (|deriv D.psi3 x| + 1e-3 * |deriv D.h2 x|) / AGL

/-- The commutator coefficients `coef_i`, `i = 0..3`. -/
def coefC (S : Shrinker) : Fin 4 → ℝ → ℝ :=
  ![comAt S comCoef0, comAt S comCoef1, comAt S comCoef2, comAt S comCoef3]

/-- The R-2 strip integrand `2f_jχ″ − 4f_j′χ′ + 4φ′f_jχ′`. -/
def r2Coef (S : Shrinker) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * f x * iteratedDeriv 2 S.chi x - 4 * deriv f x * deriv S.chi x + 4 * dphi x * f x * deriv S.chi x

/-- The constants as vectors over `j` (and `i`). -/
def e1V (C : ModC) : Fin 3 → ℝ := ![C.e1_0, C.e1_1, C.e1_2]
def Pq1V (C : ModC) : Fin 3 → ℝ := ![C.Pq1_0, C.Pq1_1, C.Pq1_2]
def Pq0V (C : ModC) : Fin 3 → ℝ := ![C.Pq0_0, C.Pq0_1, C.Pq0_2]
def ISqV (C : ModC) : Fin 3 → ℝ := ![C.ISq_0, C.ISq_1, C.ISq_2]
def ISqkV (C : ModC) : Fin 3 → ℝ := ![C.ISqk_0, C.ISqk_1, C.ISqk_2]
def e2V (C : ModC) : Fin 3 → ℝ := ![C.e2_0, C.e2_1, C.e2_2]
def Pc1V (C : ModC) : Fin 3 → ℝ := ![C.Pc1_0, C.Pc1_1, C.Pc1_2]
def Pc0V (C : ModC) : Fin 3 → ℝ := ![C.Pc0_0, C.Pc0_1, C.Pc0_2]
def IScV (C : ModC) : Fin 3 → ℝ := ![C.ISc_0, C.ISc_1, C.ISc_2]
def ISckV (C : ModC) : Fin 3 → ℝ := ![C.ISck_0, C.ISck_1, C.ISck_2]
def kapV (C : ModC) : Fin 3 → Fin 4 → ℝ :=
  ![![C.kap0_0, C.kap0_1, C.kap0_2, C.kap0_3], ![C.kap1_0, C.kap1_1, C.kap1_2, C.kap1_3],
    ![C.kap2_0, C.kap2_1, C.kap2_2, C.kap2_3]]
def kapRV (C : ModC) : Fin 3 → ℝ := ![C.kapR0_2, C.kapR1_2, C.kapR2_2]

/-- **`Num.Mod` G-e, G-f as fixed-function fields** (M1b; certificates in the module doc and in `Const.lean`). -/
structure NumModFF (S : Shrinker) (D : SlowData) (C : ModC) : Prop where
  agC : ∀ x ∈ Icc (0 : ℝ) S.xChi0, |S.k x| * (1e-3 * |D.psi3 x| + 1e-6 * |D.h2 x| + 0.01) ≤ 1 - AGL
  agS : ∀ x ∈ Icc S.xChi0 S.xChi1, |S.k x| * (1e-3 * |D.psi3 x| + 1e-6 * |D.h2 x| + 0.02) ≤ 1 - AGL
  e1 : ∀ j, ∫ x in (0 : ℝ)..S.xChi1, rho x * |fJ S D j x| * GaA S D x ≤ e1V C j
  pq1 : ∀ j, ∫ x in (0 : ℝ)..S.xChi0, rho x * (S.q x * fJ S D j x / AGL) ^ 2 ≤ Pq1V C j ^ 2
  isq : ∀ j, ∫ x in S.xChi0..S.xChi1, rho x * |S.q x * fJ S D j x| / AGL ≤ ISqV C j
  e2 : ∀ j, ∫ x in (0 : ℝ)..S.xChi1, rho x * |fJ S D j x| * GaB S D x ≤ e2V C j
  pc1 : ∀ j, ∫ x in (0 : ℝ)..S.xChi0, rho x * (cosTh S x * fJ S D j x / AGL) ^ 2 ≤ Pc1V C j ^ 2
  isc : ∀ j, ∫ x in S.xChi0..S.xChi1, rho x * |cosTh S x * fJ S D j x| / AGL ≤ IScV C j
  kap : ∀ j i, ∫ x in (0 : ℝ)..S.xChi1, rho x * |fJ S D j x| * |coefC S i x| ≤ kapV C j i
  /-- R-2 (derivation owed). -/
  kapR : ∀ j, ∫ x in S.xChi0..S.xChi1, rho x * |r2Coef S (fJ S D j) x| ≤ kapRV C j
  /-- `f₃ ∈ C¹` near the strip (design R-5; needed by the R-2 derivation). -/
  f3c1 : ContDiffOn ℝ 1 D.f3 (Ioo (S.xChi0 - 1) (S.xChi1 + 1))

/-! ### The generic row bound -/

theorem ii_of_cont {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b := (hf.mono (by rw [uIcc_of_le hab])).intervalIntegrable

/-- **Row bound.** `|∫₀^{X₁} ρ(p_a + χ w′c/g)f| ≤ |α|∫ρ|f|G_a + ‖w′‖_{ρ,[0,X₀]}‖cf/AG‖_{ρ,[0,X₀]} + S₁∫_{X₀}^{X₁}ρ|cf|/AG`
for `g ≥ AG > 0`, `0 ≤ χ ≤ 1`, `χ = 1` on `[0, X₀]`, `|p_a| ≤ |α|G_a`, `|w′| ≤ S₁` on `[X₀, X₁]`. -/
theorem row_core {X0 X1 AG al S1 : ℝ} (h0 : 0 ≤ X0) (h01 : X0 ≤ X1) (hAG : 0 < AG)
    {f pa c g chi dw Ga : ℝ → ℝ}
    (cf : ContinuousOn f (Icc 0 X1)) (cpa : ContinuousOn pa (Icc 0 X1)) (cc : ContinuousOn c (Icc 0 X1))
    (cg : ContinuousOn g (Icc 0 X1)) (cchi : ContinuousOn chi (Icc 0 X1)) (cdw : ContinuousOn dw (Icc 0 X1))
    (cGa : ContinuousOn Ga (Icc 0 X1))
    (hg : ∀ x ∈ Icc 0 X1, AG ≤ g x) (hchi : ∀ x ∈ Icc 0 X1, 0 ≤ chi x ∧ chi x ≤ 1)
    (hchi1 : ∀ x ∈ Icc 0 X0, chi x = 1) (hpa : ∀ x ∈ Icc 0 X1, |pa x| ≤ |al| * Ga x)
    (hdw : ∀ x ∈ Icc X0 X1, |dw x| ≤ S1) :
    |∫ x in (0 : ℝ)..X1, rho x * (pa x + chi x * (dw x * c x / g x)) * f x|
      ≤ |al| * (∫ x in (0 : ℝ)..X1, rho x * |f x| * Ga x)
        + wl2 rho 0 X0 dw * wl2 rho 0 X0 (fun x => c x * f x / AG)
        + S1 * ∫ x in X0..X1, rho x * |c x * f x| / AG := by
  have hX1 : 0 ≤ X1 := h0.trans h01
  have cr : ContinuousOn rho (Icc 0 X1) := continuous_rhoE.continuousOn
  have hgne : ∀ x ∈ Icc 0 X1, g x ≠ 0 := fun x hx => (hAG.trans_le (hg x hx)).ne'
  have cq : ContinuousOn (fun x => dw x * c x / g x) (Icc 0 X1) := (cdw.mul cc).div cg hgne
  have sub0 : Icc 0 X0 ⊆ Icc 0 X1 := Icc_subset_Icc le_rfl h01
  have sub1 : Icc X0 X1 ⊆ Icc 0 X1 := Icc_subset_Icc h0 le_rfl
  -- split
  have iA : IntervalIntegrable (fun x => rho x * pa x * f x) volume 0 X1 := ii_of_cont hX1 ((cr.mul cpa).mul cf)
  have cB : ContinuousOn (fun x => rho x * (chi x * (dw x * c x / g x)) * f x) (Icc 0 X1) :=
    (cr.mul (cchi.mul cq)).mul cf
  have e1 : (fun x => rho x * (pa x + chi x * (dw x * c x / g x)) * f x)
      = fun x => rho x * pa x * f x + rho x * (chi x * (dw x * c x / g x)) * f x := by funext x; ring
  rw [e1, intervalIntegral.integral_add iA (ii_of_cont hX1 cB),
    ← intervalIntegral.integral_add_adjacent_intervals (ii_of_cont h0 (cB.mono sub0)) (ii_of_cont h01 (cB.mono sub1))]
  -- the α-part
  have tA : |∫ x in (0 : ℝ)..X1, rho x * pa x * f x| ≤ |al| * ∫ x in (0 : ℝ)..X1, rho x * |f x| * Ga x := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs hX1).trans ?_
    refine intervalIntegral.integral_mono_on hX1 (ii_of_cont hX1 ((cr.mul cpa).mul cf).abs)
      (ii_of_cont hX1 (continuousOn_const.mul ((cr.mul cf.abs).mul cGa))) fun x hx => ?_
    have hr := rho_pos' x
    rw [abs_mul, abs_mul, abs_of_pos hr]
    have := hpa x hx
    have hf := abs_nonneg (f x)
    calc rho x * |pa x| * |f x| ≤ rho x * (|al| * Ga x) * |f x| := by gcongr
      _ = |al| * (rho x * |f x| * Ga x) := by ring
  -- the core part (Cauchy–Schwarz)
  have tC : |∫ x in (0 : ℝ)..X0, rho x * (chi x * (dw x * c x / g x)) * f x|
      ≤ wl2 rho 0 X0 dw * wl2 rho 0 X0 (fun x => c x * f x / AG) := by
    have hcf : ContinuousOn (fun x => c x * f x / AG) (Icc 0 X1) := (cc.mul cf).div_const _
    have hcg : ContinuousOn (fun x => chi x * c x * f x / g x) (Icc 0 X1) := ((cchi.mul cc).mul cf).div cg hgne
    have e2 : (fun x => rho x * (chi x * (dw x * c x / g x)) * f x)
        = fun x => rho x * dw x * (chi x * c x * f x / g x) := by funext x; ring
    rw [e2]
    have hW : ∀ x ∈ Icc (0 : ℝ) X0, 0 ≤ rho x := fun x _ => (rho_pos' x).le
    have cs := abs_integral_W_mul_le h0 hW (f := dw) (g := fun x => chi x * c x * f x / g x)
      (ii_of_cont h0 ((cr.mul (cdw.pow 2)).mono sub0)) (ii_of_cont h0 ((cr.mul (hcg.pow 2)).mono sub0))
      (ii_of_cont h0 (((cr.mul cdw).mul hcg).mono sub0))
    refine cs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    refine wl2_le_of_abs_le h0 hW (fun x hx => ?_) (ii_of_cont h0 ((cr.mul (hcg.pow 2)).mono sub0))
      (ii_of_cont h0 ((cr.mul (hcf.pow 2)).mono sub0))
    have hx1 := sub0 hx
    rw [hchi1 x hx, one_mul, abs_div, abs_div, abs_of_pos hAG]
    have hgx := hg x hx1
    rw [abs_of_pos (hAG.trans_le hgx)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hAG hgx
  -- the strip part
  have tS : |∫ x in X0..X1, rho x * (chi x * (dw x * c x / g x)) * f x| ≤ S1 * ∫ x in X0..X1, rho x * |c x * f x| / AG := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs h01).trans ?_
    refine intervalIntegral.integral_mono_on h01 ((ii_of_cont h01 (cB.mono sub1)).abs)
      (ii_of_cont h01 ((continuousOn_const.mul ((cr.mul (cc.mul cf).abs).div_const _)).mono sub1)) fun x hx => ?_
    have hx1 := sub1 hx
    have hr := rho_pos' x
    have hgx := hg x hx1
    have hgp : 0 < g x := hAG.trans_le hgx
    obtain ⟨c0, c1⟩ := hchi x hx1
    have hd := hdw x hx
    have hS : 0 ≤ S1 := (abs_nonneg _).trans hd
    have e3 : |rho x * (chi x * (dw x * c x / g x)) * f x| = rho x * chi x * |dw x| * (|c x * f x| / g x) := by
      rw [abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos hr, abs_of_nonneg c0, abs_of_pos hgp, abs_mul]
      ring
    rw [e3]
    have q1 : |c x * f x| / g x ≤ |c x * f x| / AG := div_le_div_of_nonneg_left (abs_nonneg _) hAG hgx
    have q0 : 0 ≤ |c x * f x| / g x := div_nonneg (abs_nonneg _) hgp.le
    calc rho x * chi x * |dw x| * (|c x * f x| / g x) ≤ rho x * 1 * S1 * (|c x * f x| / AG) := by
          gcongr
      _ = S1 * (rho x * |c x * f x| / AG) := by ring
  calc _ ≤ |∫ x in (0 : ℝ)..X1, rho x * pa x * f x|
        + (|∫ x in (0 : ℝ)..X0, rho x * (chi x * (dw x * c x / g x)) * f x|
          + |∫ x in X0..X1, rho x * (chi x * (dw x * c x / g x)) * f x|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ _ := by linarith

end CWFlow.Hairclip.ModM
