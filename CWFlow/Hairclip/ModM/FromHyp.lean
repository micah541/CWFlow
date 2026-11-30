import CWFlow.Hairclip.ModM.E0Facts
import CWFlow.Hairclip.E02S.B1c16

/-!
# Unit M stage 1 (fix round UNITM_S1b): the three modulation exports from `ModHyp` directly

Review `R_UNITM_S1/REVIEW_UNITM_S1.md` M-1, M-2: with the two added `ModHyp` fields (`numT` for `F_n`, `d1core` for the
core `w′` box) every field of `Exports.StatePieces` and the `NlBox` are proved here from `ModHyp` (and, for the strip
sups, from `EIS.SupHyp`):

* `ipRho_pMod`: the linearity of the `χM` pairing (`χM = −βg₀ − 2αβχĥ₂ − af₁ − bf₂ + aχA₁(u) + bχB₁(u)`; the
  continuity of `A₁(u)`, `B₁(u)` from `E02S.cont_MAt` at `(1,0,0)`, `(0,1,0)`);
* `sys_of`: `MPieces.sys0..2` (the split `E02S.split_generic` of `ModEq` + `ipRho_pMod`);
* `lin3_of`: `|⟨Lw̃, f₃⟩| ≤ ε₁A` (G-c, `w̃ ⊥ f₃`, Cauchy–Schwarz with the `L²(ρ)` integrability of `u₃`);
* `forc_of`: `|Σ h_j⟨χΦ_F, f_j⟩| ≤ ‖χΦ_F‖ (hᵀ Gram(f) h)^{1/2}` (linearity + Cauchy–Schwarz);
* `mbox_of`: `MBox` from `ValidityBox` (`A, W₁ ≤ 10⁻³`, `|α| ≤ 5·10⁻⁴`) and the strip bounds;
* `stripSup_of`: the strip sups `S_r := min(P.·, 0.02)`, `S₃ := P.supv2` from `SupHyp` + `ValidityBox`
  (`vOf w = w′` on `[16.25, 57]`; the `derivWithin` form of `ValidityBox.strip`);
* `pieces_of_hyp`: `StatePieces` + `NlPairV` for any strip bounds;
* `modBounds_holds`, `modBoundsR2_holds`, `modFine_holds`: the three export statements of `Statement.lean`.
-/

open Set MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.K6

variable {S : Shrinker} {D : SlowData}

/-! ### Linearity of `ipRho` -/

theorem ga_rho : GA S.xChi1 rho := ga_cont_global (S := S) continuous_rhoE

theorem ii_of_ga (hhi : S.sigmaTip ≤ -2.249) {f g : ℝ → ℝ} (hf : GA S.xChi1 f) (hg : GA S.xChi1 g) :
    IntervalIntegrable (fun x => rho x * f x * g x) volume 0 S.xChi1 :=
  ((ga_rho.mul hf).mul hg).ii (xChi1_nonneg' hhi)

theorem ipRho_add (hhi : S.sigmaTip ≤ -2.249) {f g k : ℝ → ℝ} (hf : GA S.xChi1 f) (hg : GA S.xChi1 g)
    (hk : GA S.xChi1 k) : ipRho S (fun x => f x + g x) k = ipRho S f k + ipRho S g k := by
  unfold ipRho
  have e : (fun x => rho x * (f x + g x) * k x) = fun x => rho x * f x * k x + rho x * g x * k x := by
    funext x; ring
  rw [e, integral_add (ii_of_ga hhi hf hk) (ii_of_ga hhi hg hk)]

theorem ipRho_cmul (c : ℝ) (f k : ℝ → ℝ) : ipRho S (fun x => c * f x) k = c * ipRho S f k := by
  unfold ipRho
  have e : (fun x => rho x * (c * f x) * k x) = fun x => c * (rho x * f x * k x) := by funext x; ring
  rw [e, intervalIntegral.integral_const_mul]

/-- `ipRho (a f + b g + c h) k`, `GA` functions. -/
theorem ipRho_lin3 (hhi : S.sigmaTip ≤ -2.249) {f g h k : ℝ → ℝ} (hf : GA S.xChi1 f) (hg : GA S.xChi1 g)
    (hh : GA S.xChi1 h) (hk : GA S.xChi1 k) (a b c : ℝ) :
    ipRho S (fun x => a * f x + b * g x + c * h x) k = a * ipRho S f k + b * ipRho S g k + c * ipRho S h k := by
  have c2 : GA S.xChi1 fun _ : ℝ => a := ga_cont_global (S := S) continuous_const
  have c3 : GA S.xChi1 fun _ : ℝ => b := ga_cont_global (S := S) continuous_const
  have c4 : GA S.xChi1 fun _ : ℝ => c := ga_cont_global (S := S) continuous_const
  have g1 : GA S.xChi1 fun x => a * f x := c2.mul hf
  have g2 : GA S.xChi1 fun x => b * g x := c3.mul hg
  have g3 : GA S.xChi1 fun x => c * h x := c4.mul hh
  rw [show (fun x => a * f x + b * g x + c * h x) = fun x => (fun y => a * f y + b * g y) x + c * h x from rfl,
    ipRho_add hhi (g1.add g2) g3 hk, ipRho_add hhi g1 g2 hk, ipRho_cmul, ipRho_cmul, ipRho_cmul]

/-! ### The `χM` pairing -/

theorem ga_g0 : GA S.xChi1 (g0 S D) := ga_cont_global (cont_chi.mul D.psi3_contDiff.continuous)

theorem chiA1_eq (α : ℝ) (w : ℝ → ℝ) : chiA1 S D α w = fun x => pMod S D α 1 0 0 w x + f1 S x := by
  funext x; simp only [chiA1, pMod, MAt, f1]; ring

theorem chiB1_eq (α : ℝ) (w : ℝ → ℝ) : chiB1 S D α w = fun x => pMod S D α 0 1 0 w x + f2 S x := by
  funext x; simp only [chiB1, pMod, MAt, f2]; ring

theorem pMod_eq (α a b β : ℝ) (w : ℝ → ℝ) : pMod S D α a b β w = fun x =>
    (-β * g0 S D x + -(2 * α * β) * chiH2 S D x + -a * f1 S x)
      + (-b * f2 S x + a * chiA1 S D α w x + b * chiB1 S D α w x) := by
  funext x; simp only [pMod, MAt, g0, chiH2, f1, f2, chiA1, chiB1]; ring

section hyp

variable {C : E02C} {B : Finset ℝ} {α : ℝ} {w : ℝ → ℝ}
  (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hr : EIReg D B w) (hT : NumE0T S D C)
  (hag : 0 < C.AG_MIN) (h0 : E0Box α w)

include hlo hr hT hag h0

theorem ga_pMod (a b β : ℝ) : GA S.xChi1 (pMod S D α a b β w) :=
  (ga_cont_global cont_chi).mul (GA.of_cont (cont_MAt hlo hr hT hag h0 a b β))

theorem ga_chiA1 : GA S.xChi1 (chiA1 S D α w) := by
  rw [chiA1_eq]; exact (ga_pMod hlo hr hT hag h0 1 0 0).add ga_f1

theorem ga_chiB1 : GA S.xChi1 (chiB1 S D α w) := by
  rw [chiB1_eq]; exact (ga_pMod hlo hr hT hag h0 0 1 0).add ga_f2

include hhi in
/-- **Linearity of the `χM` pairing.** -/
theorem ipRho_pMod (a b β : ℝ) {g : ℝ → ℝ} (hg : GA S.xChi1 g) :
    ipRho S (pMod S D α a b β w) g
      = -β * ipRho S (g0 S D) g - 2 * α * β * ipRho S (chiH2 S D) g - a * ipRho S (f1 S) g
        - b * ipRho S (f2 S) g + a * ipRho S (chiA1 S D α w) g + b * ipRho S (chiB1 S D α w) g := by
  have gA := ga_chiA1 hlo hr hT hag h0
  have gB := ga_chiB1 hlo hr hT hag h0
  have gh : GA S.xChi1 (chiH2 S D) := ga_chiH2
  have gf1 : GA S.xChi1 (f1 S) := ga_f1
  have gf2 : GA S.xChi1 (f2 S) := ga_f2
  have k1 : GA S.xChi1 fun x => -β * g0 S D x + -(2 * α * β) * chiH2 S D x + -a * f1 S x :=
    (((ga_cont_global (S := S) continuous_const).mul ga_g0).add
      ((ga_cont_global (S := S) continuous_const).mul gh)).add ((ga_cont_global (S := S) continuous_const).mul gf1)
  have k2 : GA S.xChi1 fun x => -b * f2 S x + a * chiA1 S D α w x + b * chiB1 S D α w x :=
    (((ga_cont_global (S := S) continuous_const).mul gf2).add
      ((ga_cont_global (S := S) continuous_const).mul gA)).add ((ga_cont_global (S := S) continuous_const).mul gB)
  rw [pMod_eq, ipRho_add hhi k1 k2 hg, ipRho_lin3 hhi ga_g0 gh gf1 hg, ipRho_lin3 hhi gf2 gA gB hg]
  ring

end hyp

/-! ### Cauchy–Schwarz with an `L²(ρ)` factor -/

theorem ii_rho_mul_L2 {b : ℝ} (hb : 0 ≤ b) {f g : ℝ → ℝ} (hf : GA b f)
    (hg2 : IntervalIntegrable (fun x => rho x * g x ^ 2) volume 0 b)
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioc 0 b))) :
    IntervalIntegrable (fun x => rho x * f x * g x) volume 0 b := by
  have gr : GA b rho := GA.of_cont continuous_rhoE.continuousOn
  have hf2 : IntervalIntegrable (fun x => rho x * f x ^ 2) volume 0 b := by
    have := (gr.mul (hf.mul hf)).ii hb
    exact this.congr (fun x _ => by ring)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb] at hf2 hg2 ⊢
  refine Integrable.mono' ((hf2.add hg2).div_const 2)
    ((continuous_rhoE.aestronglyMeasurable.mul hf.1).mul hgm) (Eventually.of_forall fun x => ?_)
  have hr := rho_pos' x
  rw [Real.norm_eq_abs]
  show |rho x * f x * g x| ≤ (rho x * f x ^ 2 + rho x * g x ^ 2) / 2
  rw [abs_mul, abs_mul, abs_of_pos hr]
  have e1 := sq_abs (f x)
  have e2 := sq_abs (g x)
  nlinarith [mul_nonneg hr.le (sq_nonneg (|f x| - |g x|))]

theorem ipRho_cs_L2 (hhi : S.sigmaTip ≤ -2.249) {f g : ℝ → ℝ} (hf : GA S.xChi1 f)
    (hg2 : IntervalIntegrable (fun x => rho x * g x ^ 2) volume 0 S.xChi1)
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioc 0 S.xChi1))) :
    |ipRho S f g| ≤ nrm S f * nrm S g := by
  have hb := xChi1_nonneg' hhi
  have gr : GA S.xChi1 rho := ga_rho
  have h1 : IntervalIntegrable (fun x => rho x * f x ^ 2) volume 0 S.xChi1 := by
    have := (gr.mul (hf.mul hf)).ii hb
    exact this.congr (fun x _ => by ring)
  exact Toolkit.abs_integral_W_mul_le hb (fun x _ => (rho_pos' x).le) h1 hg2 (ii_rho_mul_L2 hb hf hg2 hgm)

theorem normsA_eq (w : ℝ → ℝ) : (normsOf S w).A = nrm S (wTilde S w) := by
  show Real.sqrt (normRhoSq S (iteratedDeriv 0 (wTilde S w))) = _
  rw [iteratedDeriv_zero]; rfl

theorem sqrt_le_milli {x : ℝ} (h : x ≤ (1e-3) ^ 2) : Real.sqrt x ≤ 1e-3 :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by norm_num))

/-! ### The pieces from `ModHyp` -/

section pieces

variable {C : ModC} {CE : EIC} {C2 : E02C} {B : Finset ℝ} {α a b β : ℝ} {w : ℝ → ℝ}

/-- `MPieces.sys0..2`: the modulation system from `ModEq` (split + linearity of the `χM` pairing). -/
theorem sys_of (H : ModHyp S D C CE C2 B α a b β w) (G' : ℝ × ℝ × ℝ) (S0 S1 S2 S3 : ℝ) :
    let v := gvOf S D G'
    let m := msOf S D α a b β w S0 S1 S2 S3
    (m.a * (v.m00 + m.e00) + m.b * (v.m01 + m.e10) + m.β * (v.r0 + m.e20) = m.l0 + m.s0 + m.f0 + m.n0) ∧
    (m.a * (v.m01 + m.e01) + m.b * (v.m11 + m.e11) + m.β * (v.r1 + m.e21) = m.l1 + m.s1 + m.f1 + m.n1) ∧
    (m.a * (v.c0 + m.e02) + m.b * (v.c1 + m.e12) + m.β * (v.g33 + m.e22) = m.l2 + m.s2 + m.f2 + m.n2) := by
  intro v m
  have hlo := H.tipLo; have hhi := H.tipHi
  have gf1 : GA S.xChi1 (f1 S) := ga_f1
  have gf2 : GA S.xChi1 (f2 S) := ga_f2
  have gf3 : GA S.xChi1 D.f3 := ga_cont_global H.f3c
  have s1 := split_generic hlo hhi H.reg H.tip H.e0t H.agmin H.e0box a b β gf1
  have s2 := split_generic hlo hhi H.reg H.tip H.e0t H.agmin H.e0box a b β gf2
  have s3 := split_generic hlo hhi H.reg H.tip H.e0t H.agmin H.e0box a b β gf3
  have p1 := ipRho_pMod hlo hhi H.reg H.e0t H.agmin H.e0box a b β gf1
  have p2 := ipRho_pMod hlo hhi H.reg H.e0t H.agmin H.e0box a b β gf2
  have p3 := ipRho_pMod hlo hhi H.reg H.e0t H.agmin H.e0box a b β gf3
  obtain ⟨q1, q2, q3⟩ := H.modEq
  have hc := ipRho_comm S (f2 S) (f1 S)
  simp only [v, m, gvOf, msOf]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination s1 - q1 + p1 - b * hc
  · linear_combination s2 - q2 + p2
  · linear_combination s3 - q3 + p3

/-- `MPieces.lin3`: `|⟨Lw̃, f₃⟩| ≤ ε₁A`. -/
theorem lin3_of (H : ModHyp S D C CE C2 B α a b β w) :
    |ipRho S (pLin S w) D.f3| ≤ C2.EPS1 * (normsOf S w).A := by
  obtain ⟨u3, hu3, hn, hii, hm⟩ := H.num.u3
  have e := hu3 (wTilde S w) (specClass_wTilde H.tipLo H.tipHi H.reg H.tip)
  have e' : ipRho S (pLin S w) D.f3 = ipRho S (wTilde S w) u3 := by
    show ipRho S (LAt S (wTilde S w)) D.f3 = _
    rw [e, H.cons.2.2, mul_zero, add_zero]
  rw [e', normsA_eq]
  have gw : GA S.xChi1 (wTilde S w) := GA.of_cont (cont_wTilde H.tipLo H.reg)
  have cs := ipRho_cs_L2 H.tipHi gw hii hm
  have p := Real.sqrt_nonneg (normRhoSq S (wTilde S w))
  calc |ipRho S (wTilde S w) u3| ≤ nrm S (wTilde S w) * nrm S u3 := cs
    _ ≤ nrm S (wTilde S w) * C2.EPS1 := mul_le_mul_of_nonneg_left hn p
    _ = C2.EPS1 * nrm S (wTilde S w) := by ring

/-- `MPieces.forc`: linearity + Cauchy–Schwarz. -/
theorem forc_of (H : ModHyp S D C CE C2 B α a b β w) (h0 h1 h2 : ℝ) :
    |h0 * ipRho S (pForc S D α) (f1 S) + h1 * ipRho S (pForc S D α) (f2 S) + h2 * ipRho S (pForc S D α) D.f3|
      ≤ nrm S (pForc S D α) * Real.sqrt (ipRho S (f1 S) (f1 S) * h0 ^ 2 + 2 * ipRho S (f1 S) (f2 S) * (h0 * h1)
        + 2 * ipRho S (f1 S) D.f3 * (h0 * h2) + ipRho S (f2 S) (f2 S) * h1 ^ 2
        + 2 * ipRho S (f2 S) D.f3 * (h1 * h2) + ipRho S D.f3 D.f3 * h2 ^ 2) := by
  have hhi := H.tipHi
  have gf1 : GA S.xChi1 (f1 S) := ga_f1
  have gf2 : GA S.xChi1 (f2 S) := ga_f2
  have gf3 : GA S.xChi1 D.f3 := ga_cont_global H.f3c
  have gF : GA S.xChi1 (pForc S D α) :=
    (ga_cont_global cont_chi).mul (GA.of_cont (cont_PhiF H.tipLo H.e0t H.agmin H.e0box))
  set g : ℝ → ℝ := fun x => h0 * f1 S x + h1 * f2 S x + h2 * D.f3 x with hgdef
  have gg : GA S.xChi1 g :=
    (((ga_cont_global (S := S) continuous_const).mul gf1).add
      ((ga_cont_global (S := S) continuous_const).mul gf2)).add ((ga_cont_global (S := S) continuous_const).mul gf3)
  have eF : ipRho S (pForc S D α) g
      = h0 * ipRho S (pForc S D α) (f1 S) + h1 * ipRho S (pForc S D α) (f2 S) + h2 * ipRho S (pForc S D α) D.f3 := by
    rw [ipRho_comm, hgdef, ipRho_lin3 hhi gf1 gf2 gf3 gF, ipRho_comm S (f1 S), ipRho_comm S (f2 S),
      ipRho_comm S D.f3]
  have e1 : ipRho S g (f1 S) = h0 * ipRho S (f1 S) (f1 S) + h1 * ipRho S (f2 S) (f1 S) + h2 * ipRho S D.f3 (f1 S) :=
    ipRho_lin3 hhi gf1 gf2 gf3 gf1 h0 h1 h2
  have e2 : ipRho S g (f2 S) = h0 * ipRho S (f1 S) (f2 S) + h1 * ipRho S (f2 S) (f2 S) + h2 * ipRho S D.f3 (f2 S) :=
    ipRho_lin3 hhi gf1 gf2 gf3 gf2 h0 h1 h2
  have e3 : ipRho S g D.f3 = h0 * ipRho S (f1 S) D.f3 + h1 * ipRho S (f2 S) D.f3 + h2 * ipRho S D.f3 D.f3 :=
    ipRho_lin3 hhi gf1 gf2 gf3 gf3 h0 h1 h2
  have egg : ipRho S g g = h0 * ipRho S (f1 S) g + h1 * ipRho S (f2 S) g + h2 * ipRho S D.f3 g := by
    rw [hgdef, ipRho_lin3 hhi gf1 gf2 gf3 gg]
  have c1 := ipRho_comm S (f1 S) g
  have c2 := ipRho_comm S (f2 S) g
  have c3 := ipRho_comm S D.f3 g
  have d1 := ipRho_comm S (f2 S) (f1 S)
  have d2 := ipRho_comm S D.f3 (f1 S)
  have d3 := ipRho_comm S D.f3 (f2 S)
  have hQ : normRhoSq S g = ipRho S (f1 S) (f1 S) * h0 ^ 2 + 2 * ipRho S (f1 S) (f2 S) * (h0 * h1)
        + 2 * ipRho S (f1 S) D.f3 * (h0 * h2) + ipRho S (f2 S) (f2 S) * h1 ^ 2
        + 2 * ipRho S (f2 S) D.f3 * (h1 * h2) + ipRho S D.f3 D.f3 * h2 ^ 2 := by
    rw [normRhoSq_eq_ipRho, egg, c1, c2, c3]
    rw [e1, e2, e3]
    linear_combination (h0 * h1) * d1 + (h0 * h2) * d2 + (h1 * h2) * d3
  rw [← eF, ← hQ]
  exact ipRho_cs hhi gF gg

theorem mbox_of (H : ModHyp S D C CE C2 B α a b β w) {S0 S1 S2 S3 : ℝ} (h00 : 0 ≤ S0) (h0M : S0 ≤ 0.02)
    (h10 : 0 ≤ S1) (h1M : S1 ≤ 0.02) (h20 : 0 ≤ S2) (h2M : S2 ≤ 0.02) (h30 : 0 ≤ S3) :
    MBox (msOf S D α a b β w S0 S1 S2 S3) where
  al0 := abs_nonneg α
  alM := by show |α| ≤ 0.0005; have := H.valid.alpha; norm_num at this ⊢; exact this
  A0 := Real.sqrt_nonneg _
  AM := by show Real.sqrt (shapeRhoSq S w 0) ≤ 0.001; exact (sqrt_le_milli H.valid.A).trans (by norm_num)
  W0 := Real.sqrt_nonneg _
  WM := by show Real.sqrt (shapeRhoSq S w 1) ≤ 0.001; exact (sqrt_le_milli H.valid.W1).trans (by norm_num)
  B0 := Real.sqrt_nonneg _
  F0 := Real.sqrt_nonneg _
  S00 := h00
  S0M := h0M
  S10 := h10
  S1M := h1M
  S20 := h20
  S2M := h2M
  S30 := h30

theorem hFn_of (H : ModHyp S D C CE C2 B α a b β w) (hα : |α| ≤ 2.5e-4) : nrm S (pForc S D α) ≤ Fn CE |α| := by
  have h := H.numT.FN α hα
  have e : α ^ 2 = |α| ^ 2 := (sq_abs α).symm
  rw [e] at h
  exact h

end pieces

/-! ### Strip sups -/

theorem iteratedDerivWithin_Icc_int {f : ℝ → ℝ} {a b x : ℝ} (n : ℕ) (hx : x ∈ Ioo a b) :
    iteratedDerivWithin n f (Icc a b) x = iteratedDeriv n f x := by
  have h1 : iteratedDerivWithin n f (Icc a b ∩ Ioo a b) x = iteratedDerivWithin n f (Icc a b) x := by
    simp only [iteratedDerivWithin]
    rw [iteratedFDerivWithin_inter' (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx))]
  rw [← h1, inter_eq_right.2 Ioo_subset_Icc_self]
  exact iteratedDerivWithin_of_isOpen isOpen_Ioo hx

theorem strip_mem (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {x : ℝ}
    (hx : x ∈ Icc S.xChi0 S.xChi1) :
    x ∈ Icc xIR1 34.25 ∧ x ∈ Ioo (16.25 : ℝ) 57 ∧ x ∈ Ioo (-XS) XS ∧ x ∈ Icc (0 : ℝ) 34.25 := by
  have a1 : 31.249 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have a2 : S.xChi1 ≤ 34.25 := by unfold Shrinker.xChi1; linarith
  have b1 := hx.1; have b2 := hx.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (try simp only [xIR1, XS]) <;> linarith

theorem strip_jets {w : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo (16.25 : ℝ) 57) :
    vOf w x = deriv w x ∧ deriv (vOf w) x = iteratedDeriv 2 w x ∧
      iteratedDeriv 2 (vOf w) x = iteratedDeriv 3 w x := by
  have hev : vOf w =ᶠ[𝓝 x] deriv w :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => vOf_Z1 w ⟨hy.1.le, hy.2.le⟩
  refine ⟨hev.eq_of_nhds, ?_, ?_⟩
  · rw [hev.deriv_eq, iteratedDeriv_succ, iteratedDeriv_one]
  · rw [hev.iteratedDeriv_eq 2]; exact (congrFun (iteratedDeriv_succ' (n := 2) (f := w)) x).symm

/-- The validity box in the `deriv` form on the strip. -/
theorem valid_strip {α : ℝ} {w : ℝ → ℝ} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (hv : ValidityBox S α w) {x : ℝ} (hx : x ∈ Icc S.xChi0 S.xChi1) :
    |w x| ≤ 0.02 ∧ |deriv w x| ≤ 0.02 ∧ |iteratedDeriv 2 w x| ≤ 0.02 := by
  obtain ⟨_, _, h3, h4⟩ := strip_mem hlo hhi hx
  obtain ⟨v0, v1, v2⟩ := hv.strip x hx
  refine ⟨v0, ?_, ?_⟩
  · rwa [wD1_eq_deriv h4] at v1
  · unfold wD2 at v2; rwa [iteratedDerivWithin_Icc_int 2 h3] at v2

/-- **The strip sups from `SupHyp`** (`S_r := min(P.·, 0.02)`, `S₃ := P.supv2`). -/
theorem stripSup_of {α : ℝ} {w : ℝ → ℝ} {P : EISup} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (hv : ValidityBox S α w) (hP : SupHyp w P) :
    StripSup S w (min P.S0s 0.02) (min P.sI1r 0.02) (min P.sI2r 0.02) P.supv2 := by
  intro x hx
  obtain ⟨h1, h2, _, _⟩ := strip_mem hlo hhi hx
  obtain ⟨j1, j2, j3⟩ := strip_jets (w := w) h2
  obtain ⟨v0, v1, v2⟩ := valid_strip hlo hhi hv hx
  refine ⟨le_min (hP.S0s x h1) v0, le_min ?_ v1, le_min ?_ v2, ?_⟩
  · rw [← j1]; exact hP.sI1r x h1
  · rw [← j2]; exact hP.sI2r x h1
  · rw [← j3]; exact hP.supv2 x h1

theorem supHyp_nonneg {w : ℝ → ℝ} {P : EISup} (hP : SupHyp w P) :
    0 ≤ P.S0s ∧ 0 ≤ P.sI1r ∧ 0 ≤ P.sI2r ∧ 0 ≤ P.supv2 := by
  have hx : xIR1 ∈ Icc xIR1 (34.25 : ℝ) := ⟨le_rfl, by simp only [xIR1]; norm_num⟩
  exact ⟨(abs_nonneg _).trans (hP.S0s _ hx), (abs_nonneg _).trans (hP.sI1r _ hx),
    (abs_nonneg _).trans (hP.sI2r _ hx), (abs_nonneg _).trans (hP.supv2 _ hx)⟩

/-! ### `StatePieces`, `NlPairV`, the exports -/

section exports

variable {C : ModC} {CE : EIC} {C2 : E02C} {B : Finset ℝ} {α a b β : ℝ} {w : ℝ → ℝ}

theorem nlBox_of (H : ModHyp S D C CE C2 B α a b β w) {S0 S1 S2 S3 : ℝ} (hs : StripSup S w S0 S1 S2 S3)
    (h0M : S0 ≤ 0.02) (h1M : S1 ≤ 0.02) (h2M : S2 ≤ 0.02) : NlBox S α w S0 S1 S2 S3 := by
  refine ⟨H.valid.alpha, sqrt_le_milli H.valid.A, sqrt_le_milli H.valid.W1, fun x hx => ⟨?_, ?_⟩, hs, h0M, h1M, h2M⟩
  · have a2 : S.xChi0 ≤ 34.25 := by have := H.tipLo; unfold Shrinker.xChi0; linarith
    exact H.e0box.2 x ⟨hx.1, hx.2.trans a2⟩
  · rcases le_total x 16.25 with h | h
    · exact (H.jet16 x ⟨hx.1, h⟩).2.trans (by norm_num)
    · exact H.d1core x ⟨h, hx.2⟩

/-- **`StatePieces` and `NlPairV` from `ModHyp`**, for any strip bounds. -/
theorem pieces_of_hyp (H : ModHyp S D C CE C2 B α a b β w) {S0 S1 S2 S3 : ℝ} (hs : StripSup S w S0 S1 S2 S3)
    (h00 : 0 ≤ S0) (h0M : S0 ≤ 0.02) (h10 : 0 ≤ S1) (h1M : S1 ≤ 0.02) (h20 : 0 ≤ S2) (h2M : S2 ≤ 0.02)
    (h30 : 0 ≤ S3) :
    ∃ G' : ℝ × ℝ × ℝ, StatePieces S D C C2 α a b β w S0 S1 S2 S3 G' ∧
      NlPairV C (gvOf S D G') (msOf S D α a b β w S0 S1 S2 S3) := by
  obtain ⟨G', g1, g2, g3, hG⟩ := H.num.gb
  have hw1 : ContDiffOn ℝ 1 w (Ioo (-1) 61) := H.reg.w4.of_le (by norm_num)
  have hA := eA_of H.num H.cons H.ebox hw1 hs a b β
  have hB := eB_of H.num H.ebox hw1 hs a b β
  have hH := eH_of (α := α) (w := w) (S0 := S0) (S1 := S1) (S2 := S2) (S3 := S3) H.arith H.num H.e0n H.tipHi
    H.f3c a b β
  obtain ⟨y0, y1, y2⟩ := sys_of H G' S0 S1 S2 S3
  refine ⟨G', ⟨gramMem_of H.arith H.num H.tipHi g1 g2 g3, mbox_of H h00 h0M h10 h1M h20 h2M h30, ?_,
    stripU_of H.num H.reg.w4 hs, stripR_of H.num H.reg.w4 hs⟩,
    nlpairV_of H.nl G' H.reg H.tip H.cons (nlBox_of H hs h0M h1M h2M)⟩
  exact
    { sys0 := y0
      sys1 := y1
      sys2 := y2
      lin := lin_of H.tipLo H.tipHi H.reg H.tip H.cons hG
      lin3 := lin3_of H
      forc := forc_of H
      E00 := hA.1
      E01 := hA.2.1
      E02 := hA.2.2
      E10 := hB.1
      E11 := hB.2.1
      E12 := hB.2.2
      E20 := hH.1
      E21 := hH.2.1
      E22 := hH.2.2 }

end exports

/-- **Export 1 proved: `ModBounds`** (EIS U-3 state form). -/
theorem modBounds_holds : modBounds_statement := by
  intro S D B α a b β w P H hP hα
  obtain ⟨n0, n1, n2, n3⟩ := supHyp_nonneg hP
  obtain ⟨G', sp, NL⟩ := pieces_of_hyp H (stripSup_of H.tipLo H.tipHi H.valid hP) (le_min n0 (by norm_num))
    (min_le_right _ _) (le_min n1 (by norm_num)) (min_le_right _ _) (le_min n2 (by norm_num)) (min_le_right _ _) n3
  exact modBounds_of_pieces H.arith sp NL (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) le_rfl (hFn_of H hα)

/-- **Export 2 proved: `ModBoundsR2`** (closure form). -/
theorem modBoundsR2_holds : modBoundsR2_statement := by
  intro S D B α a b β w H hα
  have hlo := H.tipLo; have hhi := H.tipHi
  have hc : ContinuousOn (iteratedDeriv 3 w) (Icc S.xChi0 S.xChi1) :=
    (cont_wj hlo H.reg 3 (by norm_num)).mono fun x hx => ⟨by
      have : 0 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
      linarith [hx.1], hx.2⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hs : StripSup S w 0.02 0.02 0.02 (max M 0) := fun x hx => by
    obtain ⟨v0, v1, v2⟩ := valid_strip hlo hhi H.valid hx
    have := hM x hx
    rw [Real.norm_eq_abs] at this
    exact ⟨v0, v1, v2, this.trans (le_max_left _ _)⟩
  obtain ⟨G', sp, NL⟩ := pieces_of_hyp H hs (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) le_rfl
    (le_max_right _ _)
  exact modBoundsR2_of_pieces H.arith sp NL (hFn_of H hα)

/-- **Export 3 proved: `ModFine`** (U-3 strip form). -/
theorem modFine_holds : modFine_statement := by
  intro S D B α a b β w P y1 y2 H hP hα hy1 hy2
  obtain ⟨n0, n1, n2, n3⟩ := supHyp_nonneg hP
  obtain ⟨G', sp, NL⟩ := pieces_of_hyp H (stripSup_of H.tipLo H.tipHi H.valid hP) (le_min n0 (by norm_num))
    (min_le_right _ _) (le_min n1 (by norm_num)) (min_le_right _ _) (le_min n2 (by norm_num)) (min_le_right _ _) n3
  have h := modFine_of_pieces H.arith sp NL (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) le_rfl
    (hFn_of H hα) hy1 hy2
  exact h

/-- info: 'CWFlow.Hairclip.ModM.modBounds_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modBounds_holds

/-- info: 'CWFlow.Hairclip.ModM.modBoundsR2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modBoundsR2_holds

/-- info: 'CWFlow.Hairclip.ModM.modFine_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modFine_holds

end CWFlow.Hairclip.ModM
