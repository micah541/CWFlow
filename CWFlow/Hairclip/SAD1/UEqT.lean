import CWFlow.Hairclip.SAD1.UEq
import CWFlow.Hairclip.SAD1.HypT

/-!
# `UEq.lean` for the true-reading hypotheses `SAHypT` (REVIEW_CONV2 F-2)

Records `writeup/lean_wp/TRUE_READ/`. `UEq.lean` (sha256 `6daf5e4c26432e0c…`) is **unchanged**. Its lemmas take
`h : SAHyp S D B τ' N2` (Lean-reading chart) but use only the fields `le`, `smooth`, `alpha_smooth`
(`grep 'h\.'`). Here `Vsl_smooth`, `u_equation`, `calG_decomp` are restated for `h : SAReg B τ'` with the **same proof text** and renamed `X ↦ XR`
(generated mechanically by `TRUE_READ/tools/gen_T.py`, which also checks the file); then `XT` states each for
`h : SAHypT S D B τ' N2` (`HypT.lean`) with the same binders after `h` and the same conclusion, proved by
`XR h.toReg`. Definitions and hypothesis-free lemmas are reused from `UEq.lean`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1

open LemmaO (coefA coefB coefA1 coefB1)

variable {B : BSData} {τ' : ℝ}

/-- `V` is `C^∞` on the open `s`-interval, at every `τ ∈ [τ₁, τ′]`. -/
theorem Vsl_smoothR (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (Vsl B τ) (Ioo (Real.log 14) (Real.log 700)) := by
  have := h.smooth.comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => ((τ, s) : ℝ × ℝ)).contDiffOn
    (s := Icc (Real.log 14) (Real.log 700)) fun s hs => ⟨hτ, hs⟩
  exact this.mono Ioo_subset_Icc_self

/-- **(A:eq:u) at an interior point** (`SA:89–92`, `SA:282`). -/
theorem u_equationR (h : SAReg B τ') {cθ : ℝ}
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo (Real.log 14) (Real.log 700),
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ s : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') (hs : s ∈ Ioo (Real.log 14) (Real.log 700)) :
    HasDerivAt (fun σ => B.vA σ (Real.exp s))
      (-(cOf (B.a τ) (B.b τ) cθ s * sDer 1 (B.vA τ) s)
        - Real.exp (-(4 * s)) * Lop (fun s' => slopeG (Vsl B τ) s' - slopeG (Usl B τ) s') s
        + Rforc B cθ τ s) τ := by
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hV : HasDerivAt (fun σ => B.f σ (Real.exp s))
      (-(cOf (B.a τ) (B.b τ) cθ s * deriv (Vsl B τ) s) - Real.exp (-(4 * s)) * Lop (slopeG (Vsl B τ)) s) τ :=
    hsl τ hτ s hs
  have hα : HasDerivAt B.alpha (deriv B.alpha τ) τ :=
    (((h.alpha_smooth.contDiffAt (Icc_mem_nhds hτ.1 hτ.2)).differentiableAt (by simp))).hasDerivAt
  have hU : HasDerivAt (fun σ => Uprof (B.alpha σ) (Real.exp s))
      (cU * deriv B.alpha τ * Real.exp s ^ pExp) τ := by
    have := (hα.const_mul cU).mul_const (Real.exp s ^ pExp)
    simpa only [Uprof] using this
  refine (hV.sub hU).congr_deriv ?_
  -- linearity at `s`
  have hO : IsOpen (Ioo (Real.log 14) (Real.log 700)) := isOpen_Ioo
  have hn : Ioo (Real.log 14) (Real.log 700) ∈ 𝓝 s := hO.mem_nhds hs
  have hVs := Vsl_smoothR h hτI
  have hUs := (Usl_contDiff B τ).contDiffOn (s := Ioo (Real.log 14) (Real.log 700))
  have hGV := (slopeG_contDiffOn hO hVs).contDiffAt hn
  have hGU := (slopeG_contDiffOn hO hUs).contDiffAt hn
  have hVd : DifferentiableAt ℝ (Vsl B τ) s := (hVs.contDiffAt hn).differentiableAt (by simp)
  have hUd : DifferentiableAt ℝ (Usl B τ) s := (Usl_contDiff B τ).differentiable (by simp) s
  have e1 : sDer 1 (B.vA τ) s = deriv (Vsl B τ) s - deriv (Usl B τ) s := by
    rw [show sDer 1 (B.vA τ) s = deriv (Vsl B τ - Usl B τ) s by simp [sDer, iteratedDeriv_one]; rfl]
    exact deriv_sub hVd hUd
  have e2 : iteratedDeriv 2 (fun s' => slopeG (Vsl B τ) s' - slopeG (Usl B τ) s') s
      = iteratedDeriv 2 (slopeG (Vsl B τ)) s - iteratedDeriv 2 (slopeG (Usl B τ)) s :=
    iteratedDeriv_sub hGV hGU
  have e3 : deriv (fun s' => slopeG (Vsl B τ) s' - slopeG (Usl B τ) s') s
      = deriv (slopeG (Vsl B τ)) s - deriv (slopeG (Usl B τ)) s :=
    deriv_fun_sub (hGV.differentiableAt (by simp)) (hGU.differentiableAt (by simp))
  simp only [Lop, Rforc, e1, e2, e3]
  ring

/-- **The coefficient decomposition** at an interior point (`SA:91–92`): `G(V) − G(U) = A₂u_ss + A₁u_s + A₀u`. -/
theorem calG_decompR (h : SAReg B τ') {τ s : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
    (hs : s ∈ Ioo (Real.log 14) (Real.log 700)) :
    slopeG (Vsl B τ) s - slopeG (Usl B τ) s =
      coefA (Vsl B τ s) * sDer 2 (B.vA τ) s
        + (-coefA (Vsl B τ s) + coefB (Vsl B τ s) * (deriv (Vsl B τ) s + deriv (Usl B τ) s)) * sDer 1 (B.vA τ) s
        + Coef.A0pt (Usl B τ s) (deriv (Usl B τ) s) (iteratedDeriv 2 (Usl B τ) s) (Vsl B τ s)
          * sDer 0 (B.vA τ) s := by
  have hn : Ioo (Real.log 14) (Real.log 700) ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have hVa := (Vsl_smoothR h hτ).contDiffAt hn
  have hUa := (Usl_contDiff B τ).contDiffAt (x := s)
  have hVd : DifferentiableAt ℝ (Vsl B τ) s := hVa.differentiableAt (by simp)
  have hUd : DifferentiableAt ℝ (Usl B τ) s := hUa.differentiableAt (by simp)
  have e0 : sDer 0 (B.vA τ) s = Vsl B τ s - Usl B τ s := by simp [Vsl, Usl, BSData.vA]
  have e1 : sDer 1 (B.vA τ) s = deriv (Vsl B τ) s - deriv (Usl B τ) s := by
    rw [show sDer 1 (B.vA τ) s = deriv (Vsl B τ - Usl B τ) s by simp [sDer, iteratedDeriv_one]; rfl]
    exact deriv_sub hVd hUd
  have e2 : sDer 2 (B.vA τ) s = iteratedDeriv 2 (Vsl B τ) s - iteratedDeriv 2 (Usl B τ) s := by
    rw [show sDer 2 (B.vA τ) s = iteratedDeriv 2 (Vsl B τ - Usl B τ) s from rfl]
    exact iteratedDeriv_sub (hVa.of_le (WithTop.coe_le_coe.2 le_top)) (hUa.of_le (WithTop.coe_le_coe.2 le_top))
  have := Coef.slopeG_sub (Vsl B τ s) (deriv (Vsl B τ) s) (iteratedDeriv 2 (Vsl B τ) s) (Usl B τ s)
    (deriv (Usl B τ) s) (iteratedDeriv 2 (Usl B τ) s)
  rw [e0, e1, e2]
  simpa only [Coef.Gpt, slopeG] using this

/-! ### The true-reading forms (`SAHypT`) -/

variable {S : Shrinker} {D : SlowData} {N2 : Fin 3 → ℝ}

/-- `Vsl_smooth` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `Vsl_smoothR`). -/
theorem Vsl_smoothT (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (Vsl B τ) (Ioo (Real.log 14) (Real.log 700)) :=
  Vsl_smoothR h.toReg hτ

/-- `u_equation` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `u_equationR`). -/
theorem u_equationT (h : SAHypT S D B τ' N2) {cθ : ℝ}
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo (Real.log 14) (Real.log 700),
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ s : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') (hs : s ∈ Ioo (Real.log 14) (Real.log 700)) :
    HasDerivAt (fun σ => B.vA σ (Real.exp s))
      (-(cOf (B.a τ) (B.b τ) cθ s * sDer 1 (B.vA τ) s)
        - Real.exp (-(4 * s)) * Lop (fun s' => slopeG (Vsl B τ) s' - slopeG (Usl B τ) s') s
        + Rforc B cθ τ s) τ :=
  u_equationR h.toReg hsl hτ hs

/-- `calG_decomp` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `calG_decompR`). -/
theorem calG_decompT (h : SAHypT S D B τ' N2) {τ s : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
    (hs : s ∈ Ioo (Real.log 14) (Real.log 700)) :
    slopeG (Vsl B τ) s - slopeG (Usl B τ) s =
      coefA (Vsl B τ s) * sDer 2 (B.vA τ) s
        + (-coefA (Vsl B τ s) + coefB (Vsl B τ s) * (deriv (Vsl B τ) s + deriv (Usl B τ) s)) * sDer 1 (B.vA τ) s
        + Coef.A0pt (Usl B τ s) (deriv (Usl B τ) s) (iteratedDeriv 2 (Usl B τ) s) (Vsl B τ s)
          * sDer 0 (B.vA τ) s :=
  calG_decompR h.toReg hτ hs

set_option pp.parens true in
#check @u_equationT
set_option pp.parens true in
#check @calG_decompT

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Vsl_smoothR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vsl_smoothR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.u_equationR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms u_equationR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.calG_decompR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms calG_decompR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Vsl_smoothT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vsl_smoothT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.u_equationT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms u_equationT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.calG_decompT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms calG_decompT

end CWFlow.Hairclip.Step3.SA.D1
