import CWFlow.Hairclip.ModM.NlPairF3
import CWFlow.Hairclip.GraphOpFrenet

/-!
# Unit M6 (regularity of the dual test functions): `Ψ_i ∈ C³` on `(−1, 61)` under `F3Reg`

Records: `writeup/lean_wp/UNITM_M6/`. `Ψ = ρχ(h₀f₁ + h₁f₂ + h₂f₃)`, `f₁ = χp`, `f₂ = χψ₂`: `ρ`, `p`, `ψ₂` are `C^∞`,
`χ ∈ C³` (`EI.contDiff_chi`), `f₃ ∈ C³` on `(−1, 61)` (`F3Reg.c3`).
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

theorem contDiff_rhoX : ContDiff ℝ ∞ rho := by
  have h : ContDiff ℝ ∞ fun x : ℝ => (1 + x ^ 2) ^ (2 / 3 : ℝ) := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have h1 : ContDiffAt ℝ ∞ (fun x : ℝ => 1 + x ^ 2) x := by fun_prop
    exact h1.rpow_const_of_ne hx.ne'
  unfold rho phi
  exact ((h.div_const 4).neg).exp

theorem contDiff_pX (S : Shrinker) : ContDiff ℝ ∞ S.p := by
  have hG : ContDiff ℝ ∞ S.Γ := S.smooth
  have hT : ContDiff ℝ ∞ S.T := S.contDiff_T
  have hN : ContDiff ℝ ∞ S.nu := contDiff_const.mul hT
  exact hG.inner ℝ hN

theorem contDiff_psi2X (S : Shrinker) : ContDiff ℝ ∞ (psi2 S) := by
  have hN : ContDiff ℝ ∞ S.nu := contDiff_const.mul S.contDiff_T
  exact contDiff_const.inner ℝ hN

/-- **`Ψ ∈ C³` on `(−1, 61)`** under `F3Reg` (any coefficients `h₀, h₁, h₂`). -/
theorem contDiffOn_PsiH (S : Shrinker) (D : SlowData) {Bf : Finset ℝ} (hf : F3Reg D Bf) (h0 h1 h2 : ℝ) :
    ContDiffOn ℝ 3 (PsiH S D h0 h1 h2) (Ioo (-1) 61) := by
  have hr : ContDiff ℝ 3 rho := by simpa using contDiff_infty.1 contDiff_rhoX 3
  have hc : ContDiff ℝ 3 S.chi := EI.contDiff_chi S
  have hp : ContDiff ℝ 3 S.p := by simpa using contDiff_infty.1 (contDiff_pX S) 3
  have hq : ContDiff ℝ 3 (psi2 S) := by simpa using contDiff_infty.1 (contDiff_psi2X S) 3
  have h1f : ContDiff ℝ 3 (f1 S) := hc.mul hp
  have h2f : ContDiff ℝ 3 (f2 S) := hc.mul hq
  unfold PsiH
  exact ((hr.mul hc).contDiffOn).mul
    ((((contDiff_const.mul h1f).add (contDiff_const.mul h2f)).contDiffOn).add (contDiffOn_const.mul hf.c3))

theorem contDiffOn_PsiI (S : Shrinker) (D : SlowData) {Bf : Finset ℝ} (hf : F3Reg D Bf) (i : Fin 3) :
    ContDiffOn ℝ 3 (PsiI S D i) (Ioo (-1) 61) := by
  fin_cases i <;> exact contDiffOn_PsiH S D hf _ _ _

/-- info: 'CWFlow.Hairclip.ModM.contDiffOn_PsiI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffOn_PsiI

end CWFlow.Hairclip.ModM
