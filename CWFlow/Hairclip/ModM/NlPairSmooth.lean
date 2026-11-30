import CWFlow.Hairclip.ModM.NlPairQRB
import CWFlow.Hairclip.ModM.NlPairParam

/-!
# Unit M6c-analytic, part 1: `F` is `C^∞` in the slots `(u₀, u₁)` where `al ≠ 0`; the `qc₀` clauses of `QRHyp`

Records: `writeup/lean_wp/UNITM_M6/`.

* `contDiffAt_Jinv01`, `contDiffAt_Fgr01`: `(s, t) ↦ F(k, m, p, q; u₀ + s, u₁ + t, u₂, u₃, u₄)` is `C^∞` at every
  `(s₀, t₀)` with `al(u₀ + s₀) ≠ 0`;
* `qc0_contDiffAt`: `(z₀, z₁) ↦ qc₀ = ΨR_rest(z₀, z₁, 0)` is `C^∞` on the box (given `al ≠ 0` there);
* `qrHyp_f0`, `qrHyp_f1`, `qrHyp_s0`, `qrHyp_s0j`: the clauses `f0, f1, s0, s0j` of `QRHyp`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

section jet

variable (k m P q u0 u1 u2 u3 u4 : ℝ)

theorem contDiffAt_alG01 (p0 : ℝ × ℝ) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => alG k (u0 + p.1)) p0 := by
  unfold alG; fun_prop

theorem contDiffAt_Jinv01 {s0 t0 : ℝ} (hal : alG k (u0 + s0) ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Jinv k (u0 + p.1) (u1 + p.2)) (s0, t0) := by
  have hE : 0 < EJq k (u0 + s0) (u1 + t0) := EJq_pos hal
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => alG k (u0 + p.1) ^ 2 + (u1 + p.2) ^ 2) (s0, t0) := by
    unfold alG; fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Real.sqrt (alG k (u0 + p.1) ^ 2 + (u1 + p.2) ^ 2)) (s0, t0) :=
    h1.sqrt (by unfold EJq at hE; exact hE.ne')
  have h3 : Real.sqrt (alG k (u0 + s0) ^ 2 + (u1 + t0) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by unfold EJq at hE; exact hE)).ne'
  unfold Jinv Jg
  exact h2.inv h3

/-- **`F` is `C^∞` in `(u₀, u₁)` where `al ≠ 0`.** -/
theorem contDiffAt_Fgr01 {s0 t0 : ℝ} (hal : alG k (u0 + s0) ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Fgr k m P q (u0 + p.1) (u1 + p.2) u2 u3 u4) (s0, t0) := by
  have hJ := contDiffAt_Jinv01 k u0 u1 (t0 := t0) hal
  have hA := contDiffAt_alG01 k u0 (s0, t0)
  have hA0 : alG k (u0 + (s0, t0).1) ≠ 0 := hal
  have h4 : 4 * alG k (u0 + (s0, t0).1) ≠ 0 := mul_ne_zero (by norm_num) hal
  unfold Fgr Fcurv Fcore Fquar c000 c100 c010 c001 c110 c200 c300
  fun_prop (disch := first | exact hA0 | exact h4)

end jet

section along

variable (S : Shrinker) (D : SlowData)

/-- `R_rest(·, ·, 0)` written through `F` in the slots `(u₀, u₁)`. -/
theorem Rr_z0z1 (α x s t : ℝ) :
    Rr S D α x s t 0 = Fgr (S.k x) (S.m x) (S.p x) (S.q x) (aV D α x 0 + s) (aV D α x 1 + t) (aV D α x 2)
      (aV D α x 3) (aV D α x 4) - FX S x (aV D α x)
        - (s * dFX S 0 x (aV D α x) + t * dFX S 1 x (aV D α x) + 0 * dFX S 2 x (aV D α x)) := by
  unfold Rr
  obtain ⟨e0, e1, e2, e3, e4⟩ := shift3_apply (aV D α x) s t 0
  simp only [FX, FgrV, e0, e1, e2, e3, e4, add_zero]

/-- **`qc₀` is jointly `C^∞`** at every point with `al(a₀ + z₀) ≠ 0`. -/
theorem qc0_contDiffAt (Ψ : ℝ → ℝ) (α x : ℝ) {s0 t0 : ℝ} (hal : alG (S.k x) (aV D α x 0 + s0) ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => qc0 S D Ψ α x p.1 p.2) (s0, t0) := by
  have hF := contDiffAt_Fgr01 (S.k x) (S.m x) (S.p x) (S.q x) (aV D α x 0) (aV D α x 1) (aV D α x 2)
    (aV D α x 3) (aV D α x 4) (t0 := t0) hal
  have e : (fun p : ℝ × ℝ => qc0 S D Ψ α x p.1 p.2) = fun p : ℝ × ℝ => Ψ x * (Fgr (S.k x) (S.m x) (S.p x) (S.q x)
      (aV D α x 0 + p.1) (aV D α x 1 + p.2) (aV D α x 2) (aV D α x 3) (aV D α x 4) - FX S x (aV D α x)
        - (p.1 * dFX S 0 x (aV D α x) + p.2 * dFX S 1 x (aV D α x) + 0 * dFX S 2 x (aV D α x))) := by
    funext p; unfold qc0; rw [Rr_z0z1]
  rw [e]
  fun_prop

/-- The box `(−1/40, 1/40)²`. -/
def Box2 : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40) ∧ p.2 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40)}

theorem qrHyp_s0 {Ψ : ℝ → ℝ} {α x : ℝ} (hal : ∀ z0 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), alG (S.k x) (aV D α x 0 + z0) ≠ 0) :
    ∀ z0 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), ContDiffOn ℝ 3 (fun t => qc0 S D Ψ α x z0 t) (Ioo (-(1 / 40)) (1 / 40)) := by
  intro z0 hz0
  have hF : ∀ p ∈ Box2, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => qc0 S D Ψ α x p.1 p.2) p :=
    fun p hp => qc0_contDiffAt S D Ψ α x (t0 := p.2) (hal p.1 hp.1)
  have h := contDiffOn_slice hF z0
  have hsub : Ioo (-(1 / 40) : ℝ) (1 / 40) ⊆ {t | (z0, t) ∈ Box2} := fun t ht => ⟨hz0, ht⟩
  exact contDiffOn_infty.1 (h.mono hsub) 3

theorem qrHyp_s0j {Ψ : ℝ → ℝ} {α x : ℝ} (hal : ∀ z0 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), alG (S.k x) (aV D α x 0 + z0) ≠ 0) :
    ∀ j ≤ 3, ContDiffOn ℝ (3 - j : ℕ) (fun s => iteratedDeriv j (fun t => qc0 S D Ψ α x s t) 0)
      (Ioo (-(1 / 40)) (1 / 40)) := by
  intro j _ s hs
  have hF : ∀ p ∈ Box2, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => qc0 S D Ψ α x p.1 p.2) p :=
    fun p hp => qc0_contDiffAt S D Ψ α x (t0 := p.2) (hal p.1 hp.1)
  have h := iterDeriv_param_slice hF j (s0 := s) (t0 := 0) ⟨hs, zero_mem_box⟩
  exact (contDiffAt_infty.1 h (3 - j)).contDiffWithinAt

theorem qrHyp_f0 {α x : ℝ} (hal : alG (S.k x) (aV D α x 0 + 0) ≠ 0) :
    DifferentiableAt ℝ (fun s => FX S x (shift3 (aV D α x) s 0 0)) 0 := by
  have hF := contDiffAt_Fgr01 (S.k x) (S.m x) (S.p x) (S.q x) (aV D α x 0) (aV D α x 1) (aV D α x 2)
    (aV D α x 3) (aV D α x 4) (t0 := 0) hal
  have hc : ContDiffAt ℝ ∞ (fun s : ℝ => ((s, 0) : ℝ × ℝ)) 0 := by fun_prop
  have h := (ContDiffAt.comp (f := fun s : ℝ => ((s, (0 : ℝ)) : ℝ × ℝ)) (0 : ℝ) hF hc).differentiableAt (by simp)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  obtain ⟨e0, e1, e2, e3, e4⟩ := shift3_apply (aV D α x) s 0 0
  simp only [Function.comp, FX, FgrV, e0, e1, e2, e3, e4, add_zero]

theorem qrHyp_f1 {α x : ℝ} (hal : alG (S.k x) (aV D α x 0 + 0) ≠ 0) :
    DifferentiableAt ℝ (fun r => FX S x (shift3 (aV D α x) 0 r 0)) 0 := by
  have hF := contDiffAt_Fgr01 (S.k x) (S.m x) (S.p x) (S.q x) (aV D α x 0) (aV D α x 1) (aV D α x 2)
    (aV D α x 3) (aV D α x 4) (t0 := 0) hal
  have hc : ContDiffAt ℝ ∞ (fun r : ℝ => ((0, r) : ℝ × ℝ)) 0 := by fun_prop
  have h := (ContDiffAt.comp (f := fun r : ℝ => (((0 : ℝ), r) : ℝ × ℝ)) (0 : ℝ) hF hc).differentiableAt (by simp)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  obtain ⟨e0, e1, e2, e3, e4⟩ := shift3_apply (aV D α x) 0 r 0
  simp only [Function.comp, FX, FgrV, e0, e1, e2, e3, e4, add_zero]

end along

/-- info: 'CWFlow.Hairclip.ModM.contDiffAt_Fgr01' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffAt_Fgr01

/-- info: 'CWFlow.Hairclip.ModM.qrHyp_s0j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qrHyp_s0j

end CWFlow.Hairclip.ModM
