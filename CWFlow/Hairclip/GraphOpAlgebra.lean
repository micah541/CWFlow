import CWFlow.Hairclip.GraphOpDefs

/-!
# WP-16: the algebraic parts of the `w`-equation (proved)

* `Nop_eq`, `NAt_eq`: `N = c w⁗ + N_low` exactly, with `c = 1 − J⁻⁴` and the `d`'s of `GraphOpDefs.lean`
  (`ei_lemma_v4c_v44.tex:64`; `EI_SPEC.md` §2.2).
* `d110_eq`, `d300_eq`, `cq_eq`: the closed forms `d₁₁₀ = 10J⁻⁶U₁`, `d₃₀₀ = 3J⁻⁶(1 − 6J⁻²U₁²)` and
  "`c = 1 − J⁻⁴` (the `u⁗` coefficient of `F` is `−J⁻⁴`)" of `EI_SPEC.md` §2.2.
* `Fgr_zero`: `F(0) = 0` (the shrinker equation, as an identity of the polynomial of `graph_struct.pkl`).
* `wEq_of_graphEq`: the graph equation `u_τ = F(u) − a(…) + b(…)` and `α_τ = λ̃α + β` give
  `w_τ = Lw + Φ_F + N(w) + M` for `w = u − αψ̂₃ − α²ĥ₂` (`EI_SPEC.md` §2.1, `ei_lemma_v4c_v44.tex:64`).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip

namespace GraphOp

/-- **`N = c w⁗ + N_low`** at the jet level (`EI_SPEC.md` §2.2). -/
theorem Nop_eq (k m p q u0 a1 a2 a3 a4 w0 w1 w2 w3 w4 : ℝ) :
    Nop k m p q u0 a1 a2 a3 a4 w0 w1 w2 w3 w4 =
      cq k (u0 + w0) (a1 + w1) * w4 + Nlow k m p q u0 a1 a2 a3 a4 w0 w1 w2 w3 := by
  simp only [Nop, Nlow, d000, d010, d100, d200, d110, d300, cq, Cof, Fgr, Fcurv, Fcore, Lop, c001]
  ring

/-- The `u⁗` coefficient of `F` is `−J⁻⁴`, so `c = 1 + (u⁗ coefficient) = 1 − J⁻⁴` (`EI_SPEC.md` §2.2). -/
theorem cq_eq (k m p q U0 U1 : ℝ) : cq k U0 U1 = 1 + Cof c001 k m p q U0 U1 := by
  simp only [cq, Cof, c001]; ring

/-- `d₁₁₀ = 10 J⁻⁶ U₁` (`EI_SPEC.md` §2.2). -/
theorem d110_eq (k m p q U0 U1 : ℝ) : d110 k m p q U0 U1 = 10 * Jinv k U0 U1 ^ 6 * U1 := by
  simp only [d110, Cof, c110]

/-- `d₃₀₀ = 3 J⁻⁶ (1 − 6 J⁻² U₁²)` (`EI_SPEC.md` §2.2). -/
theorem d300_eq (k m p q U0 U1 : ℝ) :
    d300 k m p q U0 U1 = 3 * Jinv k U0 U1 ^ 6 * (1 - 6 * Jinv k U0 U1 ^ 2 * U1 ^ 2) := by
  simp only [d300, Cof, c300]; ring

theorem Jinv_zero (k : ℝ) : Jinv k 0 0 = 1 := by simp [Jinv, Jg, alG]

/-- `F(0) = 0`: `u = 0` (the shrinker `S₁`) is a stationary solution (`graph_eq.py`, check (i)). -/
theorem Fgr_zero (k m p q : ℝ) : Fgr k m p q 0 0 0 0 0 = 0 := by
  simp only [Fgr, Fcurv, Fcore, Fquar, Jinv_zero, alG, c000]
  ring

/-! ### Function level -/

variable (S : Shrinker)

theorem NAt_eq (D : Step3.SlowData) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    NAt S D α w x = cAt S D α w x * iteratedDeriv 4 w x + NlowAt S D α w x := by
  simp only [NAt, cAt, NlowAt]
  exact Nop_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem u0_contDiff (D : Step3.SlowData) (α : ℝ) : ContDiff ℝ 4 (Step3.u0 D α) := by
  have h : Step3.u0 D α = fun x => α * D.psi3 x + α ^ 2 * D.h2 x := rfl
  rw [h]
  exact (contDiff_const.mul D.psi3_contDiff).add (contDiff_const.mul D.h2_contDiff)

theorem wOf_eq_sub (D : Step3.SlowData) (α : ℝ) (u : ℝ → ℝ) :
    Step3.wOf D α u = fun x => u x - Step3.u0 D α x := by
  funext x; simp only [Step3.wOf, Step3.u0]; ring

/-- Jets of `w = u − u₀` are differences of jets (for `u` `C⁴` at `x`). -/
theorem iteratedDeriv_wOf (D : Step3.SlowData) (α : ℝ) {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 4 u x)
    {j : ℕ} (hj : j ≤ 4) :
    iteratedDeriv j (Step3.wOf D α u) x = iteratedDeriv j u x - iteratedDeriv j (Step3.u0 D α) x := by
  rw [wOf_eq_sub]
  have h1 : ContDiffAt ℝ j u x := hu.of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j (Step3.u0 D α) x := ((u0_contDiff D α).of_le (by exact_mod_cast hj)).contDiffAt
  exact iteratedDeriv_sub h1 h2

theorem deriv_wOf (D : Step3.SlowData) (α : ℝ) {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 4 u x) :
    deriv (Step3.wOf D α u) x = deriv u x - deriv (Step3.u0 D α) x := by
  have := iteratedDeriv_wOf D α hu (j := 1) (by norm_num)
  simpa [iteratedDeriv_one] using this

/-- **The `w`-equation from the graph equation** (`EI_SPEC.md` §2.1; `ei_lemma_v4c_v44.tex:64`). If
`u_τ = F(u) − a(p + u − u′q/al_g) + b(sin θ + u′cos θ/al_g)` at `(τ, x)`, `α_τ = λ̃α + β`, and `u(τ, ·)` is `C⁴` at
`x`, then `w = u − αψ̂₃ − α²ĥ₂` satisfies `w_τ = Lw + Φ_F + N(w) + M` at `(τ, x)`. -/
theorem wEq_of_graphEq (D : Step3.SlowData) (u : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) (a b τ x : ℝ)
    (hu : HasDerivAt (fun σ => u (σ, x)) (graphRHS S a b (fun y => u (τ, y)) x) τ)
    (hα : HasDerivAt α (D.lamt * α τ + β τ) τ)
    (hC : ContDiffAt ℝ 4 (fun y => u (τ, y)) x) :
    HasDerivAt (fun σ => Step3.wOf D (α σ) (fun y => u (σ, y)) x)
      (LAt S (Step3.wOf D (α τ) (fun y => u (τ, y))) x + PhiF S D (α τ) x
        + NAt S D (α τ) (Step3.wOf D (α τ) (fun y => u (τ, y))) x
        + MAt S D (α τ) a b (β τ) (fun y => u (τ, y)) x) τ := by
  have h0 := (hu.sub (hα.mul_const (D.psi3 x))).sub ((hα.pow 2).mul_const (D.h2 x))
  have hd : HasDerivAt (fun σ => Step3.wOf D (α σ) (fun y => u (σ, y)) x)
      (graphRHS S a b (fun y => u (τ, y)) x - (D.lamt * α τ + β τ) * D.psi3 x
        - (2 * α τ * (D.lamt * α τ + β τ)) * D.h2 x) τ := by
    refine h0.congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl]
    push_cast
    ring
  refine hd.congr_deriv ?_
  set U : ℝ → ℝ := fun y => u (τ, y)
  have e1 := deriv_wOf D (α τ) hC
  have e2 := iteratedDeriv_wOf D (α τ) hC (j := 2) (by norm_num)
  have e3 := iteratedDeriv_wOf D (α τ) hC (j := 3) (by norm_num)
  have e4 := iteratedDeriv_wOf D (α τ) hC (j := 4) (by norm_num)
  have e0 : Step3.wOf D (α τ) U x = U x - Step3.u0 D (α τ) x := by rw [wOf_eq_sub]
  simp only [LAt, PhiF, NAt, MAt, graphRHS, FAt, Nop, Gmod, A1, B1, Step3.psi2, sinTh, Shrinker.nu]
  rw [e0, e1, e2, e3, e4]
  have hψ2 : inner ℝ (1 : ℂ) (Complex.I * S.T x) = -(S.T x).im := by simp [Complex.inner]
  rw [hψ2]
  simp only [Step3.u0, add_sub_cancel]
  ring

end GraphOp

end CWFlow.Hairclip
