import CWFlow.Hairclip.ModM.NlPairSmooth
import CWFlow.Hairclip.ModM.NlPairPsiReg

/-!
# Unit M6c-analytic, part 2: the profile framework (`Φ_Y`, `Φ₃`, `Φ_A`, `Φ_B`) and its smoothness

Records: `writeup/lean_wp/UNITM_M6/`. The `y`-dependence of `YD4`, `D3f`, `AF`, `BF` goes only through a profile vector:
`c_Y(y) = (Ψ, k, a₀, a₁)(y)`, `c_Y′ = (Ψ′, m, a₁, a₂)` and `C(y) = (c_Y, c_Y′)(y)`. Here

* `YD4 = Φ_Y(c_Y, s, r)` (`YD4_eq`); `D3f(·, 0) = Φ₃(k, m, a₀, a₁, a₂, s, r)` (`D3f0_eq`); `BF = Φ_B(c_Y, s, r)`
  (`BF_eq'`);
* `Φ_A(C, s, r) = Ψ Φ₃ − (DΦ_Y(c_Y)·c_Y′ + ∂_sΦ_Y·r)`, and `AF = Φ_A(C(y), s, r)` wherever `c_Y` is differentiable
  (`AF_eq`);
* all four are jointly `C^∞` where `al ≠ 0` (`cd_PhiY`, `cd_Phi3`, `cd_PhiB`, `cd_PhiA`), with no explicit derivative
  formula (`ContDiffAt.fderiv`);
* `gen_fd`, `gen_d1`, `gen_d2`: for `Φ` jointly `C^∞`, `z ↦ DΦ(c₀, z)·v`, `z ↦ ∂_sΦ(c₀, z)`, `z ↦ ∂_rΦ(c₀, z)` are `C^∞`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

/-- Profile values `(Ψ, k, a₀, a₁)`. -/
abbrev P4 := ℝ × ℝ × ℝ × ℝ
/-- `(c_Y, c_Y′)`. -/
abbrev CC := P4 × P4

section gen

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem contDiffAt_Jinv_comp {k u0 u1 : X → ℝ} {x : X} (hk : ContDiffAt ℝ ∞ k x) (h0 : ContDiffAt ℝ ∞ u0 x)
    (h1 : ContDiffAt ℝ ∞ u1 x) (hal : alG (k x) (u0 x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => Jinv (k y) (u0 y) (u1 y)) x := by
  have hE : 0 < EJq (k x) (u0 x) (u1 x) := EJq_pos hal
  unfold EJq at hE
  have hA : ContDiffAt ℝ ∞ (fun y => alG (k y) (u0 y) ^ 2 + u1 y ^ 2) x := by unfold alG; fun_prop
  have h2 := hA.sqrt hE.ne'
  have h3 : Real.sqrt (alG (k x) (u0 x) ^ 2 + u1 x ^ 2) ≠ 0 := (Real.sqrt_pos.2 hE).ne'
  unfold Jinv Jg
  exact h2.inv h3

theorem contDiffAt_alG_comp {k u0 : X → ℝ} {x : X} (hk : ContDiffAt ℝ ∞ k x) (h0 : ContDiffAt ℝ ∞ u0 x) :
    ContDiffAt ℝ ∞ (fun y => alG (k y) (u0 y)) x := by unfold alG; fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `z ↦ DΦ(c₀, z)·v` is `C^∞` at `z₀`. -/
theorem gen_fd {Φ : E → ℝ → ℝ → ℝ} {c0 v : E} {z0 : ℝ × ℝ}
    (hΦ : ContDiffAt ℝ ∞ (fun q : E × ℝ × ℝ => Φ q.1 q.2.1 q.2.2) (c0, z0.1, z0.2)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => fderiv ℝ (fun c => Φ c z.1 z.2) c0 v) z0 := by
  have hu : ContDiffAt ℝ ∞ (Function.uncurry fun (z : ℝ × ℝ) (c : E) => Φ c z.1 z.2) (z0, c0) := by
    have hc : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × E => ((p.2, p.1.1, p.1.2) : E × ℝ × ℝ)) (z0, c0) := by fun_prop
    exact hΦ.comp (z0, c0) hc
  exact (ContDiffAt.fderiv hu (contDiffAt_const (c := c0)) top_add_one_le).clm_apply contDiffAt_const

/-- `z ↦ ∂_sΦ(c₀, z)` is `C^∞` at `z₀`. -/
theorem gen_d1 {Φ : E → ℝ → ℝ → ℝ} {c0 : E} {z0 : ℝ × ℝ}
    (hΦ : ContDiffAt ℝ ∞ (fun q : E × ℝ × ℝ => Φ q.1 q.2.1 q.2.2) (c0, z0.1, z0.2)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => deriv (fun s => Φ c0 s z.2) z.1) z0 := by
  have hu : ContDiffAt ℝ ∞ (Function.uncurry fun (z : ℝ × ℝ) (s : ℝ) => Φ c0 s z.2) (z0, z0.1) := by
    have hc : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ((c0, p.2, p.1.2) : E × ℝ × ℝ)) (z0, z0.1) := by fun_prop
    exact hΦ.comp (z0, z0.1) hc
  exact (ContDiffAt.fderiv hu (contDiffAt_fst (p := z0)) top_add_one_le).clm_apply contDiffAt_const

/-- `z ↦ ∂_rΦ(c₀, z)` is `C^∞` at `z₀`. -/
theorem gen_d2 {Φ : E → ℝ → ℝ → ℝ} {c0 : E} {z0 : ℝ × ℝ}
    (hΦ : ContDiffAt ℝ ∞ (fun q : E × ℝ × ℝ => Φ q.1 q.2.1 q.2.2) (c0, z0.1, z0.2)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => deriv (fun r => Φ c0 z.1 r) z.2) z0 := by
  have hu : ContDiffAt ℝ ∞ (Function.uncurry fun (z : ℝ × ℝ) (r : ℝ) => Φ c0 z.1 r) (z0, z0.2) := by
    have hc : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ((c0, p.1.1, p.2) : E × ℝ × ℝ)) (z0, z0.2) := by fun_prop
    exact hΦ.comp (z0, z0.2) hc
  exact (ContDiffAt.fderiv hu (contDiffAt_snd (p := z0)) top_add_one_le).clm_apply contDiffAt_const

end gen

/-! ### The profile functions -/

/-- `c₀₀₁ = −J⁻⁴`. -/
def HJ (k u0 u1 : ℝ) : ℝ := -(Jinv k u0 u1 ^ 4)

/-- `Φ_Y(c, s, r) = Ψ(H(k, a₀ + s, a₁ + r) − H(k, a₀, a₁))`. -/
def PhiY (c : P4) (s r : ℝ) : ℝ := c.1 * (HJ c.2.1 (c.2.2.1 + s) (c.2.2.2 + r) - HJ c.2.1 c.2.2.1 c.2.2.2)

/-- `Φ₃ = (c₀₁₀ + c₁₁₀a₂)|_{a+z} − (c₀₁₀ + c₁₁₀a₂)|_a` (`D3f` at `z₂ = 0`). -/
def Phi3 (k m a0 a1 a2 s r : ℝ) : ℝ :=
  (Cof c010 k m 0 0 (a0 + s) (a1 + r) + Cof c110 k m 0 0 (a0 + s) (a1 + r) * a2)
    - (Cof c010 k m 0 0 a0 a1 + Cof c110 k m 0 0 a0 a1 * a2)

/-- `Φ_A(C, s, r) = Ψ Φ₃ − (DΦ_Y(c_Y)·c_Y′ + ∂_sΦ_Y·r)`. -/
def PhiA (C : CC) (s r : ℝ) : ℝ :=
  C.1.1 * Phi3 C.1.2.1 C.2.2.1 C.1.2.2.1 C.1.2.2.2 C.2.2.2.2 s r
    - (fderiv ℝ (fun c => PhiY c s r) C.1 C.2 + deriv (fun t => PhiY C.1 t r) s * r)

/-- `Φ_B(c, s, r) = 6Ψ(a₁ + r)E⁻³`. -/
def PhiB (c : P4) (s r : ℝ) : ℝ := 6 * c.1 * ((c.2.2.2 + r) * (EJq c.2.1 (c.2.2.1 + s) (c.2.2.2 + r))⁻¹ ^ 3)

section smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem cd_PhiY {c : X → P4} {s r : X → ℝ} {x : X} (hc : ContDiffAt ℝ ∞ c x) (hs : ContDiffAt ℝ ∞ s x)
    (hr : ContDiffAt ℝ ∞ r x) (h1 : alG (c x).2.1 ((c x).2.2.1 + s x) ≠ 0) (h2 : alG (c x).2.1 (c x).2.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => PhiY (c y) (s y) (r y)) x := by
  have hJ1 := contDiffAt_Jinv_comp (k := fun y => (c y).2.1) (u0 := fun y => (c y).2.2.1 + s y)
    (u1 := fun y => (c y).2.2.2 + r y) (by fun_prop) (by fun_prop) (by fun_prop) h1
  have hJ2 := contDiffAt_Jinv_comp (k := fun y => (c y).2.1) (u0 := fun y => (c y).2.2.1)
    (u1 := fun y => (c y).2.2.2) (by fun_prop) (by fun_prop) (by fun_prop) h2
  unfold PhiY HJ
  fun_prop

theorem cd_Phi3 {k m a0 a1 a2 s r : X → ℝ} {x : X} (hk : ContDiffAt ℝ ∞ k x) (hm : ContDiffAt ℝ ∞ m x)
    (h0 : ContDiffAt ℝ ∞ a0 x) (h1 : ContDiffAt ℝ ∞ a1 x) (h2 : ContDiffAt ℝ ∞ a2 x) (hs : ContDiffAt ℝ ∞ s x)
    (hr : ContDiffAt ℝ ∞ r x) (e1 : alG (k x) (a0 x + s x) ≠ 0) (e2 : alG (k x) (a0 x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => Phi3 (k y) (m y) (a0 y) (a1 y) (a2 y) (s y) (r y)) x := by
  have hJ1 := contDiffAt_Jinv_comp (k := k) (u0 := fun y => a0 y + s y) (u1 := fun y => a1 y + r y)
    hk (by fun_prop) (by fun_prop) e1
  have hJ2 := contDiffAt_Jinv_comp (k := k) (u0 := a0) (u1 := a1) hk h0 h1 e2
  have hA1 := contDiffAt_alG_comp (k := k) (u0 := fun y => a0 y + s y) hk (by fun_prop)
  have hA2 := contDiffAt_alG_comp (k := k) (u0 := a0) hk h0
  unfold Phi3 Cof c010 c110
  fun_prop (disch := first | exact e1 | exact e2)

theorem cd_PhiB {c : X → P4} {s r : X → ℝ} {x : X} (hc : ContDiffAt ℝ ∞ c x) (hs : ContDiffAt ℝ ∞ s x)
    (hr : ContDiffAt ℝ ∞ r x) (h1 : alG (c x).2.1 ((c x).2.2.1 + s x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => PhiB (c y) (s y) (r y)) x := by
  have hE : EJq (c x).2.1 ((c x).2.2.1 + s x) ((c x).2.2.2 + r x) ≠ 0 := (EJq_pos h1).ne'
  have hA := contDiffAt_alG_comp (k := fun y => (c y).2.1) (u0 := fun y => (c y).2.2.1 + s y) (by fun_prop)
    (by fun_prop)
  have hEc : ContDiffAt ℝ ∞ (fun y => EJq (c y).2.1 ((c y).2.2.1 + s y) ((c y).2.2.2 + r y)) x := by
    unfold EJq; fun_prop
  have hEi := hEc.inv hE
  unfold PhiB
  fun_prop

/-- **`Φ_A` is jointly `C^∞`** at `(C₀, s₀, r₀)` where `al ≠ 0`. -/
theorem cd_PhiA {C0 : CC} {s0 r0 : ℝ} (h1 : alG C0.1.2.1 (C0.1.2.2.1 + s0) ≠ 0) (h2 : alG C0.1.2.1 C0.1.2.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : CC × ℝ × ℝ => PhiA q.1 q.2.1 q.2.2) (C0, s0, r0) := by
  set x0 : CC × ℝ × ℝ := (C0, s0, r0)
  -- the `Φ₃` term
  have t3 : ContDiffAt ℝ ∞ (fun q : CC × ℝ × ℝ => q.1.1.1 * Phi3 q.1.1.2.1 q.1.2.2.1 q.1.1.2.2.1 q.1.1.2.2.2
      q.1.2.2.2.2 q.2.1 q.2.2) x0 :=
    contDiffAt_fst.fst.fst.mul (cd_Phi3 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) h1 h2)
  -- the `DΦ_Y` term
  have tY : ContDiffAt ℝ ∞ (fun q : CC × ℝ × ℝ => fderiv ℝ (fun c => PhiY c q.2.1 q.2.2) q.1.1 q.1.2) x0 := by
    have hu : ContDiffAt ℝ ∞ (Function.uncurry fun (q : CC × ℝ × ℝ) (c : P4) => PhiY c q.2.1 q.2.2) (x0, C0.1) :=
      cd_PhiY (c := fun p : (CC × ℝ × ℝ) × P4 => p.2) (s := fun p => p.1.2.1) (r := fun p => p.1.2.2)
        contDiffAt_snd (by fun_prop) (by fun_prop) h1 h2
    have hg : ContDiffAt ℝ ∞ (fun q : CC × ℝ × ℝ => q.1.1) x0 := by fun_prop
    have hv : ContDiffAt ℝ ∞ (fun q : CC × ℝ × ℝ => q.1.2) x0 := by fun_prop
    exact (ContDiffAt.fderiv hu hg top_add_one_le).clm_apply hv
  -- the `∂_sΦ_Y` term
  have ts : ContDiffAt ℝ ∞ (fun q : CC × ℝ × ℝ => deriv (fun t => PhiY q.1.1 t q.2.2) q.2.1) x0 := by
    have hu : ContDiffAt ℝ ∞ (Function.uncurry fun (q : CC × ℝ × ℝ) (t : ℝ) => PhiY q.1.1 t q.2.2) (x0, s0) :=
      cd_PhiY (c := fun p : (CC × ℝ × ℝ) × ℝ => p.1.1.1) (s := fun p => p.2) (r := fun p => p.1.2.2)
        (by fun_prop) contDiffAt_snd (by fun_prop) h1 h2
    have hg : ContDiffAt ℝ ∞ (fun q : CC × ℝ × ℝ => q.2.1) x0 := by fun_prop
    exact (ContDiffAt.fderiv hu hg top_add_one_le).clm_apply contDiffAt_const
  have tr : ContDiffAt ℝ ∞ (fun q : CC × ℝ × ℝ => q.2.2) x0 := by fun_prop
  unfold PhiA
  exact t3.sub (tY.add (ts.mul tr))

end smooth

/-! ### The representations along `x` -/

section along

variable (S : Shrinker) (D : SlowData)

/-- `c_Y(y) = (Ψ, k, a₀, a₁)(y)`. -/
def cY (Ψ : ℝ → ℝ) (α y : ℝ) : P4 := (Ψ y, S.k y, aV D α y 0, aV D α y 1)
/-- `c_Y′(y) = (Ψ′, m, a₁, a₂)(y)`. -/
def cYd (Ψ : ℝ → ℝ) (α y : ℝ) : P4 := (deriv Ψ y, S.m y, aV D α y 1, aV D α y 2)
/-- `C(y) = (c_Y, c_Y′)(y)`. -/
def CCof (Ψ : ℝ → ℝ) (α y : ℝ) : CC := (cY S D Ψ α y, cYd S D Ψ α y)
/-- `C′(y)`. -/
def CCd (Ψ : ℝ → ℝ) (α y : ℝ) : CC :=
  (cYd S D Ψ α y, (iteratedDeriv 2 Ψ y, S.p y / 4, aV D α y 2, aV D α y 3))

theorem dFX4_eq (y : ℝ) (U : Fin 5 → ℝ) : dFX S 4 y U = HJ (S.k y) (U 0) (U 1) := by
  unfold dFX; rw [dF4_eq]; simp only [cU, Cof, c001, HJ]

theorem YD4_eq (Ψ : ℝ → ℝ) (α y s r : ℝ) : YD4 S D Ψ α y s r = PhiY (cY S D Ψ α y) s r := by
  unfold YD4 D4f
  rw [dFX4_eq, dFX4_eq]
  obtain ⟨b0, b1, -, -, -⟩ := shift3_apply (aV D α y) s r 0
  simp only [PhiY, cY, b0, b1]

theorem D3f0_eq (α y s r : ℝ) :
    D3f S D α y s r 0 = Phi3 (S.k y) (S.m y) (aV D α y 0) (aV D α y 1) (aV D α y 2) s r := by
  unfold D3f dFX
  simp only [dF3_eq]
  obtain ⟨b0, b1, b2, -, -⟩ := shift3_apply (aV D α y) s r 0
  simp only [cU, Cof, b0, b1, b2, c010, c110, Phi3, add_zero]

theorem BF_eq' (Ψ : ℝ → ℝ) (α y s r : ℝ) (hal : alG (S.k y) (aV D α y 0 + s) ≠ 0) :
    BF S D Ψ α y s r = PhiB (cY S D Ψ α y) s r := by
  rw [BF_eq S D Ψ α y s r hal]; rfl

/-- **`A = Φ_A(C(y), s, r)`** at every `y` where `c_Y` is differentiable and `Φ_Y` is differentiable in `c`. -/
theorem AF_eq {Ψ : ℝ → ℝ} {α y s r : ℝ} (hy : HasDerivAt (cY S D Ψ α) (cYd S D Ψ α y) y)
    (hd : DifferentiableAt ℝ (fun c => PhiY c s r) (cY S D Ψ α y)) :
    AF S D Ψ α y s r = PhiA (CCof S D Ψ α y) s r := by
  have e1 : (fun y' => YD4 S D Ψ α y' s r) = fun y' => PhiY (cY S D Ψ α y') s r := funext fun _ => YD4_eq S D Ψ α _ s r
  have e2 : (fun t => YD4 S D Ψ α y t r) = fun t => PhiY (cY S D Ψ α y) t r := funext fun _ => YD4_eq S D Ψ α y _ r
  have e3 : (fun t => YD4 S D Ψ α y s t) = fun t => PhiY (cY S D Ψ α y) s t := funext fun _ => YD4_eq S D Ψ α y s _
  have hD : deriv (fun y' => PhiY (cY S D Ψ α y') s r) y = fderiv ℝ (fun c => PhiY c s r) (cY S D Ψ α y)
      (cYd S D Ψ α y) := (HasFDerivAt.comp_hasDerivAt y hd.hasFDerivAt hy).deriv
  unfold AF Th PhiA CCof
  rw [e1, e2, e3, hD, D3f0_eq]
  simp only [cY, cYd, mul_zero, add_zero]

end along

/-- info: 'CWFlow.Hairclip.ModM.cd_PhiA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cd_PhiA

/-- info: 'CWFlow.Hairclip.ModM.AF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AF_eq

/-- info: 'CWFlow.Hairclip.ModM.cd_PhiB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cd_PhiB

end CWFlow.Hairclip.ModM
