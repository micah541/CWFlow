import CWFlow.Hairclip.SAD1.Jets
import CWFlow.Hairclip.SAD1.Coef

/-!
# WP-23a unit U2: the equation for `u = v_A` and the forcing identity

Design `writeup/lean_wp/WP23a_DESIGN/DESIGN_D1.md` §2.2. Text `SA:` = `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`:
`SA:89–92` (A:eq:u), `SA:282–285` (the forcing `R = −U_τ − cU_s − ε(∂_s² − 5∂_s + 6)G(U)` and its non-`ε` part;
sympy record `fix4_r3/r3/r3_symcheck.py`).

At an interior point `(τ, s)`, with the slices `V = Vsl B τ` (`s ↦ f(τ, e^s)`, the full slope), `U = Usl B τ`
(`s ↦ U(α(τ), e^s) = c_U α e^{ps}`) and `u = V − U` (`s ↦ v_A(τ, e^s)`):

* `u_equation`: `u_τ = −c u_s − ε L(G(V) − G(U)) + R`, `L = ∂_s² − 5∂_s + 6`, `ε = e^{−4s}`, from `SlopeEqAt`
  (`SAHyp.slope`) and the smoothness (P1) (linearity of `L` needs `G(V), G(U) ∈ C²` near `s`);
* `calG_decomp`: `G(V) − G(U) = A₂u_ss + A₁u_s + A₀u` with `A₂ = 𝔞(V)`, `A₁ = −𝔞(V) + 𝔟(V)(V_s + U_s)`,
  `A₀ = Δ̄𝔞(U_ss − U_s) + Δ̄𝔟U_s²` (`Coef.slopeG_sub`, explicit difference quotients);
* `forcing_nonEps`: the non-`ε` part `−U_τ − cU_s = −c_U y^p[β + (λ̃ + p/4)α − paα] + c_U p b cθ α y^{p−1}`,
  `β = α_τ − λ̃α` (`SA:284`), exact for every `λ̃`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1

open LemmaO (coefA coefB coefA1 coefB1)

/-- The full slope `V(s) = f(τ, e^s)` at fixed `τ`. -/
def Vsl (B : BSData) (τ : ℝ) : ℝ → ℝ := fun s => B.f τ (Real.exp s)
/-- The profile `U(s) = U(α(τ), e^s)` at fixed `τ`. -/
def Usl (B : BSData) (τ : ℝ) : ℝ → ℝ := fun s => Uprof (B.alpha τ) (Real.exp s)
/-- `u(s) = v_A(τ, e^s)`. -/
def usl (B : BSData) (τ : ℝ) : ℝ → ℝ := fun s => B.vA τ (Real.exp s)

/-- `L g = g″ − 5g′ + 6g` (the operator of `SlopeEqAt`). -/
def Lop (g : ℝ → ℝ) (s : ℝ) : ℝ := iteratedDeriv 2 g s - 5 * deriv g s + 6 * g s

/-- `c = ¼ − a − b cθ e^{−s}` (`SA:92`). -/
def cOf (a b cθ s : ℝ) : ℝ := 1 / 4 - a - b * cθ * Real.exp (-s)

/-- **The forcing** `R = −U_τ − cU_s − εL G(U)` (`SA:282`). -/
def Rforc (B : BSData) (cθ τ s : ℝ) : ℝ :=
  -(cU * deriv B.alpha τ * Real.exp s ^ pExp) - cOf (B.a τ) (B.b τ) cθ s * deriv (Usl B τ) s
    - Real.exp (-(4 * s)) * Lop (slopeG (Usl B τ)) s

theorem usl_eq (B : BSData) (τ : ℝ) : usl B τ = Vsl B τ - Usl B τ := rfl

theorem Usl_eq (B : BSData) (τ : ℝ) : Usl B τ = fun s => cU * B.alpha τ * Real.exp (s * pExp) := by
  funext s; simp only [Usl, Uprof, ← Real.exp_mul]

theorem Usl_contDiff (B : BSData) (τ : ℝ) : ContDiff ℝ ∞ (Usl B τ) := by
  rw [Usl_eq]; fun_prop

theorem hasDerivAt_Usl (B : BSData) (τ s : ℝ) : HasDerivAt (Usl B τ) (pExp * Usl B τ s) s := by
  rw [Usl_eq]
  have := (((hasDerivAt_id s).mul_const pExp).exp).const_mul (cU * B.alpha τ)
  exact this.congr_deriv (by simp only [id]; ring)

theorem deriv_Usl (B : BSData) (τ s : ℝ) : deriv (Usl B τ) s = pExp * Usl B τ s := (hasDerivAt_Usl B τ s).deriv

theorem contDiff_coefA : ContDiff ℝ ∞ coefA := by
  unfold coefA
  exact ((contDiff_const.add (contDiff_id.pow 2)).pow 2).inv fun p => pow_ne_zero _ (Coef.sq1_pos p).ne'

theorem contDiff_coefB : ContDiff ℝ ∞ coefB := by
  unfold coefB
  exact (contDiff_const.mul contDiff_id).mul
    (((contDiff_const.add (contDiff_id.pow 2)).pow 3).inv fun p => pow_ne_zero _ (Coef.sq1_pos p).ne')

theorem iteratedDeriv_two_eq (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by
  rw [iteratedDeriv_eq_iterate]; rfl

/-- `G(g) ∈ C²` on an open set where `g ∈ C^∞`. -/
theorem slopeG_contDiffOn {g : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ 2 (slopeG g) O := by
  have h4 : ContDiffOn ℝ 4 g O := hg.of_le (WithTop.coe_le_coe.2 le_top)
  have hD : ContDiffOn ℝ 3 (deriv g) O := h4.deriv_of_isOpen hO (by norm_num)
  have hDD : ContDiffOn ℝ 2 (deriv (deriv g)) O := hD.deriv_of_isOpen hO (by norm_num)
  have hg2 : ContDiffOn ℝ 2 g O := h4.of_le (by norm_num)
  have hD2 : ContDiffOn ℝ 2 (deriv g) O := hD.of_le (by norm_num)
  have e : slopeG g = fun s => coefA (g s) * (deriv (deriv g) s - deriv g s) + coefB (g s) * deriv g s ^ 2 := by
    funext s; simp only [slopeG, iteratedDeriv_two_eq]
  rw [e]
  exact ((contDiff_coefA.of_le (WithTop.coe_le_coe.2 le_top)).comp_contDiffOn hg2 |>.mul (hDD.sub hD2)).add
    (((contDiff_coefB.of_le (WithTop.coe_le_coe.2 le_top)).comp_contDiffOn hg2).mul (hD2.pow 2))

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- `V` is `C^∞` on the open `s`-interval, at every `τ ∈ [τ₁, τ′]`. -/
theorem Vsl_smooth (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (Vsl B τ) (Ioo (Real.log 14) (Real.log 700)) := by
  have := h.smooth.comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => ((τ, s) : ℝ × ℝ)).contDiffOn
    (s := Icc (Real.log 14) (Real.log 700)) fun s hs => ⟨hτ, hs⟩
  exact this.mono Ioo_subset_Icc_self

/-- **(A:eq:u) at an interior point** (`SA:89–92`, `SA:282`). -/
theorem u_equation (h : SAHyp S D B τ' N2) {cθ : ℝ}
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
  have hVs := Vsl_smooth h hτI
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
theorem calG_decomp (h : SAHyp S D B τ' N2) {τ s : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
    (hs : s ∈ Ioo (Real.log 14) (Real.log 700)) :
    slopeG (Vsl B τ) s - slopeG (Usl B τ) s =
      coefA (Vsl B τ s) * sDer 2 (B.vA τ) s
        + (-coefA (Vsl B τ s) + coefB (Vsl B τ s) * (deriv (Vsl B τ) s + deriv (Usl B τ) s)) * sDer 1 (B.vA τ) s
        + Coef.A0pt (Usl B τ s) (deriv (Usl B τ) s) (iteratedDeriv 2 (Usl B τ) s) (Vsl B τ s)
          * sDer 0 (B.vA τ) s := by
  have hn : Ioo (Real.log 14) (Real.log 700) ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have hVa := (Vsl_smooth h hτ).contDiffAt hn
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

/-- **The non-`ε` part of the forcing** (`SA:284`): `−U_τ − cU_s = −c_U y^p[β + (λ̃ + p/4)α − paα]
+ c_U p b cθ α y^p e^{−s}`, `β = α_τ − λ̃α`, `y = e^s`. -/
theorem forcing_nonEps (B : BSData) (cθ τ s lt : ℝ) :
    -(cU * deriv B.alpha τ * Real.exp s ^ pExp) - cOf (B.a τ) (B.b τ) cθ s * deriv (Usl B τ) s =
      -(cU * Real.exp s ^ pExp * ((deriv B.alpha τ - lt * B.alpha τ) + (lt + pExp / 4) * B.alpha τ
          - pExp * B.a τ * B.alpha τ))
        + cU * pExp * B.b τ * cθ * B.alpha τ * Real.exp s ^ pExp * Real.exp (-s) := by
  rw [deriv_Usl]
  simp only [Usl, Uprof, cOf]
  ring

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.u_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms u_equation
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.calG_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms calG_decomp
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.forcing_nonEps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forcing_nonEps

end CWFlow.Hairclip.Step3.SA.D1
