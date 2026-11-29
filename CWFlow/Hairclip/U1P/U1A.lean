import CWFlow.Hairclip.U1P.Chart
import CWFlow.Hairclip.U1P.Slice
import CWFlow.Hairclip.U1P.Slow

/-!
# WP-19: Theorem U-1 (a), the jets of `w` (U1:167, proof U1:178)

Records `writeup/lean_wp/WP19/`. `U1Hyp` bundles the hypotheses of `U1_statement` (WP-19-S). For a `PathChart` `C`
(`Chart.lean`) the chart function is `C.uC`, `C^∞` on `Ω = T × ℝ`, and `w = uC − αψ̂₃ − α²ĥ₂`.

* `wk C k`, `wkτ C k`: the explicit forms of `∂ₓᵏw` and `∂ₓᵏ∂_τw` (`∂ₓᵏuC − α ψ̂₃^{(k)} − α² ĥ₂^{(k)}` and
  `∂ₓᵏ∂_τuC − α′ψ̂₃^{(k)} − 2αα′ĥ₂^{(k)}`, `α′ = λ̃α + β`), valid wherever `ψ̂₃, ĥ₂` are `C^k` (`dxk_w`, `dxk_tauD`);
* `tauD_eq`: `∂_τw` (within `[τ₁, τ′]`) is `∂_τuC − α′ψ̂₃ − 2αα′ĥ₂`;
* the fields `path_smooth`, `mod_smooth`, `u_gsU`, `u_chart`, `w_cont`, `w_tau`, `w_d5`, `w_d5_cont`, `w_d5_bdd`,
  `w_lip`, `w_far` of `U1Concl`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp

/-- **The hypotheses of `U1_statement`** (U1:164–166). -/
structure U1Hyp (S : Shrinker) (D : SlowData5) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (𝒪 : Set P4)
    (Aa Ab Aβ : P4 → ℝ) (t lam xi α : ℝ → ℝ) (τ₁ τ' : ℝ) : Prop where
  cdf : IsCDF I γ
  sym : SymAbout I γ θtip
  tip : SigmaTipBox S
  O_open : IsOpen 𝒪
  a_sm : ContDiffOn ℝ ∞ Aa 𝒪
  b_sm : ContDiffOn ℝ ∞ Ab 𝒪
  β_sm : ContDiffOn ℝ ∞ Aβ 𝒪
  lt : τ₁ < τ'
  path : ∀ τ ∈ Icc τ₁ τ', K5.framePt4 t lam xi α τ ∈ 𝒪 ∧ t τ ∈ I ∧ 0 < lam τ ∧
      HasDerivWithinAt t (lam τ ^ 4) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt lam (-(1 / 4 - Aa (K5.framePt4 t lam xi α τ)) * lam τ) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt xi (-(lam τ * Ab (K5.framePt4 t lam xi α τ))) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt α (D.lamt * α τ + Aβ (K5.framePt4 t lam xi α τ)) (Icc τ₁ τ') τ
  gs : ∀ τ ∈ Icc τ₁ τ', GSoAt S γ θtip ⟨t τ, lam τ, xi τ, α τ⟩

/-! ### Generic: jets of `G(τ, ·) − a ψ − b h` -/

theorem iteratedDeriv_comb {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {G : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G Ω)
    {ψ h : ℝ → ℝ} {τ x : ℝ} (hq : (τ, x) ∈ Ω) (a b : ℝ) {k : ℕ} (hψ : ContDiffAt ℝ k ψ x)
    (hh : ContDiffAt ℝ k h x) :
    iteratedDeriv k (fun y => G (τ, y) - a * ψ y - b * h y) x
      = pxk k G (τ, x) - a * iteratedDeriv k ψ x - b * iteratedDeriv k h x := by
  have hG1 : ContDiffAt ℝ k (fun y => G (τ, y)) x := (contDiffAt_slice hΩ hG hq).of_le (Lift.natCast_le_infty k)
  have h1 : ContDiffAt ℝ k (fun y => G (τ, y) - a * ψ y) x := hG1.sub (contDiffAt_const.mul hψ)
  rw [iteratedDeriv_fun_sub (f := fun y => G (τ, y) - a * ψ y) (g := fun y => b * h y) h1
    (contDiffAt_const.mul hh), iteratedDeriv_fun_sub (f := fun y => G (τ, y)) (g := fun y => a * ψ y) hG1
    (contDiffAt_const.mul hψ), iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_slice hΩ hG k τ x hq]

namespace U1Hyp

variable {S : Shrinker} {D : SlowData5} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {𝒪 : Set P4}
  {Aa Ab Aβ : P4 → ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ}
  (H : U1Hyp S D I γ θtip 𝒪 Aa Ab Aβ t lam xi α τ₁ τ')

/-- `α′ = λ̃α + β(P)`. -/
def adot (D : SlowData5) (Aβ : P4 → ℝ) (t lam xi α : ℝ → ℝ) (τ : ℝ) : ℝ :=
  D.lamt * α τ + Aβ (K5.framePt4 t lam xi α τ)

include H

theorem hα (τ : ℝ) (hτ : τ ∈ Icc τ₁ τ') :
    HasDerivWithinAt α (adot D Aβ t lam xi α τ) (Icc τ₁ τ') τ := (H.path τ hτ).2.2.2.2.2.2

theorem α_cont : ContinuousOn α (Icc τ₁ τ') := fun τ hτ => (H.hα τ hτ).continuousWithinAt

theorem P_cont : ContinuousOn (K5.framePt4 t lam xi α) (Icc τ₁ τ') := by
  intro τ hτ
  obtain ⟨-, -, -, h1, h2, h3, h4⟩ := H.path τ hτ
  exact h1.continuousWithinAt.prodMk (h2.continuousWithinAt.prodMk
    (h3.continuousWithinAt.prodMk h4.continuousWithinAt))

theorem adot_cont : ContinuousOn (adot D Aβ t lam xi α) (Icc τ₁ τ') :=
  (continuousOn_const.mul H.α_cont).add
    (H.β_sm.continuousOn.comp H.P_cont fun τ hτ => (H.path τ hτ).1)

theorem uniq (σ : ℝ) (hσ : σ ∈ Icc τ₁ τ') : UniqueDiffWithinAt ℝ (Icc τ₁ τ') σ :=
  uniqueDiffOn_Icc H.lt σ hσ

end U1Hyp

theorem psi3_cont_off (D : SlowData5) (S : Shrinker) (k : ℕ) : ContinuousOn (iteratedDeriv k D.psi3) {x | x ∉ BU1 S} := fun x hx =>
  (EI.continuousAt_iteratedDeriv_of_contDiffAt
    ((D.psi3_contDiffAt hx).of_le (Lift.natCast_le_infty k)) le_rfl).continuousWithinAt

theorem h2_cont_off (D : SlowData5) (S : Shrinker) (k : ℕ) : ContinuousOn (iteratedDeriv k D.h2) {x | x ∉ BU1 S} := fun x hx =>
  (EI.continuousAt_iteratedDeriv_of_contDiffAt
    ((D.h2_contDiffAt hx).of_le (Lift.natCast_le_infty k)) le_rfl).continuousWithinAt

/-! ### The chart function and `w` -/

namespace PathChart

variable {S : Shrinker} {D : SlowData5} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {𝒪 : Set P4}
  {Aa Ab Aβ : P4 → ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ}
  (C : PathChart S D.toSlowData I γ θtip 𝒪 Aa Ab Aβ t lam xi α τ₁ τ')

/-- `Ω = T × ℝ`, where `uC` is `C^∞`. -/
def Om : Set (ℝ × ℝ) := C.T ×ˢ univ

theorem Om_open : IsOpen C.Om := C.T_open.prod isOpen_univ

theorem mem_Om {σ y : ℝ} (hσ : σ ∈ Icc τ₁ τ') : (σ, y) ∈ C.Om := ⟨C.Icc_T hσ, mem_univ _⟩

theorem uC_sm : ContDiffOn ℝ ∞ C.uC C.Om := C.uC_smooth

/-- `∂ₓᵏw` in explicit form. -/
def wk (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  pxk k C.uC p - α p.1 * iteratedDeriv k D.psi3 p.2 - α p.1 ^ 2 * iteratedDeriv k D.h2 p.2

/-- `∂ₓᵏ∂_τw` in explicit form. -/
def wkτ (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  pxk k (pt C.uC) p - U1Hyp.adot D Aβ t lam xi α p.1 * iteratedDeriv k D.psi3 p.2
    - 2 * α p.1 * U1Hyp.adot D Aβ t lam xi α p.1 * iteratedDeriv k D.h2 p.2

/-- `w = uC − αψ̂₃ − α²ĥ₂` (the `wFun` of `U1/U1Statement.lean`). -/
abbrev w : ℝ × ℝ → ℝ := wFun D.toSlowData α C.uC

theorem w_slice (τ : ℝ) : (fun y => C.w (τ, y)) = fun y => C.uC (τ, y) - α τ * D.psi3 y - α τ ^ 2 * D.h2 y := rfl

theorem dxk_w (k : ℕ) {τ x : ℝ} (hτ : τ ∈ C.T) (hψ : ContDiffAt ℝ k D.psi3 x) (hh : ContDiffAt ℝ k D.h2 x) :
    dxk k C.w (τ, x) = C.wk k (τ, x) := by
  show iteratedDeriv k (fun y => C.w (τ, y)) x = _
  rw [C.w_slice τ]
  exact iteratedDeriv_comb C.Om_open C.uC_sm ⟨hτ, mem_univ _⟩ (α τ) (α τ ^ 2) hψ hh

theorem contDiffAt_psi3_le4 {k : ℕ} (hk : k ≤ 4) (x : ℝ) : ContDiffAt ℝ k D.psi3 x :=
  (D.psi3_contDiff.of_le (by exact_mod_cast hk)).contDiffAt

theorem contDiffAt_h2_le4 {k : ℕ} (hk : k ≤ 4) (x : ℝ) : ContDiffAt ℝ k D.h2 x :=
  (D.h2_contDiff.of_le (by exact_mod_cast hk)).contDiffAt

theorem cont_psi3_le4 {k : ℕ} (hk : k ≤ 4) : Continuous (iteratedDeriv k D.psi3) :=
  D.psi3_contDiff.continuous_iteratedDeriv k (by exact_mod_cast hk)

theorem cont_h2_le4 {k : ℕ} (hk : k ≤ 4) : Continuous (iteratedDeriv k D.h2) :=
  D.h2_contDiff.continuous_iteratedDeriv k (by exact_mod_cast hk)

variable (H : U1Hyp S D I γ θtip 𝒪 Aa Ab Aβ t lam xi α τ₁ τ')
include H

/-- `∂_τ w` within `[τ₁, τ′]`. -/
theorem hasDerivWithinAt_w {σ : ℝ} (hσ : σ ∈ Icc τ₁ τ') (y : ℝ) :
    HasDerivWithinAt (fun s => C.w (s, y))
      (pt C.uC (σ, y) - U1Hyp.adot D Aβ t lam xi α σ * D.psi3 y
        - 2 * α σ * U1Hyp.adot D Aβ t lam xi α σ * D.h2 y) (Icc τ₁ τ') σ := by
  have h1 := (hasDerivAt_pt_slice C.Om_open C.uC_sm (C.mem_Om (y := y) hσ)).hasDerivWithinAt (s := Icc τ₁ τ')
  have h2 := (H.hα σ hσ).mul_const (D.psi3 y)
  have h3 := ((H.hα σ hσ).pow 2).mul_const (D.h2 y)
  have h : HasDerivWithinAt (fun s => C.uC (s, y) - α s * D.psi3 y - α s ^ 2 * D.h2 y)
      (pt C.uC (σ, y) - U1Hyp.adot D Aβ t lam xi α σ * D.psi3 y
        - ((2 : ℕ) : ℝ) * α σ ^ (2 - 1) * U1Hyp.adot D Aβ t lam xi α σ * D.h2 y) (Icc τ₁ τ') σ :=
    (h1.sub h2).sub h3
  refine h.congr_deriv ?_
  rw [show (2 : ℕ) - 1 = 1 from rfl]
  push_cast
  ring

theorem tauD_eq {σ : ℝ} (hσ : σ ∈ Icc τ₁ τ') (y : ℝ) :
    tauD τ₁ τ' C.w (σ, y) = pt C.uC (σ, y) - U1Hyp.adot D Aβ t lam xi α σ * D.psi3 y
      - 2 * α σ * U1Hyp.adot D Aβ t lam xi α σ * D.h2 y :=
  (C.hasDerivWithinAt_w H hσ y).derivWithin (H.uniq σ hσ)

theorem tauD_slice {σ : ℝ} (hσ : σ ∈ Icc τ₁ τ') :
    (fun y => tauD τ₁ τ' C.w (σ, y)) = fun y => pt C.uC (σ, y) - U1Hyp.adot D Aβ t lam xi α σ * D.psi3 y
      - 2 * α σ * U1Hyp.adot D Aβ t lam xi α σ * D.h2 y :=
  funext fun y => C.tauD_eq H hσ y

theorem dxk_tauD (k : ℕ) {σ x : ℝ} (hσ : σ ∈ Icc τ₁ τ') (hψ : ContDiffAt ℝ k D.psi3 x)
    (hh : ContDiffAt ℝ k D.h2 x) : dxk k (tauD τ₁ τ' C.w) (σ, x) = C.wkτ k (σ, x) := by
  show iteratedDeriv k (fun y => tauD τ₁ τ' C.w (σ, y)) x = _
  rw [C.tauD_slice H hσ]
  exact iteratedDeriv_comb C.Om_open (pt_smooth C.Om_open C.uC_sm) (C.mem_Om hσ) _ _ hψ hh

/-- `∂_τ (∂ₓᵏ w) = ∂ₓᵏ ∂_τ w` in explicit form. -/
theorem hasDerivWithinAt_wk (k : ℕ) {σ : ℝ} (hσ : σ ∈ Icc τ₁ τ') (x : ℝ) :
    HasDerivWithinAt (fun s => C.wk k (s, x)) (C.wkτ k (σ, x)) (Icc τ₁ τ') σ := by
  have h1 := (hasDerivAt_t_pxk C.Om_open C.uC_sm k (C.mem_Om (y := x) hσ)).hasDerivWithinAt
    (s := Icc τ₁ τ')
  have h2 := (H.hα σ hσ).mul_const (iteratedDeriv k D.psi3 x)
  have h3 := ((H.hα σ hσ).pow 2).mul_const (iteratedDeriv k D.h2 x)
  have h := (h1.sub h2).sub h3
  unfold wk wkτ
  refine h.congr_deriv ?_
  rw [show (2 : ℕ) - 1 = 1 from rfl]
  push_cast
  ring

theorem wk_cont (k : ℕ) {s : Set ℝ} (hψ : ContinuousOn (iteratedDeriv k D.psi3) s)
    (hh : ContinuousOn (iteratedDeriv k D.h2) s) : ContinuousOn (C.wk k) (Icc τ₁ τ' ×ˢ s) := by
  have hp : ContinuousOn (pxk k C.uC) (Icc τ₁ τ' ×ˢ s) :=
    (continuousOn_pxk C.Om_open C.uC_sm k).mono fun p hp => C.mem_Om hp.1
  have ha : ContinuousOn (fun p : ℝ × ℝ => α p.1) (Icc τ₁ τ' ×ˢ s) :=
    H.α_cont.comp continuousOn_fst fun p hp => hp.1
  have h1 : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k D.psi3 p.2) (Icc τ₁ τ' ×ˢ s) :=
    hψ.comp continuousOn_snd fun p hp => hp.2
  have h2 : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k D.h2 p.2) (Icc τ₁ τ' ×ˢ s) :=
    hh.comp continuousOn_snd fun p hp => hp.2
  exact (hp.sub (ha.mul h1)).sub ((ha.pow 2).mul h2)

theorem wkτ_cont (k : ℕ) {s : Set ℝ} (hψ : ContinuousOn (iteratedDeriv k D.psi3) s)
    (hh : ContinuousOn (iteratedDeriv k D.h2) s) : ContinuousOn (C.wkτ k) (Icc τ₁ τ' ×ˢ s) := by
  have hp : ContinuousOn (pxk k (pt C.uC)) (Icc τ₁ τ' ×ˢ s) :=
    (continuousOn_pxk C.Om_open (pt_smooth C.Om_open C.uC_sm) k).mono fun p hp => C.mem_Om hp.1
  have ha : ContinuousOn (fun p : ℝ × ℝ => α p.1) (Icc τ₁ τ' ×ˢ s) :=
    H.α_cont.comp continuousOn_fst fun p hp => hp.1
  have hd : ContinuousOn (fun p : ℝ × ℝ => U1Hyp.adot D Aβ t lam xi α p.1) (Icc τ₁ τ' ×ˢ s) :=
    H.adot_cont.comp continuousOn_fst fun p hp => hp.1
  have h1 : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k D.psi3 p.2) (Icc τ₁ τ' ×ˢ s) :=
    hψ.comp continuousOn_snd fun p hp => hp.2
  have h2 : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k D.h2 p.2) (Icc τ₁ τ' ×ˢ s) :=
    hh.comp continuousOn_snd fun p hp => hp.2
  exact (hp.sub (hd.mul h1)).sub (((continuousOn_const.mul ha).mul hd).mul h2)

/-! ### Fields of `U1Concl` -/

include C

theorem f_path_smooth : ContDiffOn ℝ ∞ t (Icc τ₁ τ') ∧ ContDiffOn ℝ ∞ lam (Icc τ₁ τ') ∧
    ContDiffOn ℝ ∞ xi (Icc τ₁ τ') ∧ ContDiffOn ℝ ∞ α (Icc τ₁ τ') := by
  have hsub : Icc τ₁ τ' ⊆ Ioo (τ₁ - C.ε) (τ' + C.ε) := fun τ hτ =>
    ⟨by linarith [hτ.1, C.ε_pos], by linarith [hτ.2, C.ε_pos]⟩
  exact ⟨(C.t_sm.mono hsub).congr fun τ hτ => (C.eq τ hτ).1.symm,
    (C.lam_sm.mono hsub).congr fun τ hτ => (C.eq τ hτ).2.1.symm,
    (C.xi_sm.mono hsub).congr fun τ hτ => (C.eq τ hτ).2.2.1.symm,
    (C.α_sm.mono hsub).congr fun τ hτ => (C.eq τ hτ).2.2.2.symm⟩

theorem f_mod_smooth : ContDiffOn ℝ ∞ (fun τ => Aa (K5.framePt4 t lam xi α τ)) (Icc τ₁ τ') ∧
    ContDiffOn ℝ ∞ (fun τ => Ab (K5.framePt4 t lam xi α τ)) (Icc τ₁ τ') ∧
    ContDiffOn ℝ ∞ (fun τ => Aβ (K5.framePt4 t lam xi α τ)) (Icc τ₁ τ') := by
  set J := Ioo (τ₁ - C.ε) (τ' + C.ε)
  have hsub : Icc τ₁ τ' ⊆ J := fun τ hτ => ⟨by linarith [hτ.1, C.ε_pos], by linarith [hτ.2, C.ε_pos]⟩
  have hP : ContDiffOn ℝ ∞ (fun τ => (C.t' τ, C.lam' τ, C.xi' τ, C.α' τ)) J :=
    C.t_sm.prodMk (C.lam_sm.prodMk (C.xi_sm.prodMk C.α_sm))
  have hmap : MapsTo (fun τ => (C.t' τ, C.lam' τ, C.xi' τ, C.α' τ)) J 𝒪 := fun τ hτ => (C.ode τ hτ).1
  have heq : ∀ τ ∈ Icc τ₁ τ', K5.framePt4 t lam xi α τ = (C.t' τ, C.lam' τ, C.xi' τ, C.α' τ) := by
    intro τ hτ
    obtain ⟨e1, e2, e3, e4⟩ := C.eq τ hτ
    simp [K5.framePt4, e1, e2, e3, e4]
  refine ⟨((H.a_sm.comp hP hmap).mono hsub).congr fun τ hτ => ?_,
    ((H.b_sm.comp hP hmap).mono hsub).congr fun τ hτ => ?_,
    ((H.β_sm.comp hP hmap).mono hsub).congr fun τ hτ => ?_⟩ <;> simp only [Function.comp, heq τ hτ]

theorem f_u_gsU : ∀ τ ∈ Icc τ₁ τ', ∀ x ∈ Icc (-XS) XS,
    gsU S γ θtip ⟨t τ, lam τ, xi τ, α τ⟩ x = C.uC (τ, x) := by
  intro τ hτ x hx
  rw [C.uC_eq_on_near (C.rect_sub_near ⟨hτ, hx⟩), C.𝒰_gsU (τ, x) ⟨hτ, hx⟩]

theorem f_u_chart : ∀ τ ∈ Icc τ₁ τ', ∀ u' θ' : ℝ → ℝ,
    IsTipChart S (FramePt.curve ⟨t τ, lam τ, xi τ, α τ⟩ γ) XS u' θ' → θ' 0 = θtip →
      (∀ x ∈ Icc (-XS) XS, |S.k x * u' x| < 1) → ∀ x ∈ Icc (-XS) XS, u' x = C.uC (τ, x) := by
  intro τ hτ u' θ' hc h0 _ x hx
  rw [eq_gsU (H.gs τ hτ) hc h0 x hx, C.f_u_gsU H τ hτ x hx]

/-- `|k uC| < 1` on the rectangle (RC3 F-4). -/
theorem f_ku : ∀ τ ∈ Icc τ₁ τ', ∀ x ∈ Icc (-XS) XS, |S.k x * C.uC (τ, x)| < 1 := by
  intro τ hτ x hx
  obtain ⟨-, -, -, hk, -⟩ := gsU_spec (H.gs τ hτ)
  rw [← C.f_u_gsU H τ hτ x hx]
  exact hk x hx

theorem f_w_cont : ∀ k ≤ 4, ContinuousOn (dxk k C.w) (rect τ₁ τ') ∧
    ContinuousOn (dxk k (tauD τ₁ τ' C.w)) (rect τ₁ τ') := by
  intro k hk
  refine ⟨((C.wk_cont H k (cont_psi3_le4 (D := D) hk).continuousOn
    (cont_h2_le4 (D := D) hk).continuousOn).mono fun p hp => ⟨hp.1, mem_univ _⟩).congr fun p hp => ?_,
    ((C.wkτ_cont H k (cont_psi3_le4 (D := D) hk).continuousOn
    (cont_h2_le4 (D := D) hk).continuousOn).mono fun p hp => ⟨hp.1, mem_univ _⟩).congr fun p hp => ?_⟩
  · exact C.dxk_w k (C.Icc_T hp.1) (contDiffAt_psi3_le4 hk _) (contDiffAt_h2_le4 hk _)
  · exact C.dxk_tauD H k hp.1 (contDiffAt_psi3_le4 hk _) (contDiffAt_h2_le4 hk _)

theorem f_w_tau : ∀ k ≤ 4, ∀ p ∈ rect τ₁ τ',
    HasDerivWithinAt (fun σ => dxk k C.w (σ, p.2)) (dxk k (tauD τ₁ τ' C.w) p) (Icc τ₁ τ') p.1 := by
  intro k hk p hp
  have h := C.hasDerivWithinAt_wk H k hp.1 p.2
  rw [show p = (p.1, p.2) from rfl, C.dxk_tauD H k hp.1 (contDiffAt_psi3_le4 hk _) (contDiffAt_h2_le4 hk _)]
  refine h.congr (fun σ hσ => ?_) ?_
  · exact C.dxk_w k (C.Icc_T hσ) (contDiffAt_psi3_le4 hk _) (contDiffAt_h2_le4 hk _)
  · exact C.dxk_w k (C.Icc_T hp.1) (contDiffAt_psi3_le4 hk _) (contDiffAt_h2_le4 hk _)

theorem slice_contDiffAt {τ x : ℝ} (hτ : τ ∈ C.T) (hx : x ∉ BU1 S) :
    ContDiffAt ℝ ∞ (fun y => C.w (τ, y)) x := by
  rw [C.w_slice τ]
  exact ((contDiffAt_slice C.Om_open C.uC_sm (⟨hτ, mem_univ x⟩ : (τ, x) ∈ C.Om)).sub
    (contDiffAt_const.mul (D.psi3_contDiffAt hx))).sub (contDiffAt_const.mul (D.h2_contDiffAt hx))

theorem f_w_d5 : ∀ τ ∈ Icc τ₁ τ', ∀ x ∈ Ioo (-XS) XS, x ∉ BU1 S →
    HasDerivAt (fun y => dxk 4 C.w (τ, y)) (dxk 5 C.w (τ, x)) x := by
  intro τ hτ x _ hB
  have h5 : ContDiffAt ℝ (5 : ℕ) (fun y => C.w (τ, y)) x :=
    (C.slice_contDiffAt H (C.Icc_T hτ) hB).of_le (Lift.natCast_le_infty 5)
  have h := EI.hasDerivAt_iteratedDeriv_of_contDiffAt (m := 4) h5 (by norm_num)
  show HasDerivAt (iteratedDeriv 4 fun y => C.w (τ, y)) (iteratedDeriv (4 + 1) (fun y => C.w (τ, y)) x) x
  exact h

theorem f_w_d5_cont : ContinuousOn (dxk 5 C.w) (rect τ₁ τ' ∩ {p | p.2 ∉ BU1 S}) := by
  have h := C.wk_cont H 5 (psi3_cont_off D S 5) (h2_cont_off D S 5)
  refine (h.mono fun p hp => ⟨hp.1.1, hp.2⟩).congr fun p hp => ?_
  exact C.dxk_w 5 (C.Icc_T hp.1.1) ((D.psi3_contDiffAt hp.2).of_le (Lift.natCast_le_infty 5))
    ((D.h2_contDiffAt hp.2).of_le (Lift.natCast_le_infty 5))

theorem f_w_d5_bdd : ∃ M : ℝ, ∀ p ∈ rect τ₁ τ', p.2 ∉ BU1 S → |dxk 5 C.w p| ≤ M := by
  obtain ⟨M1, hM1⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (rect τ₁ τ')).exists_bound_of_continuousOn
    ((continuousOn_pxk C.Om_open C.uC_sm 5).mono fun p hp => C.mem_Om hp.1)
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn H.α_cont
  obtain ⟨M2, hM2⟩ := D.psi3_jet_bound S 5
  obtain ⟨M3, hM3⟩ := D.h2_jet_bound S 5
  refine ⟨M1 + A * M2 + A ^ 2 * M3, fun p hp hB => ?_⟩
  rw [show p = (p.1, p.2) from rfl, C.dxk_w 5 (C.Icc_T hp.1)
    ((D.psi3_contDiffAt hB).of_le (Lift.natCast_le_infty 5)) ((D.h2_contDiffAt hB).of_le (Lift.natCast_le_infty 5))]
  have h1 : |pxk 5 C.uC p| ≤ M1 := by simpa [Real.norm_eq_abs] using hM1 p hp
  have h2 : |α p.1| ≤ A := by simpa [Real.norm_eq_abs] using hA p.1 hp.1
  have hx60 : p.2 ∈ Icc (-60 : ℝ) 60 := by have := hp.2; unfold XS at this; exact this
  have h3 := hM2 p.2 hx60 hB
  have h4 := hM3 p.2 hx60 hB
  have hA0 : 0 ≤ A := (abs_nonneg _).trans h2
  unfold wk
  calc |pxk 5 C.uC (p.1, p.2) - α p.1 * iteratedDeriv 5 D.psi3 p.2 - α p.1 ^ 2 * iteratedDeriv 5 D.h2 p.2|
      ≤ |pxk 5 C.uC p| + |α p.1| * |iteratedDeriv 5 D.psi3 p.2| + |α p.1| ^ 2 * |iteratedDeriv 5 D.h2 p.2| := by
        have e1 := abs_sub (pxk 5 C.uC p - α p.1 * iteratedDeriv 5 D.psi3 p.2) (α p.1 ^ 2 * iteratedDeriv 5 D.h2 p.2)
        have e2 := abs_sub (pxk 5 C.uC p) (α p.1 * iteratedDeriv 5 D.psi3 p.2)
        rw [abs_mul] at e2; rw [abs_mul, abs_pow] at e1
        simp only [Prod.mk.eta]; linarith
    _ ≤ M1 + A * M2 + A ^ 2 * M3 := by
        gcongr

theorem f_w_lip : ∃ L : NNReal, ∀ τ ∈ Icc τ₁ τ',
    LipschitzOnWith L (fun y => dxk 4 C.w (τ, y)) (Icc (-XS) XS) := by
  obtain ⟨M, hM⟩ := C.f_w_d5_bdd H
  refine ⟨Real.toNNReal (max M 0), fun τ hτ => ?_⟩
  have hc : ContinuousOn (fun y => dxk 4 C.w (τ, y)) (Icc (-XS) XS) :=
    (C.f_w_cont H 4 le_rfl).1.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hτ, hy⟩
  have hd : ∀ y ∈ Ioo (-XS) XS, y ∉ BU1 S →
      HasDerivAt (fun y => dxk 4 C.w (τ, y)) (dxk 5 C.w (τ, y)) y :=
    fun y hy hB => C.f_w_d5 H τ hτ y hy hB
  have hm : Measurable (fun y => dxk 5 C.w (τ, y)) := by
    unfold dxk; exact EI.measurable_iteratedDeriv_succ (fun y => C.w (τ, y)) 4
  have hb : ∀ y ∈ Icc (-XS) XS, y ∉ BU1 S → |dxk 5 C.w (τ, y)| ≤ max M 0 :=
    fun y hy hB => (hM (τ, y) ⟨hτ, hy⟩ hB).trans (le_max_left _ _)
  exact lipschitzOnWith_of_deriv_bdd_off (BU1 S) (le_max_right _ _) hc hd hm hb

theorem f_w_far : ∀ l : ℕ, ContinuousOn (dxk l C.w) (Icc τ₁ τ' ×ˢ Ioc 28 XS) := by
  intro l
  have hfar : ∀ x ∈ Ioc (28 : ℝ) XS, 28 < |x| := fun x hx => by
    rw [abs_of_pos (by linarith [hx.1])]; exact hx.1
  have hψ : ContinuousOn (iteratedDeriv l D.psi3) (Ioc 28 XS) := fun x hx =>
    (EI.continuousAt_iteratedDeriv_of_contDiffAt
      ((D.psi3_contDiffAt_far (hfar x hx)).of_le (Lift.natCast_le_infty l)) le_rfl).continuousWithinAt
  have hh : ContinuousOn (iteratedDeriv l D.h2) (Ioc 28 XS) := fun x hx =>
    (EI.continuousAt_iteratedDeriv_of_contDiffAt
      ((D.h2_contDiffAt_far (hfar x hx)).of_le (Lift.natCast_le_infty l)) le_rfl).continuousWithinAt
  refine (C.wk_cont H l hψ hh).congr fun p hp => ?_
  exact C.dxk_w l (C.Icc_T hp.1) ((D.psi3_contDiffAt_far (hfar _ hp.2)).of_le (Lift.natCast_le_infty l))
    ((D.h2_contDiffAt_far (hfar _ hp.2)).of_le (Lift.natCast_le_infty l))

end PathChart

end CWFlow.Hairclip.U1P
