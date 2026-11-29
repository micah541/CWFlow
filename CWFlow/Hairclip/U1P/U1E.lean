import CWFlow.Hairclip.U1P.U1R
import CWFlow.Hairclip.EI2.EnergyV2
import CWFlow.Hairclip.K6.HairWeight
import CWFlow.Hairclip.K6.IBP
import CWFlow.Hairclip.EI.SupsInterp

/-!
# WP-19: Theorem U-1 (b): `A²`, `V₀²`, `V₂²` are `C¹`, and the level-0 integration by parts

`v44/U1_regularity_v44.tex:169` and proof (b) (U1:180); Lemma `U:lem:leib` is WP-17 `energyV0_identity` (generic
form), the level-2 identity is WP-21c `EI2.energyV2_identity` (RC3 §6 item 2, RC5 F-3: its `C1J` chains for
`v_τ = ζ g_τ` are supplied here, `q_chain`). Records `writeup/lean_wp/WP19/`.

Explicit `x`-jets used: `v = ζ·∂ₓw`, `v′ = ζ′∂ₓw + ζ∂ₓ²w`, `v″ = ζ″∂ₓw + 2ζ′∂ₓ²w + ζ∂ₓ³w` (`v2_slice`) and the same for
`v_τ = ζ·∂ₓw_τ` (`q`, `q1`, `q2`).
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp

/-- `ζ^{(k)}`. -/
abbrev Zk (k : ℕ) : ℝ → ℝ := iteratedDeriv k zeta

theorem hasDerivAt_Zk {k : ℕ} (hk : k < 3) (x : ℝ) : HasDerivAt (Zk k) (Zk (k + 1) x) x :=
  EI.hasDerivAt_iteratedDeriv_of_contDiffAt (n := 3) EI.contDiff_zeta.contDiffAt hk

theorem continuous_Zk {k : ℕ} (hk : k ≤ 3) : Continuous (Zk k) :=
  EI.contDiff_zeta.continuous_iteratedDeriv k (by exact_mod_cast hk)

theorem Zk_zero : Zk 0 = zeta := by simp [Zk]

namespace PathChart

variable {S : Shrinker} {D : SlowData5} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {𝒪 : Set P4}
  {Aa Ab Aβ : P4 → ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ}
  (C : PathChart S D.toSlowData I γ θtip 𝒪 Aa Ab Aβ t lam xi α τ₁ τ')

/-! ### `x`-derivatives of `wk`, `wkτ` -/

theorem hasDerivAt_wk_x {k : ℕ} (hk : k < 4) {τ : ℝ} (hτ : τ ∈ C.T) (x : ℝ) :
    HasDerivAt (fun y => C.wk k (τ, y)) (C.wk (k + 1) (τ, x)) x := by
  have h1 := hasDerivAt_px_slice C.Om_open (pxk_smooth C.Om_open C.uC_sm k) (⟨hτ, mem_univ x⟩ : (τ, x) ∈ C.Om)
  have h2 := (EI.hasDerivAt_iteratedDeriv_of_contDiffAt (n := 4) (D.psi3_contDiff.contDiffAt (x := x)) hk).const_mul (α τ)
  have h3 := (EI.hasDerivAt_iteratedDeriv_of_contDiffAt (n := 4) (D.h2_contDiff.contDiffAt (x := x)) hk).const_mul
    (α τ ^ 2)
  exact (h1.sub h2).sub h3

theorem hasDerivAt_wkτ_x {k : ℕ} (hk : k < 4) {τ : ℝ} (hτ : τ ∈ C.T) (x : ℝ) :
    HasDerivAt (fun y => C.wkτ k (τ, y)) (C.wkτ (k + 1) (τ, x)) x := by
  have h1 := hasDerivAt_px_slice C.Om_open (pxk_smooth C.Om_open (pt_smooth C.Om_open C.uC_sm) k)
    (⟨hτ, mem_univ x⟩ : (τ, x) ∈ C.Om)
  have h2 := (EI.hasDerivAt_iteratedDeriv_of_contDiffAt (n := 4) (D.psi3_contDiff.contDiffAt (x := x)) hk).const_mul
    (U1Hyp.adot D Aβ t lam xi α τ)
  have h3 := (EI.hasDerivAt_iteratedDeriv_of_contDiffAt (n := 4) (D.h2_contDiff.contDiffAt (x := x)) hk).const_mul
    (2 * α τ * U1Hyp.adot D Aβ t lam xi α τ)
  exact (h1.sub h2).sub h3

/-! ### The jets of `v = ζ ∂ₓ w` -/

theorem v_slice {τ : ℝ} (hτ : τ ∈ C.T) : (fun y => vFun C.w (τ, y)) = fun y => Zk 0 y * C.wk 1 (τ, y) := by
  funext y
  have h := C.dxk_w 1 hτ (contDiffAt_psi3_le4 (by norm_num) y) (contDiffAt_h2_le4 (by norm_num) y)
  simp only [dxk, iteratedDeriv_one] at h
  simp only [vFun, vOf, Zk_zero, h]

theorem v1_slice {τ : ℝ} (hτ : τ ∈ C.T) : iteratedDeriv 1 (fun y => vFun C.w (τ, y)) =
    fun y => Zk 1 y * C.wk 1 (τ, y) + Zk 0 y * C.wk 2 (τ, y) := by
  rw [iteratedDeriv_one, C.v_slice hτ]
  funext x
  exact ((hasDerivAt_Zk (k := 0) (by norm_num) x).mul (C.hasDerivAt_wk_x (k := 1) (by norm_num) hτ x)).deriv

theorem v2_slice {τ : ℝ} (hτ : τ ∈ C.T) : iteratedDeriv 2 (fun y => vFun C.w (τ, y)) =
    fun y => Zk 2 y * C.wk 1 (τ, y) + 2 * Zk 1 y * C.wk 2 (τ, y) + Zk 0 y * C.wk 3 (τ, y) := by
  rw [iteratedDeriv_succ, C.v1_slice hτ]
  funext x
  have h : HasDerivAt (fun y => Zk 1 y * C.wk 1 (τ, y) + Zk 0 y * C.wk 2 (τ, y))
      (Zk 2 x * C.wk 1 (τ, x) + Zk 1 x * C.wk (1 + 1) (τ, x) + (Zk 1 x * C.wk 2 (τ, x) + Zk 0 x * C.wk (2 + 1) (τ, x))) x :=
    ((hasDerivAt_Zk (k := 1) (by norm_num) x).mul (C.hasDerivAt_wk_x (k := 1) (by norm_num) hτ x)).add
    ((hasDerivAt_Zk (k := 0) (by norm_num) x).mul (C.hasDerivAt_wk_x (k := 2) (by norm_num) hτ x))
  rw [h.deriv]
  ring

/-- `v_τ = ζ ∂ₓ w_τ` and its `x`-jets. -/
def q (p : ℝ × ℝ) : ℝ := Zk 0 p.2 * C.wkτ 1 p
def q1 (p : ℝ × ℝ) : ℝ := Zk 1 p.2 * C.wkτ 1 p + Zk 0 p.2 * C.wkτ 2 p
def q2 (p : ℝ × ℝ) : ℝ := Zk 2 p.2 * C.wkτ 1 p + 2 * Zk 1 p.2 * C.wkτ 2 p + Zk 0 p.2 * C.wkτ 3 p

/-- The explicit `v″` on `T × ℝ`. -/
def v2e (p : ℝ × ℝ) : ℝ := Zk 2 p.2 * C.wk 1 p + 2 * Zk 1 p.2 * C.wk 2 p + Zk 0 p.2 * C.wk 3 p

theorem q_chain {τ : ℝ} (hτ : τ ∈ C.T) (a b : ℝ) :
    K6.C1J a b (fun x => C.q (τ, x)) (fun x => C.q1 (τ, x)) ∧
      K6.C1J a b (fun x => C.q1 (τ, x)) (fun x => C.q2 (τ, x)) := by
  have hc : ∀ k ≤ 4, Continuous fun x => C.wkτ k (τ, x) := by
    intro k hk
    have h0 : Continuous fun x => pxk k (pt C.uC) (τ, x) :=
      (continuousOn_pxk C.Om_open (pt_smooth C.Om_open C.uC_sm) k).comp_continuous
        (continuous_const.prodMk continuous_id) (fun x => (⟨hτ, mem_univ x⟩ : (τ, x) ∈ C.Om))
    show Continuous fun x => pxk k (pt C.uC) (τ, x) - U1Hyp.adot D Aβ t lam xi α τ * iteratedDeriv k D.psi3 x
      - 2 * α τ * U1Hyp.adot D Aβ t lam xi α τ * iteratedDeriv k D.h2 x
    exact (h0.sub (continuous_const.mul (cont_psi3_le4 (D := D) hk))).sub
      (continuous_const.mul (cont_h2_le4 (D := D) hk))
  have hq1 : Continuous fun x => C.q1 (τ, x) :=
    ((continuous_Zk (by norm_num)).mul (hc 1 (by norm_num))).add ((continuous_Zk (by norm_num)).mul (hc 2 (by norm_num)))
  have hq2 : Continuous fun x => C.q2 (τ, x) :=
    (((continuous_Zk (by norm_num)).mul (hc 1 (by norm_num))).add
      ((continuous_const.mul (continuous_Zk (by norm_num))).mul (hc 2 (by norm_num)))).add
      ((continuous_Zk (by norm_num)).mul (hc 3 (by norm_num)))
  refine ⟨⟨(((continuous_Zk (by norm_num)).mul (hc 1 (by norm_num)))).continuousOn, hq1.continuousOn,
    fun x _ => ?_⟩, ⟨hq1.continuousOn, hq2.continuousOn, fun x _ => ?_⟩⟩
  · exact (hasDerivAt_Zk (k := 0) (by norm_num) x).mul (C.hasDerivAt_wkτ_x (k := 1) (by norm_num) hτ x)
  · have h := ((hasDerivAt_Zk (k := 1) (by norm_num) x).mul (C.hasDerivAt_wkτ_x (k := 1) (by norm_num) hτ x)).add
      ((hasDerivAt_Zk (k := 0) (by norm_num) x).mul (C.hasDerivAt_wkτ_x (k := 2) (by norm_num) hτ x))
    refine h.congr_deriv ?_
    simp only [q2]; ring

variable (H : U1Hyp S D I γ θtip 𝒪 Aa Ab Aβ t lam xi α τ₁ τ')
include C H

theorem vTau_eq_q {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') (x : ℝ) : vTau (tauD τ₁ τ' C.w) (τ, x) = C.q (τ, x) := by
  simp only [vTau, q, Zk_zero]
  rw [C.dxk_tauD H 1 hτ (contDiffAt_psi3_le4 (by norm_num) x) (contDiffAt_h2_le4 (by norm_num) x)]

/-- Interior derivative from a within-derivative on `[τ₁, τ′]`. -/
theorem hasDerivAt_of_within {f : ℝ → ℝ} {f' τ : ℝ} (h : HasDerivWithinAt f f' (Icc τ₁ τ') τ)
    (hτ : τ ∈ Ioo τ₁ τ') : HasDerivAt f f' τ :=
  h.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)

/-! ### `A²` -/

theorem f_A : (∀ τ ∈ Icc τ₁ τ',
    HasDerivWithinAt (fun σ => shapeRhoSq S (fun y => wFun D.toSlowData α C.uC (σ, y)) 0)
      (rhsA S (wFun D.toSlowData α C.uC) (tauD τ₁ τ' (wFun D.toSlowData α C.uC)) τ) (Icc τ₁ τ') τ) ∧
    ContinuousOn (rhsA S (wFun D.toSlowData α C.uC) (tauD τ₁ τ' (wFun D.toSlowData α C.uC))) (Icc τ₁ τ') := by
  have hX : (0 : ℝ) ≤ S.xChi1 := by have := H.tip.2; unfold Shrinker.xChi1; linarith
  have hw0 : ∀ p ∈ Icc τ₁ τ' ×ˢ (univ : Set ℝ), C.w p = C.wk 0 p := fun p hp => by
    simp [wk, wFun, PathChart.w]
  have hgc : ContinuousOn C.w (Icc τ₁ τ' ×ˢ Icc 0 S.xChi1) :=
    ((C.wk_cont H 0 (cont_psi3_le4 (D := D) (by norm_num)).continuousOn
      (cont_h2_le4 (D := D) (by norm_num)).continuousOn).mono fun p hp => ⟨hp.1, mem_univ _⟩).congr
      fun p hp => hw0 p ⟨hp.1, mem_univ _⟩
  have hgτc : ContinuousOn (C.wkτ 0) (Icc τ₁ τ' ×ˢ Icc 0 S.xChi1) :=
    (C.wkτ_cont H 0 (cont_psi3_le4 (D := D) (by norm_num)).continuousOn
      (cont_h2_le4 (D := D) (by norm_num)).continuousOn).mono fun p hp => ⟨hp.1, mem_univ _⟩
  have hd : ∀ x ∈ Icc (0 : ℝ) S.xChi1, ∀ τ ∈ Ioo τ₁ τ', HasDerivAt (fun s => C.w (s, x)) (C.wkτ 0 (τ, x)) τ := by
    intro x _ τ hτ
    have h := C.hasDerivWithinAt_w H (Ioo_subset_Icc_self hτ) x
    refine C.hasDerivAt_of_within H (h.congr_deriv ?_) hτ
    simp [wkτ]
  obtain ⟨hE, hEc⟩ := energyV0_identity rho S.chi C.w (C.wkτ 0) 0 S.xChi1 τ₁ τ' hX
    EI.continuous_rho.continuousOn (EI.contDiff_chi S).continuous.continuousOn hgc hgτc hd
  have hV : (fun σ => shapeRhoSq S (fun y => wFun D.toSlowData α C.uC (σ, y)) 0) = V0sq rho S.chi C.w 0 S.xChi1 := by
    funext σ
    simp only [shapeRhoSq, normRhoSq, V0sq, iteratedDeriv_zero, wTilde]
  have hP : ∀ τ ∈ Icc τ₁ τ', rhsA S (wFun D.toSlowData α C.uC) (tauD τ₁ τ' (wFun D.toSlowData α C.uC)) τ
      = 2 * V0pair rho S.chi C.w (C.wkτ 0) 0 S.xChi1 τ := by
    intro τ hτ
    unfold rhsA ipRho V0pair wTilde
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    have h := C.tauD_eq H hτ x
    simp only [wkτ, pxk_zero, iteratedDeriv_zero] at h ⊢
    rw [h]; ring
  refine ⟨fun τ hτ => ?_, (continuousOn_const.mul hEc).congr fun τ hτ => hP τ hτ⟩
  rw [hV, hP τ hτ]; exact hE τ hτ

/-! ### `V₀²` -/

theorem f_V0 : (∀ τ ∈ Icc τ₁ τ',
    HasDerivWithinAt (fun σ => VSq (fun y => wFun D.toSlowData α C.uC (σ, y)) 0)
      (rhsV0 (wFun D.toSlowData α C.uC) (tauD τ₁ τ' (wFun D.toSlowData α C.uC)) τ) (Icc τ₁ τ') τ) ∧
    ContinuousOn (rhsV0 (wFun D.toSlowData α C.uC) (tauD τ₁ τ' (wFun D.toSlowData α C.uC))) (Icc τ₁ τ') := by
  set g : ℝ × ℝ → ℝ := fun p => deriv (fun y => C.w (p.1, y)) p.2 with hg
  have hgw : ∀ p ∈ Icc τ₁ τ' ×ˢ (univ : Set ℝ), g p = C.wk 1 p := fun p hp => by
    have h := C.dxk_w 1 (C.Icc_T hp.1) (contDiffAt_psi3_le4 (by norm_num) p.2) (contDiffAt_h2_le4 (by norm_num) p.2)
    simp only [dxk, iteratedDeriv_one] at h
    exact h
  have hgc : ContinuousOn g (Icc τ₁ τ' ×ˢ Icc xIR0 xOR1) :=
    ((C.wk_cont H 1 (cont_psi3_le4 (D := D) (by norm_num)).continuousOn
      (cont_h2_le4 (D := D) (by norm_num)).continuousOn).mono fun p hp => ⟨hp.1, mem_univ _⟩).congr
      fun p hp => hgw p ⟨hp.1, mem_univ _⟩
  have hgτc : ContinuousOn (C.wkτ 1) (Icc τ₁ τ' ×ˢ Icc xIR0 xOR1) :=
    (C.wkτ_cont H 1 (cont_psi3_le4 (D := D) (by norm_num)).continuousOn
      (cont_h2_le4 (D := D) (by norm_num)).continuousOn).mono fun p hp => ⟨hp.1, mem_univ _⟩
  have hd : ∀ x ∈ Icc xIR0 xOR1, ∀ τ ∈ Ioo τ₁ τ', HasDerivAt (fun s => g (s, x)) (C.wkτ 1 (τ, x)) τ := by
    intro x _ τ hτ
    have h := C.hasDerivWithinAt_wk H 1 (Ioo_subset_Icc_self hτ) x
    have h' : HasDerivWithinAt (fun s => g (s, x)) (C.wkτ 1 (τ, x)) (Icc τ₁ τ') τ :=
      h.congr (fun σ hσ => hgw (σ, x) ⟨hσ, mem_univ _⟩) (hgw (τ, x) ⟨Ioo_subset_Icc_self hτ, mem_univ _⟩)
    exact C.hasDerivAt_of_within H h' hτ
  obtain ⟨hE, hEc⟩ := energyV0_identity wW zeta g (C.wkτ 1) xIR0 xOR1 τ₁ τ' (by norm_num [xIR0, xOR1])
    K6.continuous_wW.continuousOn EI.contDiff_zeta.continuous.continuousOn hgc hgτc hd
  have hV : (fun σ => VSq (fun y => wFun D.toSlowData α C.uC (σ, y)) 0) = V0sq wW zeta g xIR0 xOR1 := by
    funext σ
    simp only [VSq, V0sq, iteratedDeriv_zero, vOf, hg]
  have hP : ∀ τ ∈ Icc τ₁ τ', rhsV0 (wFun D.toSlowData α C.uC) (tauD τ₁ τ' (wFun D.toSlowData α C.uC)) τ
      = 2 * V0pair wW zeta g (C.wkτ 1) xIR0 xOR1 τ := by
    intro τ hτ
    unfold rhsV0 V0pair
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    have h := C.vTau_eq_q H hτ x
    simp only [q, Zk_zero] at h
    simp only [h, vFun, vOf, hg]
  refine ⟨fun τ hτ => ?_, (continuousOn_const.mul hEc).congr fun τ hτ => hP τ hτ⟩
  rw [hV, hP τ hτ]; exact hE τ hτ

/-! ### `V₂²` -/

theorem f_V2 : (∀ τ ∈ Icc τ₁ τ',
    HasDerivWithinAt (fun σ => VSq (fun y => wFun D.toSlowData α C.uC (σ, y)) 2)
      (rhsV2 (wFun D.toSlowData α C.uC) (tauD τ₁ τ' (wFun D.toSlowData α C.uC)) τ) (Icc τ₁ τ') τ) ∧
    ContinuousOn (rhsV2 (wFun D.toSlowData α C.uC) (tauD τ₁ τ' (wFun D.toSlowData α C.uC))) (Icc τ₁ τ') := by
  set v : ℕ → ℝ × ℝ → ℝ := fun j p => dxk j (vFun C.w) p with hv
  have hv2 : ∀ p ∈ Icc τ₁ τ' ×ˢ (univ : Set ℝ), v 2 p = C.v2e p := by
    intro p hp
    show iteratedDeriv 2 (fun y => vFun C.w (p.1, y)) p.2 = _
    rw [C.v2_slice (C.Icc_T hp.1)]; rfl
  have hcz : ∀ k ≤ 3, ContinuousOn (fun p : ℝ × ℝ => Zk k p.2) (Icc τ₁ τ' ×ˢ Icc xIR0 xOR1) := fun k hk =>
    (continuous_Zk hk).comp_continuousOn continuousOn_snd
  have hcw : ∀ k ≤ 4, ContinuousOn (C.wk k) (Icc τ₁ τ' ×ˢ Icc xIR0 xOR1) := fun k hk =>
    (C.wk_cont H k (cont_psi3_le4 (D := D) hk).continuousOn (cont_h2_le4 (D := D) hk).continuousOn).mono
      fun p hp => ⟨hp.1, mem_univ _⟩
  have hcwτ : ∀ k ≤ 4, ContinuousOn (C.wkτ k) (Icc τ₁ τ' ×ˢ Icc xIR0 xOR1) := fun k hk =>
    (C.wkτ_cont H k (cont_psi3_le4 (D := D) hk).continuousOn (cont_h2_le4 (D := D) hk).continuousOn).mono
      fun p hp => ⟨hp.1, mem_univ _⟩
  have hv2c : ContinuousOn (v 2) (Icc τ₁ τ' ×ˢ Icc xIR0 xOR1) := by
    refine ContinuousOn.congr ?_ fun p hp => hv2 p ⟨hp.1, mem_univ _⟩
    exact (((hcz 2 (by norm_num)).mul (hcw 1 (by norm_num))).add
      ((continuousOn_const.mul (hcz 1 (by norm_num))).mul (hcw 2 (by norm_num)))).add
      ((hcz 0 (by norm_num)).mul (hcw 3 (by norm_num)))
  have hq2c : ContinuousOn C.q2 (Icc τ₁ τ' ×ˢ Icc xIR0 xOR1) :=
    (((hcz 2 (by norm_num)).mul (hcwτ 1 (by norm_num))).add
      ((continuousOn_const.mul (hcz 1 (by norm_num))).mul (hcwτ 2 (by norm_num)))).add
      ((hcz 0 (by norm_num)).mul (hcwτ 3 (by norm_num)))
  have hd : ∀ x ∈ Icc xIR0 xOR1, ∀ τ ∈ Ioo τ₁ τ', HasDerivAt (fun s => v 2 (s, x)) (C.q2 (τ, x)) τ := by
    intro x _ τ hτ
    have hτ' := Ioo_subset_Icc_self hτ
    have h1 := C.hasDerivWithinAt_wk H 1 hτ' x
    have h2 := C.hasDerivWithinAt_wk H 2 hτ' x
    have h3 := C.hasDerivWithinAt_wk H 3 hτ' x
    have h : HasDerivWithinAt (fun s => C.v2e (s, x)) (C.q2 (τ, x)) (Icc τ₁ τ') τ := by
      have := ((h1.const_mul (Zk 2 x)).add ((h2.const_mul (2 * Zk 1 x)))).add (h3.const_mul (Zk 0 x))
      refine this.congr_deriv ?_
      simp only [q2]; try ring
    have h' : HasDerivWithinAt (fun s => v 2 (s, x)) (C.q2 (τ, x)) (Icc τ₁ τ') τ :=
      h.congr (fun σ hσ => hv2 (σ, x) ⟨hσ, mem_univ _⟩) (hv2 (τ, x) ⟨hτ', mem_univ _⟩)
    exact C.hasDerivAt_of_within H h' hτ
  obtain ⟨hE, hEc⟩ := EI2.energyV2_identity wW dpsi K6.psiP2 (BU1 S) (v 0) (v 1) (v 2) (v 3) (v 4)
    C.q C.q1 C.q2 xIR0 xOR1 τ₁ τ' (by norm_num [xIR0, xOR1]) (K6.wJet4_wW xIR0 xOR1).toWJet2
    (C.f_v_jet4 H) (fun τ hτ => C.q_chain (C.Icc_T hτ) xIR0 xOR1) hv2c hq2c hd
    (fun τ hτ => Or.inr ⟨(C.f_v_ends H τ hτ 2 (by norm_num)).1, (C.f_v_ends H τ hτ 3 (by norm_num)).1⟩)
    (fun τ hτ => Or.inr ⟨(C.f_v_ends H τ hτ 2 (by norm_num)).2, (C.f_v_ends H τ hτ 3 (by norm_num)).2⟩)
  have hV : (fun σ => VSq (fun y => wFun D.toSlowData α C.uC (σ, y)) 2) = EI2.V2sq wW (v 2) xIR0 xOR1 := by
    funext σ; rfl
  have hP : ∀ τ ∈ Icc τ₁ τ', rhsV2 (wFun D.toSlowData α C.uC) (tauD τ₁ τ' (wFun D.toSlowData α C.uC)) τ
      = 2 * EI2.V2pair wW dpsi K6.psiP2 (v 2) (v 3) (v 4) C.q xIR0 xOR1 τ := by
    intro τ hτ
    unfold rhsV2 EI2.V2pair
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [C.vTau_eq_q H hτ x]
    simp only [D2v, EI2.D2f, K6.psiP2, hv]
  refine ⟨fun τ hτ => ?_, (continuousOn_const.mul hEc).congr fun τ hτ => hP τ hτ⟩
  rw [hV, hP τ hτ]; exact hE τ hτ

/-! ### The level-0 integration by parts -/

theorem f_ibp0 : ∀ τ ∈ Icc τ₁ τ', ∀ f f' : ℝ → ℝ, K6.C1J xIR0 xOR1 f f' →
    (∫ x in xIR0..xOR1, wW x * vFun (wFun D.toSlowData α C.uC) (τ, x) * (zeta x * f' x))
      = -(∫ x in xIR0..xOR1, deriv (fun y => wW y * zeta y * vFun (wFun D.toSlowData α C.uC) (τ, y)) x * f x) := by
  intro τ hτ f f' hf
  have hT := C.Icc_T hτ
  set V : ℝ → ℝ := fun y => vFun C.w (τ, y) with hVdef
  have hVe : V = fun y => Zk 0 y * C.wk 1 (τ, y) := C.v_slice hT
  set V' : ℝ → ℝ := fun y => Zk 1 y * C.wk 1 (τ, y) + Zk 0 y * C.wk 2 (τ, y) with hV'
  have hVd : ∀ x, HasDerivAt V (V' x) x := fun x => by
    rw [hVe]; exact (hasDerivAt_Zk (k := 0) (by norm_num) x).mul (C.hasDerivAt_wk_x (k := 1) (by norm_num) hT x)
  have hwk : ∀ k ≤ 4, Continuous fun x => C.wk k (τ, x) := by
    intro k hk
    have h0 : Continuous fun x => pxk k C.uC (τ, x) :=
      (continuousOn_pxk C.Om_open C.uC_sm k).comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => (⟨hT, mem_univ x⟩ : (τ, x) ∈ C.Om))
    show Continuous fun x => pxk k C.uC (τ, x) - α τ * iteratedDeriv k D.psi3 x - α τ ^ 2 * iteratedDeriv k D.h2 x
    exact (h0.sub (continuous_const.mul (cont_psi3_le4 (D := D) hk))).sub
      (continuous_const.mul (cont_h2_le4 (D := D) hk))
  have hVc : Continuous V := by
    rw [hVe]; exact (continuous_Zk (by norm_num)).mul (hwk 1 (by norm_num))
  have hV'c : Continuous V' :=
    ((continuous_Zk (by norm_num)).mul (hwk 1 (by norm_num))).add ((continuous_Zk (by norm_num)).mul (hwk 2 (by norm_num)))
  set Φ : ℝ → ℝ := fun y => wW y * zeta y * V y with hΦ
  set Φ' : ℝ → ℝ := fun y => (-(dpsi y * wW y) * zeta y + wW y * Zk 1 y) * V y + wW y * zeta y * V' y with hΦ'
  have hΦd : ∀ x, HasDerivAt Φ (Φ' x) x := by
    intro x
    have hz : HasDerivAt zeta (Zk 1 x) x := by
      have := hasDerivAt_Zk (k := 0) (by norm_num) x; rwa [Zk_zero] at this
    exact ((K6.hasDerivAt_wW x).mul hz).mul (hVd x)
  have hΦeq : deriv Φ = Φ' := funext fun x => (hΦd x).deriv
  have hΦ'c : Continuous Φ' :=
    ((((K6.continuous_dpsi.mul K6.continuous_wW).neg.mul EI.contDiff_zeta.continuous).add
      (K6.continuous_wW.mul (continuous_Zk (by norm_num)))).mul hVc).add
      ((K6.continuous_wW.mul EI.contDiff_zeta.continuous).mul hV'c)
  have hfl := K6.integral_eq_of_flux (f := fun x => wW x * V x * (zeta x * f' x))
    (g := fun x => -(Φ' x * f x)) (R := fun x => Φ x * f x) (by norm_num [xIR0, xOR1]) ∅
    (((K6.continuous_wW.mul EI.contDiff_zeta.continuous).mul hVc).continuousOn.mul hf.c)
    (by show Φ xIR0 * f xIR0 = 0; simp only [hΦ]; rw [zeta_of_le (by norm_num [xIR0])]; ring)
    (by show Φ xOR1 * f xOR1 = 0; simp only [hΦ]; rw [zeta_of_ge (by norm_num [xOR1])]; ring)
    (fun x hx _ => by
      have := (hΦd x).mul (hf.d x hx)
      refine this.congr_deriv ?_
      simp only [hΦ]; ring)
    ((K6.continuous_wW.mul hVc).continuousOn.mul (EI.contDiff_zeta.continuous.continuousOn.mul hf.c')
      |>.intervalIntegrable_of_Icc (by norm_num [xIR0, xOR1]))
    ((hΦ'c.continuousOn.mul hf.c).neg.intervalIntegrable_of_Icc (by norm_num [xIR0, xOR1]))
  show (∫ x in xIR0..xOR1, wW x * V x * (zeta x * f' x)) = -(∫ x in xIR0..xOR1, deriv Φ x * f x)
  rw [hfl, hΦeq, intervalIntegral.integral_neg]

end PathChart

end CWFlow.Hairclip.U1P
