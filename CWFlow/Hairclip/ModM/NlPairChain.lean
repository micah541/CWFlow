import CWFlow.Hairclip.ModM.NlPairGReg
import CWFlow.Hairclip.ModM.NlPairIBP1

/-!
# Unit M6b, step 2: the quadratic chain rule and the pointwise flux identity

Records: `writeup/lean_wp/UNITM_M6b/`. The flux

  `R = B_lin(g₁, …, g₄; w) + ΨD₄(x; w, w′)·w‴ + P(x; w, w′, w″)`,  `g_i = dC_iΨ`,

has derivative `ΨN(w) − (wΛ + QR(x; w, w′, w″))` at every `x` where the `g_i` have `i` derivatives, `Ψ ∈ C³`,
`w ∈ C⁴` near `x` and `al ≠ 0` at `(x, u₀ + w)` and `(x, u₀)` (`flux_hasDerivAt`). Route: `ΨD₄ = Φ_Y(c_Y(y), s, r)`
(`YD4_eq`), `A = Φ_A(C(y), s, r)`, `B = Φ_B(c_Y(y), s, r)` near `x` (`NlPairPhi`, `NlPairQRC`), all jointly `C^∞`;
the total derivative along the jet is the sum of the slot derivatives (`lin3`); `Θ` is affine in `z₂` (`Th_affine`),
so `∂_{z₂}P = Θ`; then `N_jet` and `lin_ibp_pt`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

section gen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem lin3 (L : E × ℝ × ℝ →L[ℝ] ℝ) (v : E) (b c : ℝ) :
    L (v, b, c) = L (v, 0, 0) + b * L (0, 1, 0) + c * L (0, 0, 1) := by
  have e : ((v, b, c) : E × ℝ × ℝ) = (v, 0, 0) + b • ((0 : E), (1 : ℝ), (0 : ℝ)) + c • ((0 : E), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem hd_full {Φ : E × ℝ × ℝ → ℝ} {L : E × ℝ × ℝ →L[ℝ] ℝ} {c : ℝ → E} {f g : ℝ → ℝ} {c' : E} {f' g' x : ℝ}
    (hΦ : HasFDerivAt Φ L (c x, f x, g x)) (hc : HasDerivAt c c' x) (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun y => Φ (c y, f y, g y)) (L (c', f', g')) x :=
  hΦ.comp_hasDerivAt x (hc.prodMk (hf.prodMk hg))

theorem hd_c {Φ : E × ℝ × ℝ → ℝ} {L : E × ℝ × ℝ →L[ℝ] ℝ} {c : ℝ → E} {c' : E} {x s r : ℝ}
    (hΦ : HasFDerivAt Φ L (c x, s, r)) (hc : HasDerivAt c c' x) :
    HasDerivAt (fun y => Φ (c y, s, r)) (L (c', 0, 0)) x :=
  hd_full (f := fun _ => s) (g := fun _ => r) hΦ hc (hasDerivAt_const _ _) (hasDerivAt_const _ _)

theorem hd_s {Φ : E × ℝ × ℝ → ℝ} {L : E × ℝ × ℝ →L[ℝ] ℝ} {C : E} {s r : ℝ}
    (hΦ : HasFDerivAt Φ L (C, s, r)) : HasDerivAt (fun t => Φ (C, t, r)) (L (0, 1, 0)) s :=
  hd_full (c := fun _ => C) (f := fun t => t) (g := fun _ => r) hΦ (hasDerivAt_const _ _) (hasDerivAt_id' s)
    (hasDerivAt_const _ _)

theorem hd_r {Φ : E × ℝ × ℝ → ℝ} {L : E × ℝ × ℝ →L[ℝ] ℝ} {C : E} {s r : ℝ}
    (hΦ : HasFDerivAt Φ L (C, s, r)) : HasDerivAt (fun t => Φ (C, s, t)) (L (0, 0, 1)) r :=
  hd_full (c := fun _ => C) (f := fun _ => s) (g := fun t => t) hΦ (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    (hasDerivAt_id' r)

end gen

/-- `Φ_Y`, `Φ_A`, `Φ_B` on product spaces. -/
def YH (q : P4 × ℝ × ℝ) : ℝ := PhiY q.1 q.2.1 q.2.2
/-- `Φ_A` uncurried. -/
def AH (q : CC × ℝ × ℝ) : ℝ := PhiA q.1 q.2.1 q.2.2
/-- `Φ_B` uncurried. -/
def BH (q : P4 × ℝ × ℝ) : ℝ := PhiB q.1 q.2.1 q.2.2

variable (S : Shrinker) (D : SlowData)

/-- `D₃` is affine in `z₂` (`c₃ = c₀₁₀ + c₁₁₀u₂`). -/
theorem D3f_sub (α x z0 z1 t : ℝ) :
    D3f S D α x z0 z1 t = D3f S D α x z0 z1 0 + t * cS S D c110 α x z0 z1 := by
  unfold D3f dFX
  simp only [dF3_eq]
  obtain ⟨a0, a1, a2, -, -⟩ := shift3_apply (aV D α x) z0 z1 t
  obtain ⟨b0, b1, b2, -, -⟩ := shift3_apply (aV D α x) z0 z1 0
  simp only [cU, cS, a0, a1, a2, b0, b1, b2]
  ring

/-- **The flux.** -/
def Rfl (Ψ : ℝ → ℝ) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  Blin (fun y => dCf S D 1 α y * Ψ y) (fun y => dCf S D 2 α y * Ψ y) (fun y => dCf S D 3 α y * Ψ y)
      (fun y => dCf S D 4 α y * Ψ y) w x
    + YD4 S D Ψ α x (w x) (deriv w x) * iteratedDeriv 3 w x
    + Pq S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x)

theorem cont_al_w {α : ℝ} {w : ℝ → ℝ} {x : ℝ} (hw : ContinuousAt w x) :
    ContinuousAt (fun y => alG (S.k y) (aV D α y 0 + w y)) x := by
  have hk : Continuous S.k := (Fr.contDiff_k S).continuous
  have ha : ContinuousAt (fun y => aV D α y 0) x := (ha_j D α x 0 (by norm_num)).continuousAt
  unfold alG
  exact continuous_const.continuousAt.sub (hk.continuousAt.mul (ha.add hw))

/-- **The pointwise flux identity.** -/
theorem flux_hasDerivAt {Ψ : ℝ → ℝ} (hΨ : ContDiffOn ℝ 3 Ψ (Ioo (-1) 61)) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 4 w (Ioo (-1) 61)) {α x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61)
    (h0 : alG (S.k x) (aV D α x 0 + w x) ≠ 0) (hb : alG (S.k x) (aV D α x 0 + 0) ≠ 0)
    (h1 : DerivUpTo (fun y => dCf S D 1 α y * Ψ y) 1 x) (h2 : DerivUpTo (fun y => dCf S D 2 α y * Ψ y) 2 x)
    (h3 : DerivUpTo (fun y => dCf S D 3 α y * Ψ y) 3 x) (h4 : DerivUpTo (fun y => dCf S D 4 α y * Ψ y) 4 x) :
    HasDerivAt (Rfl S D Ψ α w)
      (Ψ x * NAt S D α w x - (w x * Lam S D Ψ α x + QR S D Ψ α x (w x) (deriv w x) (iteratedDeriv 2 w x))) x := by
  -- jets of `w`
  have hwd : ∀ j < 4, HasDerivAt (iteratedDeriv j w) (iteratedDeriv (j + 1) w x) x := fun j hj =>
    EI.hasDerivAt_iteratedDeriv_of (n := 4) isOpen_Ioo hw hx hj
  have hW : DerivUpTo w 4 x := hwd
  have hw0 : HasDerivAt w (deriv w x) x := by simpa using hwd 0 (by norm_num)
  have hw1 : HasDerivAt (deriv w) (iteratedDeriv 2 w x) x := by simpa using hwd 1 (by norm_num)
  have hw2 := hwd 2 (by norm_num)
  have hw3 := hwd 3 (by norm_num)
  set w0 := w x
  set w1 := deriv w x
  set w2 := iteratedDeriv 2 w x
  set w3 := iteratedDeriv 3 w x
  set w4 := iteratedDeriv 4 w x
  have hcY := hasDerivAt_cY S D hΨ α hx
  have hCC := hasDerivAt_CCof S D hΨ α hx
  -- the three profile functions, differentiable at the jet
  have dYH : DifferentiableAt ℝ YH (cY S D Ψ α x, w0, w1) := by
    have h := cd_PhiY (c := fun q : P4 × ℝ × ℝ => q.1) (s := fun q => q.2.1) (r := fun q => q.2.2)
      (x := (cY S D Ψ α x, w0, w1)) contDiffAt_fst (by fun_prop) (by fun_prop) h0 (al0 hb)
    exact h.differentiableAt (by simp)
  have dAH : DifferentiableAt ℝ AH (CCof S D Ψ α x, w0, w1) :=
    (cdA_at S D (Ψ := Ψ) (z1 := w1) h0 hb).differentiableAt (by simp)
  have dBH : DifferentiableAt ℝ BH (cY S D Ψ α x, w0, w1) :=
    (cdB_at S D (Ψ := Ψ) (z1 := w1) h0).differentiableAt (by simp)
  set LY := fderiv ℝ YH (cY S D Ψ α x, w0, w1)
  set LA := fderiv ℝ AH (CCof S D Ψ α x, w0, w1)
  set LB := fderiv ℝ BH (cY S D Ψ α x, w0, w1)
  -- the `ΨD₄` term along the jet
  have eY : (fun y => YD4 S D Ψ α y (w y) (deriv w y)) = fun y => YH (cY S D Ψ α y, w y, deriv w y) :=
    funext fun y => YD4_eq S D Ψ α y _ _
  have dY : HasDerivAt (fun y => YD4 S D Ψ α y (w y) (deriv w y)) (LY (cYd S D Ψ α x, w1, w2)) x := by
    rw [eY]; exact hd_full dYH.hasFDerivAt hcY hw0 hw1
  -- `A`, `B` along the jet (near `x`)
  have evx : ∀ᶠ y in 𝓝 x, y ∈ Ioo (-1 : ℝ) 61 ∧ alG (S.k y) (aV D α y 0 + w y) ≠ 0 ∧
      alG (S.k y) (aV D α y 0 + 0) ≠ 0 := by
    have hwc : ContinuousAt w x := hw0.continuousAt
    filter_upwards [isOpen_Ioo.mem_nhds hx, (cont_al_w S D hwc).eventually_ne h0,
      (cont_al_w S D (w := fun _ => 0) continuousAt_const).eventually_ne hb] with y hy e0 eb
    exact ⟨hy, e0, eb⟩
  have eA : (fun y => AF S D Ψ α y (w y) (deriv w y)) =ᶠ[𝓝 x] fun y => AH (CCof S D Ψ α y, w y, deriv w y) := by
    filter_upwards [evx] with y ⟨hy, e0, eb⟩
    exact AF_eq S D (hasDerivAt_cY S D hΨ α hy) (phiY_diff (c := cY S D Ψ α y) e0 (al0 eb))
  have eB : (fun y => BF S D Ψ α y (w y) (deriv w y)) =ᶠ[𝓝 x] fun y => BH (cY S D Ψ α y, w y, deriv w y) := by
    filter_upwards [evx] with y ⟨_, e0, _⟩
    exact BF_eq' S D Ψ α y _ _ e0
  have dA : HasDerivAt (fun y => AF S D Ψ α y (w y) (deriv w y)) (LA (CCd S D Ψ α x, w1, w2)) x :=
    (hd_full dAH.hasFDerivAt hCC hw0 hw1).congr_of_eventuallyEq eA
  have dB : HasDerivAt (fun y => BF S D Ψ α y (w y) (deriv w y)) (LB (cYd S D Ψ α x, w1, w2)) x :=
    (hd_full dBH.hasFDerivAt hcY hw0 hw1).congr_of_eventuallyEq eB
  -- `P` along the jet
  have eP : (fun y => Pq S D Ψ α y (w y) (deriv w y) (iteratedDeriv 2 w y))
      = fun y => AF S D Ψ α y (w y) (deriv w y) * iteratedDeriv 2 w y
          + BF S D Ψ α y (w y) (deriv w y) * (iteratedDeriv 2 w y ^ 2 / 2) :=
    funext fun y => Pq_eq S D Ψ α y _ _ _
  have dP : HasDerivAt (fun y => Pq S D Ψ α y (w y) (deriv w y) (iteratedDeriv 2 w y))
      (LA (CCd S D Ψ α x, w1, w2) * w2 + AF S D Ψ α x w0 w1 * w3
        + (LB (cYd S D Ψ α x, w1, w2) * (w2 ^ 2 / 2) + BF S D Ψ α x w0 w1 * (2 * w2 * w3 / 2))) x := by
    rw [eP]
    have hsq : HasDerivAt (fun y => iteratedDeriv 2 w y ^ 2 / 2) (2 * w2 * w3 / 2) x := by
      have := (hw2.pow 2).div_const 2
      simpa using this
    exact (dA.mul hw2).add (dB.mul hsq)
  -- the linear part
  have dL := lin_ibp_pt S D Ψ α h1 h2 h3 h4 hW
  have dR := (dL.add (dY.mul hw3)).add dP
  -- slot derivatives at the jet `(w0, w1, w2)`
  have eYy : deriv (fun y => YD4 S D Ψ α y w0 w1) x = LY (cYd S D Ψ α x, 0, 0) := by
    rw [show (fun y => YD4 S D Ψ α y w0 w1) = fun y => YH (cY S D Ψ α y, w0, w1) from
      funext fun y => YD4_eq S D Ψ α y _ _]
    exact (hd_c dYH.hasFDerivAt hcY).deriv
  have eYs : deriv (fun t => YD4 S D Ψ α x t w1) w0 = LY (0, 1, 0) := by
    rw [show (fun t => YD4 S D Ψ α x t w1) = fun t => YH (cY S D Ψ α x, t, w1) from
      funext fun t => YD4_eq S D Ψ α x _ _]
    exact (hd_s dYH.hasFDerivAt).deriv
  have eYr : deriv (fun t => YD4 S D Ψ α x w0 t) w1 = LY (0, 0, 1) := by
    rw [show (fun t => YD4 S D Ψ α x w0 t) = fun t => YH (cY S D Ψ α x, w0, t) from
      funext fun t => YD4_eq S D Ψ α x _ _]
    exact (hd_r dYH.hasFDerivAt).deriv
  have hTh : ∀ t, Th S D Ψ α x w0 w1 t
      = Ψ x * D3f S D α x w0 w1 t - (LY (cYd S D Ψ α x, 0, 0) + LY (0, 1, 0) * w1 + LY (0, 0, 1) * t) := by
    intro t; unfold Th; rw [eYy, eYs, eYr]
  have hAF : AF S D Ψ α x w0 w1 = Ψ x * D3f S D α x w0 w1 0 - (LY (cYd S D Ψ α x, 0, 0) + LY (0, 1, 0) * w1) := by
    unfold AF; rw [hTh]; ring
  have hBF : BF S D Ψ α x w0 w1 = Ψ x * cS S D c110 α x w0 w1 - LY (0, 0, 1) := by
    unfold BF; rw [hTh, hTh, D3f_sub S D α x w0 w1 1]; ring
  -- `P_ex` at the jet
  have ev0 : ∀ᶠ s in 𝓝 w0, alG (S.k x) (aV D α x 0 + s) ≠ 0 := by
    have hc : Continuous fun s => alG (S.k x) (aV D α x 0 + s) := by unfold alG; fun_prop
    exact hc.continuousAt.eventually_ne h0
  have eAy : HasDerivAt (fun y => AF S D Ψ α y w0 w1) (LA (CCd S D Ψ α x, 0, 0)) x :=
    (hd_c (s := w0) (r := w1) dAH.hasFDerivAt hCC).congr_of_eventuallyEq (AF_near S D hΨ hx h0 hb)
  have eAs : HasDerivAt (fun s => AF S D Ψ α x s w1) (LA (0, 1, 0)) w0 :=
    (hd_s dAH.hasFDerivAt).congr_of_eventuallyEq (AF_near0 S D hΨ hx ev0 hb)
  have eAr : HasDerivAt (fun r => AF S D Ψ α x w0 r) (LA (0, 0, 1)) w1 := by
    rw [AF_all1 S D hΨ hx h0 hb]; exact hd_r dAH.hasFDerivAt
  have eBy : HasDerivAt (fun y => BF S D Ψ α y w0 w1) (LB (cYd S D Ψ α x, 0, 0)) x :=
    (hd_c (s := w0) (r := w1) dBH.hasFDerivAt hcY).congr_of_eventuallyEq (BF_near S D h0)
  have eBs : HasDerivAt (fun s => BF S D Ψ α x s w1) (LB (0, 1, 0)) w0 :=
    (hd_s dBH.hasFDerivAt).congr_of_eventuallyEq (BF_near0 S D ev0)
  have eBr : HasDerivAt (fun r => BF S D Ψ α x w0 r) (LB (0, 0, 1)) w1 := by
    rw [show (fun r => BF S D Ψ α x w0 r) = fun r => BH (cY S D Ψ α x, w0, r) from
      funext fun r => BF_eq' S D Ψ α x w0 r h0]
    exact hd_r dBH.hasFDerivAt
  have hPex := Pex_eq S D eAy.differentiableAt eBy.differentiableAt eAs.differentiableAt eBs.differentiableAt
    eAr.differentiableAt eBr.differentiableAt w2
  rw [eAy.deriv, eAs.deriv, eAr.deriv, eBy.deriv, eBs.deriv, eBr.deriv] at hPex
  -- assemble
  refine dR.congr_deriv ?_
  have hN := N_jet S D α w x
  have hD3 := D3f_sub S D α x w0 w1 w2
  have lY := lin3 LY (cYd S D Ψ α x) w1 w2
  have lA := lin3 LA (CCd S D Ψ α x) w1 w2
  have lB := lin3 LB (cYd S D Ψ α x) w1 w2
  simp only [iteratedDeriv_one] at hN ⊢
  unfold QR YD4
  rw [hN, hPex, lY, lA, lB, hAF, hBF, hD3]
  ring

/-- info: 'CWFlow.Hairclip.ModM.flux_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flux_hasDerivAt

end CWFlow.Hairclip.ModM
