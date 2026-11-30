import CWFlow.Hairclip.ModM.NlPairBdry

/-!
# Unit M6b, steps 4 and 6 (continuity): the flux `R`, `ΨN(w)` and `QR(x; w, w′, w″)` are continuous at every `x` of
`(−1, 61)` where `al ≠ 0`

Records: `writeup/lean_wp/UNITM_M6b/`. `QR = ΨR_rest − P_ex` with `P_ex` written through the derivatives of the
jointly `C^∞` representatives `Φ_A`, `Φ_B` (`PexF`, `Pex_eq_F`), whose `fderiv` is continuous; `F` itself is `Fv`
on the jet vector (`FX_eq_Fv`), `C^∞` where `al ≠ 0`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

section gen

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem cont_fd_app {Φ : P → ℝ} {p v : ℝ → P} {x : ℝ} (hΦ : ContDiffAt ℝ ∞ Φ (p x)) (hp : ContinuousAt p x)
    (hv : ContinuousAt v x) : ContinuousAt (fun y => fderiv ℝ Φ (p y) (v y)) x :=
  ((hΦ.fderiv_right (m := 0) (by simp)).continuousAt.comp hp).clm_apply hv

end gen

theorem cont_vJ {k m p q : ℝ → ℝ} {U : ℝ → Fin 5 → ℝ} {x : ℝ} (hk : ContinuousAt k x) (hm : ContinuousAt m x)
    (hp : ContinuousAt p x) (hq : ContinuousAt q x) (hU : ∀ j, ContinuousAt (fun y => U y j) x) :
    ContinuousAt (fun y => vJ (k y) (m y) (p y) (q y) (U y)) x := by
  refine continuousAt_pi.2 fun l => ?_
  fin_cases l
  exacts [hk, hm, hp, hq, hU 0, hU 1, hU 2, hU 3, hU 4]

variable (S : Shrinker) (D : SlowData)

theorem FX_eq_Fv (y : ℝ) (U : Fin 5 → ℝ) : FX S y U = Fv (vJ (S.k y) (S.m y) (S.p y) (S.q y) U) := rfl

theorem cont_aVj (α : ℝ) (j : ℕ) (hj : j < 4) (x : ℝ) : ContinuousAt (fun y => iteratedDeriv j (u0 D α) y) x :=
  (ha_j D α x j hj).continuousAt

theorem cont_aV4 (α : ℝ) (x : ℝ) : ContinuousAt (fun y => iteratedDeriv 4 (u0 D α) y) x := by
  have h4 : ContDiff ℝ 4 (u0 D α) := by
    unfold u0; exact (contDiff_const.mul D.psi3_contDiff).add (contDiff_const.mul D.h2_contDiff)
  exact (h4.continuous_iteratedDeriv 4 le_rfl).continuousAt

theorem cont_aV (α : ℝ) (x : ℝ) (j : Fin 5) : ContinuousAt (fun y => aV D α y j) x := by
  fin_cases j
  · exact cont_aVj D α 0 (by norm_num) x
  · exact cont_aVj D α 1 (by norm_num) x
  · exact cont_aVj D α 2 (by norm_num) x
  · exact cont_aVj D α 3 (by norm_num) x
  · exact cont_aV4 D α x

theorem cont_prof (x : ℝ) : ContinuousAt S.k x ∧ ContinuousAt S.m x ∧ ContinuousAt S.p x ∧ ContinuousAt S.q x :=
  ⟨(Fr.contDiff_k S).continuous.continuousAt, (contDiff_m S).continuous.continuousAt,
    (contDiff_pX S).continuous.continuousAt, (contDiff_q S).continuous.continuousAt⟩

/-! ### `P_ex` through `Φ_A`, `Φ_B` -/

/-- `DΦ_A` at `(C(y), z₀, z₁)`. -/
def LAf (Ψ : ℝ → ℝ) (α y z0 z1 : ℝ) : CC × ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ AH (CCof S D Ψ α y, z0, z1)
/-- `DΦ_B` at `(c_Y(y), z₀, z₁)`. -/
def LBf (Ψ : ℝ → ℝ) (α y z0 z1 : ℝ) : P4 × ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ BH (cY S D Ψ α y, z0, z1)

/-- The explicit `P_ex` (`Pex_eq` with the slot derivatives of `Φ_A`, `Φ_B`). -/
def PexF (Ψ : ℝ → ℝ) (α y z0 z1 z2 : ℝ) : ℝ :=
  (LAf S D Ψ α y z0 z1 (CCd S D Ψ α y, 0, 0) + z1 * LAf S D Ψ α y z0 z1 (0, 1, 0)) * z2
    + (LBf S D Ψ α y z0 z1 (cYd S D Ψ α y, 0, 0) / 2 + z1 * (LBf S D Ψ α y z0 z1 (0, 1, 0) / 2)
      + LAf S D Ψ α y z0 z1 (0, 0, 1)) * z2 ^ 2
    + LBf S D Ψ α y z0 z1 (0, 0, 1) / 2 * z2 ^ 3

theorem Pex_eq_F {Ψ : ℝ → ℝ} (hΨ : ContDiffOn ℝ 3 Ψ (Ioo (-1) 61)) {α y z0 : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 61)
    (h0 : alG (S.k y) (aV D α y 0 + z0) ≠ 0) (hb : alG (S.k y) (aV D α y 0 + 0) ≠ 0) (z1 z2 : ℝ) :
    Pex S D Ψ α y z0 z1 z2 = PexF S D Ψ α y z0 z1 z2 := by
  have hcY := hasDerivAt_cY S D hΨ α hy
  have hCC := hasDerivAt_CCof S D hΨ α hy
  have dAH : DifferentiableAt ℝ AH (CCof S D Ψ α y, z0, z1) :=
    (cdA_at S D (Ψ := Ψ) (z1 := z1) h0 hb).differentiableAt (by simp)
  have dBH : DifferentiableAt ℝ BH (cY S D Ψ α y, z0, z1) :=
    (cdB_at S D (Ψ := Ψ) (z1 := z1) h0).differentiableAt (by simp)
  have ev0 : ∀ᶠ s in 𝓝 z0, alG (S.k y) (aV D α y 0 + s) ≠ 0 := by
    have hc : Continuous fun s => alG (S.k y) (aV D α y 0 + s) := by unfold alG; fun_prop
    exact hc.continuousAt.eventually_ne h0
  have eAy : HasDerivAt (fun y' => AF S D Ψ α y' z0 z1) (LAf S D Ψ α y z0 z1 (CCd S D Ψ α y, 0, 0)) y :=
    (hd_c (s := z0) (r := z1) dAH.hasFDerivAt hCC).congr_of_eventuallyEq (AF_near S D hΨ hy h0 hb)
  have eAs : HasDerivAt (fun s => AF S D Ψ α y s z1) (LAf S D Ψ α y z0 z1 (0, 1, 0)) z0 :=
    (hd_s dAH.hasFDerivAt).congr_of_eventuallyEq (AF_near0 S D hΨ hy ev0 hb)
  have eAr : HasDerivAt (fun r => AF S D Ψ α y z0 r) (LAf S D Ψ α y z0 z1 (0, 0, 1)) z1 := by
    rw [AF_all1 S D hΨ hy h0 hb]; exact hd_r dAH.hasFDerivAt
  have eBy : HasDerivAt (fun y' => BF S D Ψ α y' z0 z1) (LBf S D Ψ α y z0 z1 (cYd S D Ψ α y, 0, 0)) y :=
    (hd_c (s := z0) (r := z1) dBH.hasFDerivAt hcY).congr_of_eventuallyEq (BF_near S D h0)
  have eBs : HasDerivAt (fun s => BF S D Ψ α y s z1) (LBf S D Ψ α y z0 z1 (0, 1, 0)) z0 :=
    (hd_s dBH.hasFDerivAt).congr_of_eventuallyEq (BF_near0 S D ev0)
  have eBr : HasDerivAt (fun r => BF S D Ψ α y z0 r) (LBf S D Ψ α y z0 z1 (0, 0, 1)) z1 := by
    rw [show (fun r => BF S D Ψ α y z0 r) = fun r => BH (cY S D Ψ α y, z0, r) from
      funext fun r => BF_eq' S D Ψ α y z0 r h0]
    exact hd_r dBH.hasFDerivAt
  rw [Pex_eq S D eAy.differentiableAt eBy.differentiableAt eAs.differentiableAt eBs.differentiableAt
    eAr.differentiableAt eBr.differentiableAt z2, eAy.deriv, eAs.deriv, eAr.deriv, eBy.deriv, eBs.deriv, eBr.deriv]
  rfl

/-! ### Continuity along the jet of a state -/

variable {Ψ : ℝ → ℝ} (hΨ : ContDiffOn ℝ 3 Ψ (Ioo (-1) 61)) {w : ℝ → ℝ} (hw : ContDiffOn ℝ 4 w (Ioo (-1) 61))
  {α x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61) (h0 : alG (S.k x) (aV D α x 0 + w x) ≠ 0)
  (hb : alG (S.k x) (aV D α x 0 + 0) ≠ 0)
include hΨ hw hx h0 hb

omit hΨ h0 hb in
theorem cont_wj (j : ℕ) (hj : j ≤ 4) : ContinuousAt (iteratedDeriv j w) x :=
  EI.continuousAt_iteratedDeriv_of_contDiffAt (hw.contDiffAt (isOpen_Ioo.mem_nhds hx)) (by exact_mod_cast hj)

omit hw h0 hb in
theorem cont_Psij (j : ℕ) (hj : j ≤ 3) : ContinuousAt (iteratedDeriv j Ψ) x :=
  EI.continuousAt_iteratedDeriv_of_contDiffAt (hΨ.contDiffAt (isOpen_Ioo.mem_nhds hx)) (by exact_mod_cast hj)

omit hΨ h0 hb in
theorem cont_w0 : ContinuousAt w x := by simpa using cont_wj hw hx 0 (by norm_num)

omit hΨ h0 hb in
theorem cont_w1 : ContinuousAt (deriv w) x := by simpa using cont_wj hw hx 1 (by norm_num)

omit hw h0 hb in
theorem cont_cY : ContinuousAt (cY S D Ψ α) x := (hasDerivAt_cY S D hΨ α hx).continuousAt

omit hw h0 hb in
theorem cont_CCof : ContinuousAt (CCof S D Ψ α) x := (hasDerivAt_CCof S D hΨ α hx).continuousAt

omit hw h0 hb in
theorem cont_cYd : ContinuousAt (cYd S D Ψ α) x := by
  obtain ⟨_, hm, _, _⟩ := cont_prof S x
  have h1 : ContinuousAt (deriv Ψ) x := by simpa using cont_Psij hΨ hx 1 (by norm_num)
  exact h1.prodMk (hm.prodMk ((cont_aVj D α 1 (by norm_num) x).prodMk (cont_aVj D α 2 (by norm_num) x)))

omit hw h0 hb in
theorem cont_CCd : ContinuousAt (CCd S D Ψ α) x := by
  obtain ⟨_, _, hp, _⟩ := cont_prof S x
  exact (cont_cYd S D hΨ hx).prodMk ((cont_Psij hΨ hx 2 (by norm_num)).prodMk ((hp.div_const 4).prodMk
    ((cont_aVj D α 2 (by norm_num) x).prodMk (cont_aVj D α 3 (by norm_num) x))))

omit hΨ hb in
theorem ev_state : ∀ᶠ y in 𝓝 x, y ∈ Ioo (-1 : ℝ) 61 ∧ alG (S.k y) (aV D α y 0 + w y) ≠ 0 := by
  filter_upwards [isOpen_Ioo.mem_nhds hx, (cont_al_w S D (cont_w0 hw hx)).eventually_ne h0] with y h1 h2
  exact ⟨h1, h2⟩

omit hΨ h0 hw hx in
theorem ev_base : ∀ᶠ y in 𝓝 x, alG (S.k y) (aV D α y 0 + 0) ≠ 0 :=
  (cont_al_w S D (w := fun _ => 0) continuousAt_const).eventually_ne hb

/-- `P_ex` along the jet is continuous. -/
theorem cont_PexJ : ContinuousAt (fun y => Pex S D Ψ α y (w y) (deriv w y) (iteratedDeriv 2 w y)) x := by
  have hA := cdA_at S D (Ψ := Ψ) (z1 := deriv w x) h0 hb
  have hB := cdB_at S D (Ψ := Ψ) (z1 := deriv w x) h0
  have pA : ContinuousAt (fun y => (CCof S D Ψ α y, w y, deriv w y)) x :=
    (cont_CCof S D hΨ hx).prodMk ((cont_w0 hw hx).prodMk (cont_w1 hw hx))
  have pB : ContinuousAt (fun y => (cY S D Ψ α y, w y, deriv w y)) x :=
    (cont_cY S D hΨ hx).prodMk ((cont_w0 hw hx).prodMk (cont_w1 hw hx))
  have cA : ∀ {v : ℝ → CC × ℝ × ℝ}, ContinuousAt v x →
      ContinuousAt (fun y => LAf S D Ψ α y (w y) (deriv w y) (v y)) x := fun hv =>
    cont_fd_app (Φ := AH) (p := fun y => (CCof S D Ψ α y, w y, deriv w y)) hA pA hv
  have cB : ∀ {v : ℝ → P4 × ℝ × ℝ}, ContinuousAt v x →
      ContinuousAt (fun y => LBf S D Ψ α y (w y) (deriv w y) (v y)) x := fun hv =>
    cont_fd_app (Φ := BH) (p := fun y => (cY S D Ψ α y, w y, deriv w y)) hB pB hv
  have c2 := cont_wj hw hx 2 (by norm_num)
  have c1 := cont_w1 hw hx
  have hF : ContinuousAt (fun y => PexF S D Ψ α y (w y) (deriv w y) (iteratedDeriv 2 w y)) x := by
    unfold PexF
    have a1 := cA ((cont_CCd S D (α := α) hΨ hx).prodMk (continuousAt_const (y := ((0 : ℝ), (0 : ℝ)))))
    have a2 := cA (continuousAt_const (y := ((0 : CC), (1 : ℝ), (0 : ℝ))))
    have a3 := cA (continuousAt_const (y := ((0 : CC), (0 : ℝ), (1 : ℝ))))
    have b1 := cB ((cont_cYd S D (α := α) hΨ hx).prodMk (continuousAt_const (y := ((0 : ℝ), (0 : ℝ)))))
    have b2 := cB (continuousAt_const (y := ((0 : P4), (1 : ℝ), (0 : ℝ))))
    have b3 := cB (continuousAt_const (y := ((0 : P4), (0 : ℝ), (1 : ℝ))))
    exact (((a1.add (c1.mul a2)).mul c2).add ((((b1.div_const 2).add (c1.mul (b2.div_const 2))).add a3).mul
      (c2.pow 2))).add ((b3.div_const 2).mul (c2.pow 3))
  refine hF.congr ?_
  filter_upwards [ev_state S D hw hx h0, ev_base S D hb] with y ⟨hy, e0⟩ eb
  exact (Pex_eq_F S D hΨ hy e0 eb _ _).symm

/-- `R_rest` along the jet is continuous. -/
theorem cont_RrJ : ContinuousAt (fun y => Rr S D α y (w y) (deriv w y) (iteratedDeriv 2 w y)) x := by
  obtain ⟨hk, hm, hp, hq⟩ := cont_prof S x
  have hal' : alG (S.k x) (aV D α x 0) ≠ 0 := al0 hb
  have v1 : ContinuousAt (fun y => vJ (S.k y) (S.m y) (S.p y) (S.q y)
      (shift3 (aV D α y) (w y) (deriv w y) (iteratedDeriv 2 w y))) x := by
    refine cont_vJ hk hm hp hq fun j => ?_
    fin_cases j
    · exact (cont_aV D α x 0).add (cont_w0 hw hx)
    · exact (cont_aV D α x 1).add (cont_w1 hw hx)
    · exact (cont_aV D α x 2).add (cont_wj hw hx 2 (by norm_num))
    · exact cont_aV D α x 3
    · exact cont_aV D α x 4
  have v0 : ContinuousAt (fun y => vJ (S.k y) (S.m y) (S.p y) (S.q y) (aV D α y)) x :=
    cont_vJ hk hm hp hq fun j => cont_aV D α x j
  have f1 : ContinuousAt (fun y => Fv (vJ (S.k y) (S.m y) (S.p y) (S.q y)
      (shift3 (aV D α y) (w y) (deriv w y) (iteratedDeriv 2 w y)))) x :=
    (cd_Fv (by simpa [vJ, shift3] using h0)).continuousAt.comp v1
  have f0 : ContinuousAt (fun y => Fv (vJ (S.k y) (S.m y) (S.p y) (S.q y) (aV D α y))) x :=
    (cd_Fv (by simpa [vJ] using hal')).continuousAt.comp v0
  have fd : ∀ i : Fin 5, ContinuousAt (fun y => fderiv ℝ Fv (vJ (S.k y) (S.m y) (S.p y) (S.q y) (aV D α y))
      (dirv i)) x := fun i =>
    cont_fd_app (cd_Fv (by simpa [vJ] using hal')) v0 continuousAt_const
  have hev : ∀ᶠ y in 𝓝 x, alG (S.k y) (aV D α y 0) ≠ 0 := by
    filter_upwards [ev_base S D hb] with y eb using al0 eb
  have hR : ContinuousAt (fun y => Fv (vJ (S.k y) (S.m y) (S.p y) (S.q y)
        (shift3 (aV D α y) (w y) (deriv w y) (iteratedDeriv 2 w y)))
      - Fv (vJ (S.k y) (S.m y) (S.p y) (S.q y) (aV D α y))
      - (w y * fderiv ℝ Fv (vJ (S.k y) (S.m y) (S.p y) (S.q y) (aV D α y)) (dirv 0)
        + deriv w y * fderiv ℝ Fv (vJ (S.k y) (S.m y) (S.p y) (S.q y) (aV D α y)) (dirv 1)
        + iteratedDeriv 2 w y * fderiv ℝ Fv (vJ (S.k y) (S.m y) (S.p y) (S.q y) (aV D α y)) (dirv 2))) x :=
    (f1.sub f0).sub ((((cont_w0 hw hx).mul (fd 0)).add ((cont_w1 hw hx).mul (fd 1))).add
      ((cont_wj hw hx 2 (by norm_num)).mul (fd 2)))
  refine hR.congr ?_
  filter_upwards [hev] with y ey
  unfold Rr dFX
  rw [dF_eq_fderiv 0 _ _ _ _ _ ey, dF_eq_fderiv 1 _ _ _ _ _ ey, dF_eq_fderiv 2 _ _ _ _ _ ey]
  rfl

/-- **`QR` along the jet is continuous.** -/
theorem cont_QRJ : ContinuousAt (fun y => QR S D Ψ α y (w y) (deriv w y) (iteratedDeriv 2 w y)) x := by
  have hP : ContinuousAt Ψ x := by simpa using cont_Psij hΨ hx 0 (by norm_num)
  exact (hP.mul (cont_RrJ S D hΨ hw hx h0 hb)).sub (cont_PexJ S D hΨ hw hx h0 hb)

/-- **`N(w)` is continuous.** -/
theorem cont_NAt : ContinuousAt (NAt S D α w) x := by
  obtain ⟨hk, hm, hp, hq⟩ := cont_prof S x
  have hal' : alG (S.k x) (aV D α x 0) ≠ 0 := al0 hb
  have v1 : ContinuousAt (fun y => vJ (S.k y) (S.m y) (S.p y) (S.q y)
      (fun j => aV D α y j + iteratedDeriv j w y)) x :=
    cont_vJ hk hm hp hq fun j => (cont_aV D α x j).add (cont_wj hw hx j (by omega))
  have v0 : ContinuousAt (fun y => vJ (S.k y) (S.m y) (S.p y) (S.q y) (aV D α y)) x :=
    cont_vJ hk hm hp hq fun j => cont_aV D α x j
  have f1 : ContinuousAt (fun y => Fv (vJ (S.k y) (S.m y) (S.p y) (S.q y)
      (fun j => aV D α y j + iteratedDeriv j w y))) x :=
    ContinuousAt.comp (g := Fv) (cd_Fv (by simpa [vJ, aV] using h0)).continuousAt v1
  have f0 : ContinuousAt (fun y => Fv (vJ (S.k y) (S.m y) (S.p y) (S.q y) (aV D α y))) x :=
    ContinuousAt.comp (g := Fv) (cd_Fv (by simpa [vJ] using hal')).continuousAt v0
  have hL : ContinuousAt (fun y => Lop (S.k y) (S.m y) (S.p y) (S.q y) (w y) (deriv w y) (iteratedDeriv 2 w y)
      (iteratedDeriv 3 w y) (iteratedDeriv 4 w y)) x := by
    have k3 := cont_wj hw hx 3 (by norm_num)
    have k4 := cont_wj hw hx 4 (by norm_num)
    have k2 := cont_wj hw hx 2 (by norm_num)
    have k1 := cont_w1 hw hx
    have k0 := cont_w0 hw hx
    unfold Lop l1 GraphOp.c0
    fun_prop
  refine ((f1.sub f0).sub hL).congr (Eventually.of_forall fun y => ?_)
  simp [NAt, Nop, Fv, vJ, aV]

end CWFlow.Hairclip.ModM
