import CWFlow.Hairclip.ModM.NlPairPhi
import CWFlow.Hairclip.ModM.NlPairRed

/-!
# Unit M6c-analytic, part 3: the remaining `QRHyp` clauses and **`QRAlg`** under `F3Reg + NumE0T + tip box`

Records: `writeup/lean_wp/UNITM_M6/`. At `x ∈ [0, x_χ₁]` with `Ψ ∈ C³` on `(−1, 61)` and `al ≠ 0` on the slice ball:

* `A, B` agree near `(x, z)` with `Φ_A(C(·), ·)`, `Φ_B(c_Y(·), ·)` (`AF_near`, `BF_near`), so `ABDiff` holds
  (`abDiff_of`) and `qc₁ = G₁`, `qc₂ = G₂` on the box with explicit `C^∞` maps `G₁, G₂` (`qc1_eq_G1`, `qc2_eq_G2`,
  `cd_G1`, `cd_G2`);
* `qrHyp_of`: `QRHyp` at `x`; **`qrAlg_hair`**: `QRAlg S D` from `F3Reg`, `NumE0T`, `6(1 − AG_MIN) < 1` and the tip box.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

section C

variable (S : Shrinker) (D : SlowData)

theorem ha_j (α y : ℝ) (j : ℕ) (hj : j < 4) :
    HasDerivAt (fun y => iteratedDeriv j (u0 D α) y) (iteratedDeriv (j + 1) (u0 D α) y) y :=
  K6.hasDerivAt_u0j D α y j hj

theorem hasDerivAt_cY {Ψ : ℝ → ℝ} (hΨ : ContDiffOn ℝ 3 Ψ (Ioo (-1) 61)) (α : ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 61) :
    HasDerivAt (cY S D Ψ α) (cYd S D Ψ α y) y := by
  have h0 : HasDerivAt Ψ (deriv Ψ y) y :=
    ((hΨ.differentiableOn (by norm_num)) y hy).differentiableAt (isOpen_Ioo.mem_nhds hy) |>.hasDerivAt
  exact h0.prodMk ((Fr.hasDerivAt_k S y).prodMk ((ha_j D α y 0 (by norm_num)).prodMk (ha_j D α y 1 (by norm_num))))

theorem hasDerivAt_CCof {Ψ : ℝ → ℝ} (hΨ : ContDiffOn ℝ 3 Ψ (Ioo (-1) 61)) (α : ℝ) {y : ℝ}
    (hy : y ∈ Ioo (-1 : ℝ) 61) : HasDerivAt (CCof S D Ψ α) (CCd S D Ψ α y) y := by
  have h1 : HasDerivAt (deriv Ψ) (iteratedDeriv 2 Ψ y) y := by
    have := EI.hasDerivAt_iteratedDeriv_of (n := 3) isOpen_Ioo hΨ hy (j := 1) (by norm_num)
    rwa [iteratedDeriv_one] at this
  exact (hasDerivAt_cY S D hΨ α hy).prodMk (h1.prodMk ((Fr.hasDerivAt_m S y).prodMk
    ((ha_j D α y 1 (by norm_num)).prodMk (ha_j D α y 2 (by norm_num)))))

theorem cont_alz (α z0 : ℝ) : Continuous fun y => alG (S.k y) (aV D α y 0 + z0) := by
  have hk : Continuous S.k := (Fr.contDiff_k S).continuous
  have ha : Continuous fun y => aV D α y 0 := continuous_iff_continuousAt.2 fun y =>
    (ha_j D α y 0 (by norm_num)).continuousAt
  unfold alG; fun_prop

theorem ev_al {α x z0 : ℝ} (h : alG (S.k x) (aV D α x 0 + z0) ≠ 0) :
    ∀ᶠ y in 𝓝 x, alG (S.k y) (aV D α y 0 + z0) ≠ 0 :=
  (cont_alz S D α z0).continuousAt.eventually_ne h

theorem phiY_diff {c : P4} {s r : ℝ} (h1 : alG c.2.1 (c.2.2.1 + s) ≠ 0) (h2 : alG c.2.1 c.2.2.1 ≠ 0) :
    DifferentiableAt ℝ (fun e => PhiY e s r) c :=
  (cd_PhiY (c := fun e : P4 => e) (s := fun _ => s) (r := fun _ => r) contDiffAt_id contDiffAt_const
    contDiffAt_const h1 h2).differentiableAt (by simp)

theorem al0 {k a : ℝ} (h : alG k (a + 0) ≠ 0) : alG k a ≠ 0 := by simpa using h

/-! ### Near-representations -/

variable {Ψ : ℝ → ℝ} (hΨ : ContDiffOn ℝ 3 Ψ (Ioo (-1) 61)) {α x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61)
include hΨ hx

theorem AF_near {z0 z1 : ℝ} (h0 : alG (S.k x) (aV D α x 0 + z0) ≠ 0) (hb : alG (S.k x) (aV D α x 0 + 0) ≠ 0) :
    (fun y => AF S D Ψ α y z0 z1) =ᶠ[𝓝 x] fun y => PhiA (CCof S D Ψ α y) z0 z1 := by
  filter_upwards [ev_al S D h0, ev_al S D hb, isOpen_Ioo.mem_nhds hx] with y e0 eb hy
  exact AF_eq S D (hasDerivAt_cY S D hΨ α hy) (phiY_diff (c := cY S D Ψ α y) e0 (al0 eb))

theorem AF_near0 {z0 z1 : ℝ} (h0 : ∀ᶠ s in 𝓝 z0, alG (S.k x) (aV D α x 0 + s) ≠ 0)
    (hb : alG (S.k x) (aV D α x 0 + 0) ≠ 0) :
    (fun s => AF S D Ψ α x s z1) =ᶠ[𝓝 z0] fun s => PhiA (CCof S D Ψ α x) s z1 := by
  filter_upwards [h0] with s e0
  exact AF_eq S D (hasDerivAt_cY S D hΨ α hx) (phiY_diff (c := cY S D Ψ α x) e0 (al0 hb))

theorem AF_all1 {z0 : ℝ} (h0 : alG (S.k x) (aV D α x 0 + z0) ≠ 0) (hb : alG (S.k x) (aV D α x 0 + 0) ≠ 0) :
    (fun r => AF S D Ψ α x z0 r) = fun r => PhiA (CCof S D Ψ α x) z0 r :=
  funext fun _ => AF_eq S D (hasDerivAt_cY S D hΨ α hx) (phiY_diff (c := cY S D Ψ α x) h0 (al0 hb))

omit hΨ hx in
theorem BF_near {z0 z1 : ℝ} (h0 : alG (S.k x) (aV D α x 0 + z0) ≠ 0) :
    (fun y => BF S D Ψ α y z0 z1) =ᶠ[𝓝 x] fun y => PhiB (cY S D Ψ α y) z0 z1 := by
  filter_upwards [ev_al S D h0] with y e0
  exact BF_eq' S D Ψ α y z0 z1 e0

omit hΨ hx in
theorem BF_near0 {z0 z1 : ℝ} (h0 : ∀ᶠ s in 𝓝 z0, alG (S.k x) (aV D α x 0 + s) ≠ 0) :
    (fun s => BF S D Ψ α x s z1) =ᶠ[𝓝 z0] fun s => PhiB (cY S D Ψ α x) s z1 := by
  filter_upwards [h0] with s e0
  exact BF_eq' S D Ψ α x s z1 e0

/-! ### Joint smoothness of the representatives -/

omit hΨ hx in
theorem cdA_at {z0 z1 : ℝ} (h0 : alG (S.k x) (aV D α x 0 + z0) ≠ 0) (hb : alG (S.k x) (aV D α x 0 + 0) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : CC × ℝ × ℝ => PhiA q.1 q.2.1 q.2.2) (CCof S D Ψ α x, z0, z1) :=
  cd_PhiA (C0 := CCof S D Ψ α x) h0 (al0 hb)

omit hΨ hx in
theorem cdB_at {z0 z1 : ℝ} (h0 : alG (S.k x) (aV D α x 0 + z0) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : P4 × ℝ × ℝ => PhiB q.1 q.2.1 q.2.2) (cY S D Ψ α x, z0, z1) :=
  cd_PhiB (c := fun q : P4 × ℝ × ℝ => q.1) (s := fun q => q.2.1) (r := fun q => q.2.2) (by fun_prop) (by fun_prop)
    (by fun_prop) h0

omit hΨ hx in
theorem cdA_C {z0 z1 : ℝ} (h0 : alG (S.k x) (aV D α x 0 + z0) ≠ 0) (hb : alG (S.k x) (aV D α x 0 + 0) ≠ 0) :
    DifferentiableAt ℝ (fun C => PhiA C z0 z1) (CCof S D Ψ α x) := by
  have h := cdA_at S D (Ψ := Ψ) (z1 := z1) h0 hb
  have hc : ContDiffAt ℝ ∞ (fun C : CC => ((C, z0, z1) : CC × ℝ × ℝ)) (CCof S D Ψ α x) := by fun_prop
  exact (ContDiffAt.comp (f := fun C : CC => ((C, z0, z1) : CC × ℝ × ℝ)) _ h hc).differentiableAt (by simp)

omit hΨ hx in
theorem cdB_c {z0 z1 : ℝ} (h0 : alG (S.k x) (aV D α x 0 + z0) ≠ 0) :
    DifferentiableAt ℝ (fun c => PhiB c z0 z1) (cY S D Ψ α x) := by
  have h := cdB_at S D (Ψ := Ψ) (z1 := z1) h0
  have hc : ContDiffAt ℝ ∞ (fun c : P4 => ((c, z0, z1) : P4 × ℝ × ℝ)) (cY S D Ψ α x) := by fun_prop
  exact (ContDiffAt.comp (f := fun c : P4 => ((c, z0, z1) : P4 × ℝ × ℝ)) _ h hc).differentiableAt (by simp)

omit hΨ hx in
theorem cdA_s {z0 z1 : ℝ} (h0 : alG (S.k x) (aV D α x 0 + z0) ≠ 0) (hb : alG (S.k x) (aV D α x 0 + 0) ≠ 0) :
    DifferentiableAt ℝ (fun s => PhiA (CCof S D Ψ α x) s z1) z0 := by
  have h := cdA_at S D (Ψ := Ψ) (z1 := z1) h0 hb
  have hc : ContDiffAt ℝ ∞ (fun s : ℝ => ((CCof S D Ψ α x, s, z1) : CC × ℝ × ℝ)) z0 := by fun_prop
  exact (ContDiffAt.comp (f := fun s : ℝ => ((CCof S D Ψ α x, s, z1) : CC × ℝ × ℝ)) _ h hc).differentiableAt
    (by simp)

omit hΨ hx in
theorem cdA_r {z0 z1 : ℝ} (h0 : alG (S.k x) (aV D α x 0 + z0) ≠ 0) (hb : alG (S.k x) (aV D α x 0 + 0) ≠ 0) :
    DifferentiableAt ℝ (fun r => PhiA (CCof S D Ψ α x) z0 r) z1 := by
  have h := cdA_at S D (Ψ := Ψ) (z1 := z1) h0 hb
  have hc : ContDiffAt ℝ ∞ (fun r : ℝ => ((CCof S D Ψ α x, z0, r) : CC × ℝ × ℝ)) z1 := by fun_prop
  exact (ContDiffAt.comp (f := fun r : ℝ => ((CCof S D Ψ α x, z0, r) : CC × ℝ × ℝ)) _ h hc).differentiableAt
    (by simp)

omit hΨ hx in
theorem cdB_s {z0 z1 : ℝ} (h0 : alG (S.k x) (aV D α x 0 + z0) ≠ 0) :
    DifferentiableAt ℝ (fun s => PhiB (cY S D Ψ α x) s z1) z0 := by
  have h := cdB_at S D (Ψ := Ψ) (z1 := z1) h0
  have hc : ContDiffAt ℝ ∞ (fun s : ℝ => ((cY S D Ψ α x, s, z1) : P4 × ℝ × ℝ)) z0 := by fun_prop
  exact (ContDiffAt.comp (f := fun s : ℝ => ((cY S D Ψ α x, s, z1) : P4 × ℝ × ℝ)) _ h hc).differentiableAt
    (by simp)

/-! ### `ABDiff` and the derivative values -/

theorem Ay_hasDeriv {z0 z1 : ℝ} (h0 : alG (S.k x) (aV D α x 0 + z0) ≠ 0) (hb : alG (S.k x) (aV D α x 0 + 0) ≠ 0) :
    HasDerivAt (fun y => AF S D Ψ α y z0 z1)
      (fderiv ℝ (fun C => PhiA C z0 z1) (CCof S D Ψ α x) (CCd S D Ψ α x)) x := by
  have h := HasFDerivAt.comp_hasDerivAt x (cdA_C S D (Ψ := Ψ) (z1 := z1) h0 hb).hasFDerivAt
    (hasDerivAt_CCof S D hΨ α hx)
  exact h.congr_of_eventuallyEq (AF_near S D hΨ hx h0 hb)

omit hΨ hx in
theorem By_hasDeriv (hΨ' : HasDerivAt (cY S D Ψ α) (cYd S D Ψ α x) x) {z0 z1 : ℝ}
    (h0 : alG (S.k x) (aV D α x 0 + z0) ≠ 0) :
    HasDerivAt (fun y => BF S D Ψ α y z0 z1)
      (fderiv ℝ (fun c => PhiB c z0 z1) (cY S D Ψ α x) (cYd S D Ψ α x)) x := by
  have h := HasFDerivAt.comp_hasDerivAt x (cdB_c S D (Ψ := Ψ) (z1 := z1) h0).hasFDerivAt hΨ'
  exact h.congr_of_eventuallyEq (BF_near S D h0)

omit hΨ hx in
/-- The open box is a neighbourhood of each of its points in each coordinate. -/
theorem ev_ball {z0 : ℝ} (hz : z0 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40))
    (hal : ∀ z ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), alG (S.k x) (aV D α x 0 + z) ≠ 0) :
    ∀ᶠ s in 𝓝 z0, alG (S.k x) (aV D α x 0 + s) ≠ 0 := by
  filter_upwards [isOpen_Ioo.mem_nhds hz] with s hs using hal s hs

theorem abDiff_of (hal : ∀ z ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), alG (S.k x) (aV D α x 0 + z) ≠ 0) {z0 z1 : ℝ}
    (hz0 : z0 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40)) : ABDiff S D Ψ α x z0 z1 := by
  have h0 := hal z0 hz0
  have hb := hal 0 zero_mem_box
  have ev := ev_ball S D hz0 hal
  refine ⟨(Ay_hasDeriv S D hΨ hx h0 hb).differentiableAt,
    (By_hasDeriv S D (hasDerivAt_cY S D hΨ α hx) h0).differentiableAt, ?_, ?_, ?_⟩
  · exact (cdA_s S D h0 hb).congr_of_eventuallyEq (AF_near0 S D hΨ hx ev hb)
  · exact (cdB_s S D h0).congr_of_eventuallyEq (BF_near0 S D ev)
  · rw [AF_all1 S D hΨ hx h0 hb]; exact cdA_r S D h0 hb

end C

/-! ### `qc₁ = G₁`, `qc₂ = G₂` on the box, and their smoothness -/

section G

variable (S : Shrinker) (D : SlowData)

/-- The explicit representative of `qc₁`. -/
def G1 (Ψ : ℝ → ℝ) (α x : ℝ) (z : ℝ × ℝ) : ℝ :=
  Ψ x * R1c S D α x z.1 z.2
    - (fderiv ℝ (fun C => PhiA C z.1 z.2) (CCof S D Ψ α x) (CCd S D Ψ α x)
      + z.2 * deriv (fun s => PhiA (CCof S D Ψ α x) s z.2) z.1)

/-- The explicit representative of `qc₂`. -/
def G2 (Ψ : ℝ → ℝ) (α x : ℝ) (z : ℝ × ℝ) : ℝ :=
  Ψ x * R2c S D α x z.1 z.2
    - (fderiv ℝ (fun c => PhiB c z.1 z.2) (cY S D Ψ α x) (cYd S D Ψ α x) / 2
      + z.2 * (deriv (fun s => PhiB (cY S D Ψ α x) s z.2) z.1 / 2)
      + deriv (fun r => PhiA (CCof S D Ψ α x) z.1 r) z.2)

variable {Ψ : ℝ → ℝ} (hΨ : ContDiffOn ℝ 3 Ψ (Ioo (-1) 61)) {α x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61)
  (hal : ∀ z ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), alG (S.k x) (aV D α x 0 + z) ≠ 0)
include hΨ hx hal

theorem qc1_eq_G1 {z : ℝ × ℝ} (hz : z ∈ Box2) : qc1 S D Ψ α x z.1 z.2 = G1 S D Ψ α x z := by
  have h0 := hal z.1 hz.1
  have hb := hal 0 zero_mem_box
  unfold qc1 G1
  rw [(Ay_hasDeriv S D hΨ hx h0 hb).deriv, (AF_near0 S D hΨ hx (ev_ball S D hz.1 hal) hb).deriv_eq]

theorem qc2_eq_G2 {z : ℝ × ℝ} (hz : z ∈ Box2) : qc2 S D Ψ α x z.1 z.2 = G2 S D Ψ α x z := by
  have h0 := hal z.1 hz.1
  have hb := hal 0 zero_mem_box
  unfold qc2 G2
  rw [(By_hasDeriv S D (hasDerivAt_cY S D hΨ α hx) h0).deriv,
    (BF_near0 S D (ev_ball S D hz.1 hal)).deriv_eq, AF_all1 S D hΨ hx h0 hb]

omit hΨ hx in
theorem cd_R1c {z : ℝ × ℝ} (hz : z ∈ Box2) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => R1c S D α x p.1 p.2) z := by
  have h0 := hal z.1 hz.1
  have hJ := contDiffAt_Jinv_comp (k := fun _ : ℝ × ℝ => S.k x) (u0 := fun p : ℝ × ℝ => aV D α x 0 + p.1)
    (u1 := fun p : ℝ × ℝ => aV D α x 1 + p.2) (x := z) contDiffAt_const (by fun_prop) (by fun_prop) h0
  have hA := contDiffAt_alG_comp (k := fun _ : ℝ × ℝ => S.k x) (u0 := fun p : ℝ × ℝ => aV D α x 0 + p.1) (x := z)
    contDiffAt_const (by fun_prop)
  have h4 : 4 * alG (S.k x) (aV D α x 0 + z.1) ≠ 0 := mul_ne_zero (by norm_num) h0
  unfold R1c cS Cof c100 c110 c200 c300
  fun_prop (disch := first | exact h0 | exact h4)

omit hΨ hx in
theorem cd_R2c {z : ℝ × ℝ} (hz : z ∈ Box2) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => R2c S D α x p.1 p.2) z := by
  have h0 := hal z.1 hz.1
  have hJ := contDiffAt_Jinv_comp (k := fun _ : ℝ × ℝ => S.k x) (u0 := fun p : ℝ × ℝ => aV D α x 0 + p.1)
    (u1 := fun p : ℝ × ℝ => aV D α x 1 + p.2) (x := z) contDiffAt_const (by fun_prop) (by fun_prop) h0
  have hA := contDiffAt_alG_comp (k := fun _ : ℝ × ℝ => S.k x) (u0 := fun p : ℝ × ℝ => aV D α x 0 + p.1) (x := z)
    contDiffAt_const (by fun_prop)
  unfold R2c cS Cof c200 c300
  fun_prop (disch := first | exact h0)

omit hΨ hx in
theorem cd_G1 {z : ℝ × ℝ} (hz : z ∈ Box2) : ContDiffAt ℝ ∞ (G1 S D Ψ α x) z := by
  have h0 := hal z.1 hz.1
  have hb := hal 0 zero_mem_box
  have hA := cdA_at S D (Ψ := Ψ) (z1 := z.2) h0 hb
  have t1 := gen_fd (Φ := PhiA) (c0 := CCof S D Ψ α x) (v := CCd S D Ψ α x) (z0 := z) hA
  have t2 := gen_d1 (Φ := PhiA) (c0 := CCof S D Ψ α x) (z0 := z) hA
  have tR := cd_R1c S D hal hz
  unfold G1
  exact (contDiffAt_const.mul tR).sub (t1.add (contDiffAt_snd.mul t2))

omit hΨ hx in
theorem cd_G2 {z : ℝ × ℝ} (hz : z ∈ Box2) : ContDiffAt ℝ ∞ (G2 S D Ψ α x) z := by
  have h0 := hal z.1 hz.1
  have hb := hal 0 zero_mem_box
  have hA := cdA_at S D (Ψ := Ψ) (z1 := z.2) h0 hb
  have hB := cdB_at S D (Ψ := Ψ) (z1 := z.2) h0
  have t1 := gen_fd (Φ := PhiB) (c0 := cY S D Ψ α x) (v := cYd S D Ψ α x) (z0 := z) hB
  have t2 := gen_d1 (Φ := PhiB) (c0 := cY S D Ψ α x) (z0 := z) hB
  have t3 := gen_d2 (Φ := PhiA) (c0 := CCof S D Ψ α x) (z0 := z) hA
  have tR := cd_R2c S D hal hz
  unfold G2
  exact (contDiffAt_const.mul tR).sub (((t1.div_const 2).add (contDiffAt_snd.mul (t2.div_const 2))).add t3)

omit hΨ hx hal in
theorem isOpen_Box2 : IsOpen Box2 := by
  show IsOpen (Ioo (-(1 / 40) : ℝ) (1 / 40) ×ˢ Ioo (-(1 / 40) : ℝ) (1 / 40))
  exact isOpen_Ioo.prod isOpen_Ioo

theorem cd_qc1 {z : ℝ × ℝ} (hz : z ∈ Box2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => qc1 S D Ψ α x p.1 p.2) z := by
  refine (cd_G1 S D (Ψ := Ψ) hal hz).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Box2.mem_nhds hz] with p hp using qc1_eq_G1 S D hΨ hx hal hp

theorem cd_qc2 {z : ℝ × ℝ} (hz : z ∈ Box2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => qc2 S D Ψ α x p.1 p.2) z := by
  refine (cd_G2 S D (Ψ := Ψ) hal hz).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Box2.mem_nhds hz] with p hp using qc2_eq_G2 S D hΨ hx hal hp

/-- **`QRHyp` at `x`.** -/
theorem qrHyp_of : QRHyp S D Ψ α x := by
  have hb := hal 0 zero_mem_box
  have F1 : ∀ p ∈ Box2, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => qc1 S D Ψ α x p.1 p.2) p :=
    fun p hp => cd_qc1 S D hΨ hx hal hp
  have F2 : ∀ p ∈ Box2, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => qc2 S D Ψ α x p.1 p.2) p :=
    fun p hp => cd_qc2 S D hΨ hx hal hp
  refine ⟨hal, fun z0 hz0 z1 _ => abDiff_of S D hΨ hx hal hz0, qrHyp_f0 S D hb, qrHyp_f1 S D hb,
    qrHyp_s0 S D hal, qrHyp_s0j S D hal, ?_, ?_, ?_, ?_⟩
  · intro z0 hz0
    have hsub : Ioo (-(1 / 40) : ℝ) (1 / 40) ⊆ {t | (z0, t) ∈ Box2} := fun t ht => ⟨hz0, ht⟩
    exact contDiffOn_infty.1 ((contDiffOn_slice F1 z0).mono hsub) 2
  · intro j _ s hs
    exact (contDiffAt_infty.1 (iterDeriv_param_slice F1 j (s0 := s) (t0 := 0) ⟨hs, zero_mem_box⟩) (2 - j)).contDiffWithinAt
  · intro z0 hz0
    have hsub : Ioo (-(1 / 40) : ℝ) (1 / 40) ⊆ {t | (z0, t) ∈ Box2} := fun t ht => ⟨hz0, ht⟩
    exact contDiffOn_infty.1 ((contDiffOn_slice F2 z0).mono hsub) 1
  · intro j _ s hs
    exact (contDiffAt_infty.1 (iterDeriv_param_slice F2 j (s0 := s) (t0 := 0) ⟨hs, zero_mem_box⟩) (1 - j)).contDiffWithinAt

end G

/-- **M6c: `QRAlg`** from `F3Reg`, `NumE0T` (with `6(1 − AG_MIN) < 1`) and the tip box. -/
theorem qrAlg_hair {S : Shrinker} {D : SlowData} {C : E02C} {Bf : Finset ℝ} (hlo : -2.25 ≤ S.sigmaTip)
    (hhi : S.sigmaTip ≤ -2.249) (hf : F3Reg D Bf) (hT : NumE0T S D C) (hag : 6 * (1 - C.AG_MIN) < 1) :
    QRAlg S D := by
  refine qrAlg_of S D fun i α hα x hx => ?_
  have hx' : x ∈ Ioo (-1 : ℝ) 61 := mem61X hlo hhi hx
  exact qrHyp_of S D (contDiffOn_PsiI S D hf i) hx' (qrHyp_al S D hT hag hx hα)

/-- info: 'CWFlow.Hairclip.ModM.qrAlg_hair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qrAlg_hair

end CWFlow.Hairclip.ModM
