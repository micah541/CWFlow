import CWFlow.Hairclip.E02S.NlCore

/-!
# WP20R, E0_nl unit N8: the strip `[x_χ₀, x_χ₁]` (weight `X = χ²`)

  `∫_strip ρ(R3 + Σ acoef wᵢwⱼ) + ∫_strip ρ c_dr w² ≤ 𝓗₈ + 𝓗₁`   (`strip_bound`)

with `𝓗₈ = h8E0` (field `NumE0T.c3s`) and `𝓗₁` the first line of `R0nlAdd` (field `NumE0T.mstrip`), from
`|w| ≤ S0s`, `|w′| = |v| ≤ sI1r` on the strip (`SupHyp`), the jet box `0.02` of `ValidityBox.strip`, and the strip
integrals `∫ρ ≤ IR`, `∫ρ²/W ≤ IRW²`, `ρ/W ≤ RW` (`NumE0T.strip`), `v = w′`, `v′ = w″` on `Z₁` (`‖·‖_W ≤ V₀, V₁`).
**Extra hypothesis `0 ≤ IRW`** (see `WP20R_REPORT.md`: the field gives `∫ρ²/W ≤ IRW²` only).
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S.NlJ

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : E02C} {α : ℝ} {w : ℝ → ℝ}

/-- The strip coefficients `(K₀, K₁, K₂, K₁₁, K₁₂, K₂₂)` of the bound
`K₀ + K₁|w′| + K₂|w″| + K₁₁w′² + K₁₂|w′||w″| + K₂₂w″²`. -/
structure SK where
  k0 : ℝ
  k1 : ℝ
  k2 : ℝ
  k11 : ℝ
  k12 : ℝ
  k22 : ℝ

def sk (C : E02C) (al s0 s1 : ℝ) : SK where
  k0 := C.C3S_300 * s0 ^ 3 + al * C.M_STRIP_00 * s0 ^ 2
  k1 := C.C3S_210 * s0 ^ 2 + al * C.M_STRIP_01 * s0
  k2 := C.C3S_201 * s0 ^ 2 + al * C.M_STRIP_02 * s0
  k11 := C.C3S_030 * s1 + C.C3S_120 * s0 + al * C.M_STRIP_11
  k12 := C.C3S_021 * s1 + C.C3S_111 * s0 + al * C.M_STRIP_12
  k22 := C.C3S_012 * s1 + C.C3S_102 * s0 + al * C.M_STRIP_22

def skf (K : SK) (h1 h2 : ℝ) : ℝ := K.k0 + K.k1 * |h1| + K.k2 * |h2| + K.k11 * h1 ^ 2 + K.k12 * (|h1| * |h2|) + K.k22 * h2 ^ 2

def SK.Nonneg (K : SK) : Prop := 0 ≤ K.k0 ∧ 0 ≤ K.k1 ∧ 0 ≤ K.k2 ∧ 0 ≤ K.k11 ∧ 0 ≤ K.k12 ∧ 0 ≤ K.k22

/-- The `M_STRIP` signs from the field (at `x_χ₀`, `α = 2.5·10⁻⁴`). -/
theorem mstrip_nonneg (S : Shrinker) (D : SlowData) (C : E02C) (hT : NumE0T S D C) (hx : S.xChi0 ≤ S.xChi1) :
    0 ≤ C.M_STRIP_00 ∧ 0 ≤ C.M_STRIP_01 ∧ 0 ≤ C.M_STRIP_02 ∧ 0 ≤ C.M_STRIP_11 ∧ 0 ≤ C.M_STRIP_12 ∧
      0 ≤ C.M_STRIP_22 := by
  obtain ⟨m00, m01, m02, m11, m12, m22⟩ := hT.mstrip S.xChi0 ⟨le_rfl, hx⟩ 2.5e-4 (by norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2.5e-4)] at m00 m01 m02 m11 m12 m22
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [abs_nonneg (acoef S D (chiSq S 0 S.xChi0) (chiSq S 1 S.xChi0) (chiSq S 2 S.xChi0) 2.5e-4 S.xChi0 0 0),
      abs_nonneg (cdrAt S D (chiSq S 0 S.xChi0) (chiSq S 1 S.xChi0) 2.5e-4 S.xChi0)]
  · nlinarith [abs_nonneg (acoef S D (chiSq S 0 S.xChi0) (chiSq S 1 S.xChi0) (chiSq S 2 S.xChi0) 2.5e-4 S.xChi0 0 1
      + acoef S D (chiSq S 0 S.xChi0) (chiSq S 1 S.xChi0) (chiSq S 2 S.xChi0) 2.5e-4 S.xChi0 1 0)]
  · nlinarith [abs_nonneg (acoef S D (chiSq S 0 S.xChi0) (chiSq S 1 S.xChi0) (chiSq S 2 S.xChi0) 2.5e-4 S.xChi0 0 2
      + acoef S D (chiSq S 0 S.xChi0) (chiSq S 1 S.xChi0) (chiSq S 2 S.xChi0) 2.5e-4 S.xChi0 2 0)]
  · nlinarith [abs_nonneg (acoef S D (chiSq S 0 S.xChi0) (chiSq S 1 S.xChi0) (chiSq S 2 S.xChi0) 2.5e-4 S.xChi0 1 1)]
  · nlinarith [abs_nonneg (acoef S D (chiSq S 0 S.xChi0) (chiSq S 1 S.xChi0) (chiSq S 2 S.xChi0) 2.5e-4 S.xChi0 1 2
      + acoef S D (chiSq S 0 S.xChi0) (chiSq S 1 S.xChi0) (chiSq S 2 S.xChi0) 2.5e-4 S.xChi0 2 1)]
  · nlinarith [abs_nonneg (acoef S D (chiSq S 0 S.xChi0) (chiSq S 1 S.xChi0) (chiSq S 2 S.xChi0) 2.5e-4 S.xChi0 2 2)]

/-- **Pointwise on the strip.** -/
theorem strip_pt (hT : NumE0T S D C) (hs : E02Signs C) {x : ℝ} (hx : x ∈ Icc S.xChi0 S.xChi1)
    (ha : |α| ≤ 2.5e-4) {h0 h1 h2 s0 s1 : ℝ} (b0 : |h0| ≤ 0.02) (b1 : |h1| ≤ 0.02) (b2 : |h2| ≤ 0.02)
    (e0 : |h0| ≤ s0) (e1 : |h1| ≤ s1) :
    R3 S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x h0 h1 h2
        + (∑ i : Fin 3, ∑ j : Fin 3, acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x i j
            * ![h0, h1, h2] i * ![h0, h1, h2] j)
        + cdrAt S D (chiSq S 0 x) (chiSq S 1 x) α x * h0 ^ 2
      ≤ skf (sk C |α| s0 s1) h1 h2 := by
  have c3 := hT.c3s x hx α h0 h1 h2 ha b0 b1 b2
  obtain ⟨m00, m01, m02, m11, m12, m22⟩ := hT.mstrip x hx α ha
  have g := hs
  simp only [E02Signs] at g
  obtain ⟨g012, g021, g030, g102, g111, g120, g201, g210, g300, -⟩ := g
  set a00 := acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 0 0
  set a01 := acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 0 1
  set a02 := acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 0 2
  set a10 := acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 1 0
  set a11 := acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 1 1
  set a12 := acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 1 2
  set a20 := acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 2 0
  set a21 := acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 2 1
  set a22 := acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 2 2
  set cd := cdrAt S D (chiSq S 0 x) (chiSq S 1 x) α x
  have z0 := abs_nonneg h0
  have z1 := abs_nonneg h1
  have z2 := abs_nonneg h2
  have hs0 : 0 ≤ s0 := z0.trans e0
  have hs1 : 0 ≤ s1 := z1.trans e1
  have sq0 : h0 ^ 2 ≤ s0 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ z0 e0 2
  have cb0 : |h0| ^ 3 ≤ s0 ^ 3 := pow_le_pow_left₀ z0 e0 3
  -- the cubic part
  have tc : |R3 S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x h0 h1 h2|
      ≤ C.C3S_300 * s0 ^ 3 + C.C3S_210 * s0 ^ 2 * |h1| + C.C3S_201 * s0 ^ 2 * |h2|
        + (C.C3S_030 * s1 + C.C3S_120 * s0) * h1 ^ 2 + (C.C3S_021 * s1 + C.C3S_111 * s0) * (|h1| * |h2|)
        + (C.C3S_012 * s1 + C.C3S_102 * s0) * h2 ^ 2 := by
    refine c3.trans ?_
    have u1 : C.C3S_012 * |h1| * h2 ^ 2 ≤ C.C3S_012 * s1 * h2 ^ 2 := m3 g012 e1 (sq_nonneg _)
    have u2 : C.C3S_021 * h1 ^ 2 * |h2| ≤ C.C3S_021 * s1 * (|h1| * |h2|) := by
      calc C.C3S_021 * h1 ^ 2 * |h2| = C.C3S_021 * |h1| * (|h1| * |h2|) := by rw [← sq_abs h1]; ring
        _ ≤ _ := m3 g021 e1 (mul_nonneg z1 z2)
    have u3 : C.C3S_030 * |h1| ^ 3 ≤ C.C3S_030 * s1 * h1 ^ 2 := by
      calc C.C3S_030 * |h1| ^ 3 = C.C3S_030 * |h1| * h1 ^ 2 := by rw [← sq_abs h1]; ring
        _ ≤ _ := m3 g030 e1 (sq_nonneg _)
    have u4 : C.C3S_102 * |h0| * h2 ^ 2 ≤ C.C3S_102 * s0 * h2 ^ 2 := m3 g102 e0 (sq_nonneg _)
    have u5 : C.C3S_111 * |h0| * |h1| * |h2| ≤ C.C3S_111 * s0 * (|h1| * |h2|) := by
      calc C.C3S_111 * |h0| * |h1| * |h2| = C.C3S_111 * |h0| * (|h1| * |h2|) := by ring
        _ ≤ _ := m3 g111 e0 (mul_nonneg z1 z2)
    have u6 : C.C3S_120 * |h0| * h1 ^ 2 ≤ C.C3S_120 * s0 * h1 ^ 2 := m3 g120 e0 (sq_nonneg _)
    have u7 : C.C3S_201 * h0 ^ 2 * |h2| ≤ C.C3S_201 * s0 ^ 2 * |h2| := m3 g201 sq0 z2
    have u8 : C.C3S_210 * h0 ^ 2 * |h1| ≤ C.C3S_210 * s0 ^ 2 * |h1| := m3 g210 sq0 z1
    have u9 : C.C3S_300 * |h0| ^ 3 ≤ C.C3S_300 * s0 ^ 3 := mul_le_mul_of_nonneg_left cb0 g300
    linarith
  -- the α-linear and drift part
  have tl : (∑ i : Fin 3, ∑ j : Fin 3, acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x i j
        * ![h0, h1, h2] i * ![h0, h1, h2] j) + cd * h0 ^ 2
      ≤ |α| * C.M_STRIP_00 * s0 ^ 2 + |α| * C.M_STRIP_01 * s0 * |h1| + |α| * C.M_STRIP_02 * s0 * |h2|
        + |α| * C.M_STRIP_11 * h1 ^ 2 + |α| * C.M_STRIP_12 * (|h1| * |h2|) + |α| * C.M_STRIP_22 * h2 ^ 2 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hα := abs_nonneg α
    have v0 : (a00 + cd) * h0 ^ 2 ≤ |α| * C.M_STRIP_00 * s0 ^ 2 := by
      calc (a00 + cd) * h0 ^ 2 ≤ (|a00| + |cd|) * h0 ^ 2 :=
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_add_le _ _)) (sq_nonneg _)
        _ ≤ (C.M_STRIP_00 * |α|) * s0 ^ 2 :=
            mul_le_mul m00 sq0 (sq_nonneg _) ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans m00)
        _ = _ := by ring
    have ab : ∀ (c : ℝ) (M : ℝ) (u v su : ℝ), |c| ≤ M * |α| → |u| ≤ su → c * (u * v) ≤ |α| * M * su * |v| := by
      intro c M u v su hc hu
      have hM : 0 ≤ M * |α| := (abs_nonneg _).trans hc
      calc c * (u * v) ≤ |c * (u * v)| := le_abs_self _
        _ = |c| * (|u| * |v|) := by rw [abs_mul, abs_mul]
        _ ≤ (M * |α|) * (su * |v|) :=
            mul_le_mul hc (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) (by positivity) hM
        _ = _ := by ring
    have v01 := ab (a01 + a10) C.M_STRIP_01 h0 h1 s0 m01 e0
    have v02 := ab (a02 + a20) C.M_STRIP_02 h0 h2 s0 m02 e0
    have v12 : (a12 + a21) * (h1 * h2) ≤ |α| * C.M_STRIP_12 * (|h1| * |h2|) := by
      have := ab (a12 + a21) C.M_STRIP_12 h1 h2 |h1| m12 le_rfl; linarith
    have v11 : a11 * h1 ^ 2 ≤ |α| * C.M_STRIP_11 * h1 ^ 2 := by
      calc a11 * h1 ^ 2 ≤ |a11| * h1 ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        _ ≤ C.M_STRIP_11 * |α| * h1 ^ 2 := mul_le_mul_of_nonneg_right m11 (sq_nonneg _)
        _ = _ := by ring
    have v22 : a22 * h2 ^ 2 ≤ |α| * C.M_STRIP_22 * h2 ^ 2 := by
      calc a22 * h2 ^ 2 ≤ |a22| * h2 ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        _ ≤ C.M_STRIP_22 * |α| * h2 ^ 2 := mul_le_mul_of_nonneg_right m22 (sq_nonneg _)
        _ = _ := by ring
    nlinarith [v0, v01, v02, v12, v11, v22]
  have tR := le_abs_self (R3 S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x h0 h1 h2)
  simp only [skf, sk]
  linarith

/-! ### Integration over the strip -/

theorem int_skf_le {a b : ℝ} (hab : a ≤ b) {f1 f2 : ℝ → ℝ} (c1 : ContinuousOn f1 (Icc a b))
    (c2 : ContinuousOn f2 (Icc a b)) {K : SK} (hK : K.Nonneg) {IR IRW RW V0 V1 : ℝ}
    (hIR : ∫ x in a..b, rho x ≤ IR) (hIRW : ∫ x in a..b, rho x ^ 2 / wW x ≤ IRW ^ 2) (hIRW0 : 0 ≤ IRW)
    (hRW : ∀ x ∈ Icc a b, rho x / wW x ≤ RW) (n1 : wl2 wW a b f1 ≤ V0) (n2 : wl2 wW a b f2 ≤ V1) :
    ∫ x in a..b, rho x * skf K (f1 x) (f2 x)
      ≤ K.k0 * IR + K.k1 * (IRW * V0) + K.k2 * (IRW * V1) + RW * (K.k11 * V0 ^ 2 + K.k12 * (V0 * V1) + K.k22 * V1 ^ 2) := by
  obtain ⟨p0, p1, p2, p11, p12, p22⟩ := hK
  have cr : ContinuousOn rho (Icc a b) := EI.continuous_rho.continuousOn
  have cW : ContinuousOn wW (Icc a b) := K6.continuous_wW.continuousOn
  have hW : ∀ x ∈ Icc a b, 0 ≤ wW x := fun x _ => (wW_pos x).le
  have hRW0 : 0 ≤ RW := (div_nonneg (rho_pos a).le (wW_pos a).le).trans (hRW a ⟨le_rfl, hab⟩)
  have ii : ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) → IntervalIntegrable g volume a b :=
    fun g hg => ContinuousOn.intervalIntegrable_of_Icc hab hg
  have iρ := ii rho cr
  have i1 := ii (fun x => rho x * |f1 x|) (cr.mul c1.abs)
  have i2 := ii (fun x => rho x * |f2 x|) (cr.mul c2.abs)
  have i11 := ii (fun x => rho x * f1 x ^ 2) (cr.mul (c1.pow 2))
  have i12 := ii (fun x => rho x * (|f1 x| * |f2 x|)) (cr.mul (c1.abs.mul c2.abs))
  have i22 := ii (fun x => rho x * f2 x ^ 2) (cr.mul (c2.pow 2))
  -- the six integrals
  have nρW : wl2 wW a b (fun x => rho x / wW x) ≤ IRW := by
    refine wl2_le_of_sq_le hIRW0 (le_trans (le_of_eq ?_) hIRW)
    refine integral_congr fun x _ => ?_
    have := (wW_pos x).ne'; field_simp
  have L1 : ∀ {f : ℝ → ℝ} {V : ℝ}, ContinuousOn f (Icc a b) → wl2 wW a b f ≤ V →
      ∫ x in a..b, rho x * |f x| ≤ IRW * V := by
    intro f V cf nf
    have e : ∫ x in a..b, rho x * |f x| = ∫ x in a..b, wW x * |rho x / wW x * f x| := by
      refine integral_congr fun x _ => ?_
      have hw := wW_pos x
      rw [abs_mul, abs_div, abs_of_pos (rho_pos x), abs_of_pos hw]; field_simp
    rw [e]
    have cq : ContinuousOn (fun x => rho x / wW x) (Icc a b) :=
      cr.div cW fun x _ => (wW_pos x).ne'
    refine (integral_W_abs_mul_le_of_ii hab hW (ii_W_sq_of_continuousOn hab cW cq) (ii_W_sq_of_continuousOn hab cW cf)
      (ii _ (cW.mul (cq.mul cf).abs))).trans ?_
    exact mul_le_mul nρW nf (wl2_nonneg _ _ _ _) hIRW0
  have L2 : ∀ {f g : ℝ → ℝ} {Vf Vg : ℝ}, ContinuousOn f (Icc a b) → ContinuousOn g (Icc a b) →
      wl2 wW a b f ≤ Vf → wl2 wW a b g ≤ Vg → ∫ x in a..b, rho x * (|f x| * |g x|) ≤ RW * (Vf * Vg) := by
    intro f g Vf Vg cf cg nf ng
    have m : ∫ x in a..b, rho x * (|f x| * |g x|) ≤ ∫ x in a..b, RW * (wW x * |f x * g x|) := by
      refine integral_mono_on hab (ii _ (cr.mul (cf.abs.mul cg.abs))) (ii _ (continuousOn_const.mul (cW.mul (cf.mul cg).abs)))
        fun x hx => ?_
      have hw := wW_pos x
      have : rho x ≤ RW * wW x := by have := hRW x hx; rwa [div_le_iff₀ hw] at this
      rw [abs_mul]
      calc rho x * (|f x| * |g x|) ≤ (RW * wW x) * (|f x| * |g x|) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    refine m.trans ?_
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((integral_W_abs_mul_le_of_ii hab hW (ii_W_sq_of_continuousOn hab cW cf)
      (ii_W_sq_of_continuousOn hab cW cg) (ii _ (cW.mul (cf.mul cg).abs))).trans ?_) hRW0
    exact mul_le_mul nf ng (wl2_nonneg _ _ _ _) ((wl2_nonneg _ _ _ _).trans nf)
  have s1 := L1 c1 n1
  have s2 := L1 c2 n2
  have s11 : ∫ x in a..b, rho x * f1 x ^ 2 ≤ RW * (V0 * V0) := by
    have := L2 c1 c1 n1 n1
    refine le_trans (le_of_eq ?_) this
    refine integral_congr fun x _ => ?_
    rw [← sq_abs (f1 x)]; ring
  have s22 : ∫ x in a..b, rho x * f2 x ^ 2 ≤ RW * (V1 * V1) := by
    have := L2 c2 c2 n2 n2
    refine le_trans (le_of_eq ?_) this
    refine integral_congr fun x _ => ?_
    rw [← sq_abs (f2 x)]; ring
  have s12 := L2 c1 c2 n1 n2
  have e : ∫ x in a..b, rho x * skf K (f1 x) (f2 x)
      = K.k0 * (∫ x in a..b, rho x) + K.k1 * (∫ x in a..b, rho x * |f1 x|) + K.k2 * (∫ x in a..b, rho x * |f2 x|)
        + K.k11 * (∫ x in a..b, rho x * f1 x ^ 2) + K.k12 * (∫ x in a..b, rho x * (|f1 x| * |f2 x|))
        + K.k22 * (∫ x in a..b, rho x * f2 x ^ 2) := by
    simp only [← intervalIntegral.integral_const_mul]
    rw [← integral_add (iρ.const_mul _) (i1.const_mul _), ← integral_add ((iρ.const_mul _).add (i1.const_mul _))
      (i2.const_mul _), ← integral_add (((iρ.const_mul _).add (i1.const_mul _)).add (i2.const_mul _))
      (i11.const_mul _), ← integral_add ((((iρ.const_mul _).add (i1.const_mul _)).add (i2.const_mul _)).add
      (i11.const_mul _)) (i12.const_mul _), ← integral_add (((((iρ.const_mul _).add (i1.const_mul _)).add
      (i2.const_mul _)).add (i11.const_mul _)).add (i12.const_mul _)) (i22.const_mul _)]
    refine integral_congr fun x _ => ?_
    simp only [skf]; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hIR p0
  have := mul_le_mul_of_nonneg_left s1 p1
  have := mul_le_mul_of_nonneg_left s2 p2
  have := mul_le_mul_of_nonneg_left s11 p11
  have := mul_le_mul_of_nonneg_left s12 p12
  have := mul_le_mul_of_nonneg_left s22 p22
  nlinarith

/-- info: 'CWFlow.Hairclip.E02S.NlJ.int_skf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms int_skf_le

/-- info: 'CWFlow.Hairclip.E02S.NlJ.strip_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms strip_pt

end CWFlow.Hairclip.E02S.NlJ
