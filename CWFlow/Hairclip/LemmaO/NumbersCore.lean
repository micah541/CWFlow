import CWFlow.Hairclip.LemmaO.Defs

/-!
# Lemma O numbers: generic bounding lemmas (WP-5)

Monotonicity lemmas used by `NumbersCone.lean` / `NumbersFar.lean` to turn the certified numbers of
`lemmaO_v32/lemmaO_v32_interval.py` into kernel-checked theorems about the `def`s of `Defs.lean`.
No hypotheses on solutions: only real-number inequalities. Square roots are bounded through rational squares.
-/

noncomputable section

namespace CWFlow.Hairclip.LemmaO

open Real

/-- `√x ≤ y` from `x ≤ y²`, `0 ≤ y`. -/
lemma sqrt_le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := (Real.sqrt_le_left hy).2 h

/-- `y ≤ √x` from `y² ≤ x`, `0 ≤ y`. -/
lemma le_sqrt_of_sq {x y : ℝ} (_hy : 0 ≤ y) (h : y ^ 2 ≤ x) : y ≤ √x := Real.le_sqrt_of_sq_le h

lemma CC1_nonneg : 0 ≤ CC1 := by unfold CC1 rr; norm_num
lemma CC2_nonneg : 0 ≤ CC2 := by unfold CC2 rr; norm_num
lemma aMin_pos : 0 < aMin := by unfold aMin; norm_num

/-- `f(u)` of `fPoly` with the atoms of `P` as arguments. -/
def fAbs (Z q κ sk s3 s4 n K u : ℝ) : ℝ :=
  -aMin * u ^ 8 + (8 * Z * (2 * Z * κ + sk * u ^ 2) + q * κ) * u ^ 4
    + (u ^ 4 + 8 * Z * (2 * Z * κ + sk * u ^ 2) + q * κ)
      * (n + CC1 * K * (2 * Z * κ + sk * u ^ 2) + 2 * CC2 * (κ * sk * (s3 + s4 * u)))

lemma fPoly_eq (P : Params) (u : ℝ) :
    P.fPoly u = fAbs P.Z P.q P.kappa (√P.kappa) (√(3 * P.Z * P.kappa)) (√(√P.kappa)) P.nu0 P.K2 u := rfl

lemma fAbs_mono {Z Z' q q' κ κ' sk sk' s3 s3' s4 s4' n n' K K' u : ℝ} (hu : 0 ≤ u)
    (hZ0 : 0 ≤ Z) (hq0 : 0 ≤ q) (hκ0 : 0 ≤ κ) (hsk0 : 0 ≤ sk) (hs30 : 0 ≤ s3) (hs40 : 0 ≤ s4) (hK0 : 0 ≤ K) (hn0 : 0 ≤ n)
    (hZ : Z ≤ Z') (hq : q ≤ q') (hκ : κ ≤ κ') (hsk : sk ≤ sk') (hs3 : s3 ≤ s3') (hs4 : s4 ≤ s4')
    (hn : n ≤ n') (hK : K ≤ K') :
    fAbs Z q κ sk s3 s4 n K u ≤ fAbs Z' q' κ' sk' s3' s4' n' K' u := by
  have h1 := CC1_nonneg
  have h2 := CC2_nonneg
  have hZ0' := hZ0.trans hZ
  have hq0' := hq0.trans hq
  have hκ0' := hκ0.trans hκ
  have hsk0' := hsk0.trans hsk
  have hs30' := hs30.trans hs3
  have hs40' := hs40.trans hs4
  have hK0' := hK0.trans hK
  unfold fAbs
  gcongr

/-- Basic nonnegativity of the atoms of `P`. -/
lemma wE_pos (P : Params) (hA : P.Admissible) : 0 < wE P.X P.w := by
  unfold wE; obtain ⟨h1, h2, h3, h4⟩ := hA; linarith

lemma Z_nonneg (P : Params) (hA : P.Admissible) : 0 ≤ P.Z := by
  unfold Params.Z S1
  exact div_nonneg (by norm_num) (wE_pos P hA).le

lemma Z2_nonneg (P : Params) (hA : P.Admissible) : 0 ≤ P.Z2 := by
  unfold Params.Z2 S2
  have := wE_pos P hA
  positivity

lemma q_nonneg (P : Params) (hA : P.Admissible) : 0 ≤ P.q := by
  unfold Params.q
  have := Z2_nonneg P hA
  positivity

lemma kappa_nonneg (P : Params) (hA : P.Admissible) (hM : 0 ≤ P.M) : 0 ≤ P.kappa := by
  unfold Params.kappa
  obtain ⟨h1, h2, h3, h4⟩ := hA
  have : 0 ≤ P.lam * P.M := mul_nonneg (Real.sqrt_nonneg _) hM
  exact add_nonneg h4 (le_min this h4)

lemma nu0_nonneg (P : Params) (hA : P.Admissible) (hM : 0 ≤ P.M) (hK2 : 0 ≤ P.K2) : 0 ≤ P.nu0 := by
  have h1 := CC1_nonneg
  have h2 := CC2_nonneg
  have hk := kappa_nonneg P hA hM
  have hl : 0 ≤ P.lam := Real.sqrt_nonneg _
  unfold Params.nu0 CC3 CC4
  positivity

/-- `C_*` bound from a polynomial bound with rational (upper) atoms. -/
theorem csBound_of (P : Params) (hA : P.Admissible) (hM : 0 ≤ P.M) (hK2 : 0 ≤ P.K2) (Cs : ℝ)
    (Zr qr κr skr s3r s4r nr Kr : ℝ)
    (hZ : P.Z ≤ Zr) (hq : P.q ≤ qr) (hκ : P.kappa ≤ κr) (hsk : √P.kappa ≤ skr)
    (hs3 : √(3 * P.Z * P.kappa) ≤ s3r) (hs4 : √(√P.kappa) ≤ s4r) (hn : P.nu0 ≤ nr) (hK : P.K2 ≤ Kr)
    (hpoly : ∀ u : ℝ, 0 ≤ u → fAbs Zr qr κr skr s3r s4r nr Kr u ≤ Cs / 2) : P.CsBound Cs := by
  intro u hu
  rw [fPoly_eq]
  exact le_trans (fAbs_mono hu (Z_nonneg P hA) (q_nonneg P hA) (kappa_nonneg P hA hM) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hK2 (nu0_nonneg P hA hM hK2) hZ hq hκ hsk hs3 hs4 hn hK) (hpoly u hu)


/-! ## Λ₁, Y_c, C₁, C₂, t* -/

lemma Lam1_le (P : Params) (br gr : ℝ) (hb0 : 0 ≤ P.beta1) (hb : P.beta1 ≤ br) (hg : P.gamma1 ≤ gr) :
    P.Lam1 ≤ br ^ 2 / (2 * aMin) + 2 * gr := by
  have := aMin_pos
  unfold Params.Lam1
  gcongr

lemma Lam1_pos (P : Params) (hg : 0 < P.gamma1) : 0 < P.Lam1 := by
  have := aMin_pos
  unfold Params.Lam1
  positivity

lemma Zq_pos (P : Params) (hA : P.Admissible) : 0 < P.Zq := by
  obtain ⟨_, h2, _, _⟩ := hA
  unfold Params.Zq S1
  positivity

lemma ell_pos (P : Params) (hA : P.Admissible) : 0 < P.ell := by
  obtain ⟨_, h2, _, _⟩ := hA
  unfold Params.ell
  linarith

lemma Yc_pos (P : Params) (hA : P.Admissible) (Cs : ℝ) (hL0 : 0 < P.Lam1) : 0 < P.Yc Cs := by
  have := Zq_pos P hA
  have h : 0 < √P.Lam1 := Real.sqrt_pos.2 hL0
  unfold Params.Yc
  have : 0 ≤ √(√(P.Lam1 * Cs)) := Real.sqrt_nonneg _
  positivity

lemma Yc_le (P : Params) (Cs Lr sL y4 zr : ℝ) (hL : P.Lam1 ≤ Lr) (hCs0 : 0 ≤ Cs) (hsL : 0 ≤ sL)
    (hLr : Lr ≤ sL ^ 2) (hy4 : 0 ≤ y4) (hy : Lr * Cs ≤ y4 ^ 4) (hzq : P.Zq ≤ zr) (hzq0 : 0 ≤ P.Zq)
    (hL0 : 0 ≤ P.Lam1) :
    P.Yc Cs ≤ 2 * zr * sL + y4 := by
  have h1 : √P.Lam1 ≤ sL := sqrt_le_of_sq hsL (hL.trans hLr)
  have h2 : √(√(P.Lam1 * Cs)) ≤ y4 := by
    refine sqrt_le_of_sq hy4 (sqrt_le_of_sq (sq_nonneg _) ?_)
    have : P.Lam1 * Cs ≤ Lr * Cs := mul_le_mul_of_nonneg_right hL hCs0
    nlinarith
  unfold Params.Yc
  have : 2 * P.Zq * √P.Lam1 ≤ 2 * zr * sL :=
    mul_le_mul (by linarith) h1 (Real.sqrt_nonneg _) (by linarith [hzq0, hzq])
  linarith

lemma C1_le_left (P : Params) (Cs Ycr sL zr c : ℝ) (hc0 : 0 ≤ c) (hsL : 0 ≤ sL) (hzr : 0 ≤ zr)
    (hL : P.Lam1 ≤ sL ^ 2) (hY : P.Yc Cs ≤ Ycr) (hYc0 : 0 ≤ P.Yc Cs) (hZq0 : 0 ≤ P.Zq) (hzq : P.Zq ≤ zr)
    (hc : sL * (Ycr + zr * sL) ≤ c ^ 2) : P.C1 Cs ≤ c := by
  have h1 : √P.Lam1 ≤ sL := sqrt_le_of_sq hsL hL
  unfold Params.C1
  refine sqrt_le_of_sq hc0 (le_trans (min_le_left _ _) (le_trans ?_ hc))
  have h3 : P.Yc Cs + P.Zq * √P.Lam1 ≤ Ycr + zr * sL :=
    add_le_add hY (mul_le_mul hzq h1 (Real.sqrt_nonneg _) hzr)
  exact mul_le_mul h1 h3 (add_nonneg hYc0 (mul_nonneg hZq0 (Real.sqrt_nonneg _))) hsL

lemma C1_le_right (P : Params) (Cs Ycr sL er Lr c : ℝ) (hc0 : 0 ≤ c) (hsL : 0 ≤ sL) (her : 0 < er)
    (hL : P.Lam1 ≤ Lr) (hLs : Lr ≤ sL ^ 2) (hell : er ≤ P.ell) (hY : P.Yc Cs ≤ Ycr) (hYc0 : 0 ≤ P.Yc Cs)
    (hL0 : 0 ≤ P.Lam1)
    (hc : Lr / er + 2 * sL * Ycr ≤ c ^ 2) : P.C1 Cs ≤ c := by
  have h1 : √P.Lam1 ≤ sL := sqrt_le_of_sq hsL (hL.trans hLs)
  unfold Params.C1
  refine sqrt_le_of_sq hc0 (le_trans (min_le_right _ _) (le_trans ?_ hc))
  have h3 : P.Lam1 / P.ell ≤ Lr / er := div_le_div₀ (hL0.trans hL) hL her hell
  have h4 : 2 * √P.Lam1 * P.Yc Cs ≤ 2 * sL * Ycr :=
    mul_le_mul (by linarith) hY hYc0 (by linarith)
  linarith

lemma C2_le_left (P : Params) (Cs Ycr sC zr c : ℝ) (hc0 : 0 ≤ c) (hsC : 0 ≤ sC) (hzr : 0 ≤ zr)
    (hCs : Cs ≤ sC ^ 2) (hY : P.Yc Cs ≤ Ycr) (hYc0 : 0 ≤ P.Yc Cs) (hZq0 : 0 ≤ P.Zq) (hzq : P.Zq ≤ zr)
    (hc : Ycr * (sC + zr * Ycr) ≤ c ^ 2) : P.C2 Cs ≤ c := by
  have h1 : √Cs ≤ sC := sqrt_le_of_sq hsC hCs
  unfold Params.C2
  refine sqrt_le_of_sq hc0 (le_trans (min_le_left _ _) (le_trans ?_ hc))
  have h3 : √Cs + P.Zq * P.Yc Cs ≤ sC + zr * Ycr :=
    add_le_add h1 (mul_le_mul hzq hY hYc0 hzr)
  exact mul_le_mul hY h3 (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hZq0 hYc0)) (hYc0.trans hY)

lemma C2_le_right (P : Params) (Cs Ycr sC er c : ℝ) (hc0 : 0 ≤ c) (hsC : 0 ≤ sC) (her : 0 < er)
    (hCs : Cs ≤ sC ^ 2) (hell : er ≤ P.ell) (hY : P.Yc Cs ≤ Ycr) (hYc0 : 0 ≤ P.Yc Cs)
    (hc : Ycr ^ 2 / er + 2 * Ycr * sC ≤ c ^ 2) : P.C2 Cs ≤ c := by
  have h1 : √Cs ≤ sC := sqrt_le_of_sq hsC hCs
  unfold Params.C2
  refine sqrt_le_of_sq hc0 (le_trans (min_le_right _ _) (le_trans ?_ hc))
  have h3 : P.Yc Cs ^ 2 / P.ell ≤ Ycr ^ 2 / er :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hYc0 hY 2) her hell
  have h4 : 2 * P.Yc Cs * √Cs ≤ 2 * Ycr * sC :=
    mul_le_mul (by linarith) h1 (Real.sqrt_nonneg _) (by linarith [hYc0.trans hY])
  linarith

lemma C1_pos (P : Params) (hA : P.Admissible) (Cs : ℝ) (hL0 : 0 < P.Lam1) : 0 < P.C1 Cs := by
  have hY := Yc_pos P hA Cs hL0
  have hZ := Zq_pos P hA
  have he := ell_pos P hA
  have h : 0 < √P.Lam1 := Real.sqrt_pos.2 hL0
  unfold Params.C1
  apply Real.sqrt_pos.2
  apply lt_min <;> positivity

lemma C2_pos (P : Params) (hA : P.Admissible) (Cs : ℝ) (hL0 : 0 < P.Lam1) (hCs : 0 < Cs) : 0 < P.C2 Cs := by
  have hY := Yc_pos P hA Cs hL0
  have hZ := Zq_pos P hA
  have he := ell_pos P hA
  have h : 0 < √Cs := Real.sqrt_pos.2 hCs
  unfold Params.C2
  apply Real.sqrt_pos.2
  apply lt_min <;> positivity

lemma tstar_ge (P : Params) (fs Cs c1 c2 c3 : ℝ) (hfM : 0 ≤ fs * P.M)
    (h1 : 0 < P.C1 Cs) (h1' : P.C1 Cs ≤ c1) (h2 : 0 < P.C2 Cs) (h2' : P.C2 Cs ≤ c2)
    (h3 : 0 < Cs) (h3' : Cs ≤ c3) :
    min ((fs * P.M / c1) ^ 2) (min ((fs * P.M / c2) ^ 2) (2 * (fs * P.M) ^ 2 / c3)) ≤ P.tstar fs Cs := by
  unfold Params.tstar Params.tstar1 Params.tstar2 Params.tstar3 Params.C3
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · exact pow_le_pow_left₀ (div_nonneg hfM (by linarith)) (div_le_div_of_nonneg_left hfM h1 h1') 2
  · exact pow_le_pow_left₀ (div_nonneg hfM (by linarith)) (div_le_div_of_nonneg_left hfM h2 h2') 2
  · exact div_le_div_of_nonneg_left (by positivity) h3 h3'

end CWFlow.Hairclip.LemmaO
