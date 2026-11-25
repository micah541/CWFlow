import CWFlow.Hairclip.LemmaO.E3L2

/-!
# Lemma O, level 3 (WP-3): the fixed-time inequality

Proposition 3 of `writeup/lemmaO/lemmaO.tex` (l.105–133), Steps 2–4, at one fixed time, in the cylinder form of
`lemmaO_v2.tex` (`I₀ = [-X, X]`, `λ = √(2X)`). With `T = (ζ⁴g₃)″ = ζ⁴g₅ + 8ζ³ζ′g₄ + Qg₃`,
`Q = 12ζ²ζ′² + 4ζ³ζ″` (Step 1), and `G_xx = a p₄ + c₁p₁p₃ + c₂p₂² + c₃p₁²p₂ + c₄p₁⁴` ((Gxx), l.55),
`slice_bound` proves `−∫ T·G_xx ≤ C_*/2` (`= ½E₃′` by Step 1, proved in `E3.lean`).

Everything is abstract: `ζ, ζ′, ζ″` are any functions with the cutoff properties, `a, c₁, …, c₄` any continuous
functions with the coefficient bounds of Lemma 1 (instantiated with `a(h_x)`, … in `E3.lean`), `p_k` the
derivatives of `h(t,·)`, `j_k` those of `h₀`, `g_k = p_{k-1} − j_k` (`p₂ = h_xxx`, `j₃ = h₀‴`).
The six terms of Step 2 and the bounds of Step 3 are the text's, term by term (see the comments).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.LemmaO

private lemma sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  rw [show a + b = (√a) ^ 2 + (√b) ^ 2 by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]]
  calc √((√a) ^ 2 + (√b) ^ 2) ≤ √((√a + √b) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b])
    _ = √a + √b := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))

private lemma am2 {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private lemma apow {a A : ℝ} (n : ℕ) (ha : |a| ≤ A) : |a ^ n| ≤ A ^ n := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha n

theorem rr_pos : 0 < rr := by unfold rr; norm_num
theorem aMin_pos : 0 < aMin := by unfold aMin; norm_num
theorem CC1_nonneg : 0 ≤ CC1 := by unfold CC1; have := rr_pos; positivity
theorem CC2_nonneg : 0 ≤ CC2 := by unfold CC2; have := rr_pos; positivity

/-- Step 4 (l.131): with `u = s^{1/4}`, the bound of Step 2 is at most `f(u)`, given the bounds of Step 3
(`Y ≤ Ȳ`, `ω² ≤ K^{3/2}(Y + ZK)^{1/2}`, `ν ≤ ν₀ + C₁′K₂Y + 2C₂′ω²`). Here `ω` stands for `ω²` of the text. -/
theorem e3_algebra (P : Params) {s Y ν ω : ℝ} (hZ : 0 ≤ P.Z) (hq : 0 ≤ P.q) (hK : 0 ≤ P.kappa)
    (hK2 : 0 ≤ P.K2) (hs : 0 ≤ s) (hY0 : 0 ≤ Y) (hν0 : 0 ≤ ν)
    (hY : Y ≤ 2 * P.Z * P.kappa + √(P.kappa * s))
    (hω : ω ≤ √(P.kappa ^ 3 * (P.Z * P.kappa + Y)))
    (hν : ν ≤ P.nu0 + CC1 * P.K2 * Y + 2 * CC2 * ω) :
    -aMin * s ^ 2 + (8 * P.Z * Y + P.q * P.kappa) * s + (s + 8 * P.Z * Y + P.q * P.kappa) * ν ≤
      P.fPoly (√(√s)) := by
  set u := √(√s) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = √s := Real.sq_sqrt (Real.sqrt_nonneg s)
  have hu4 : u ^ 4 = s := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2, Real.sq_sqrt hs]
  have hu8 : u ^ 8 = s ^ 2 := by rw [show u ^ 8 = (u ^ 4) ^ 2 by ring, hu4]
  set K := P.kappa
  have hYb : Y ≤ P.Ybar u := by
    unfold Params.Ybar; rw [hu2, ← Real.sqrt_mul hK]; exact hY
  have hωb : ω ≤ P.omBar u := by
    unfold Params.omBar
    have h1 : P.Z * K + Y ≤ 3 * P.Z * K + √K * u ^ 2 := by unfold Params.Ybar at hYb; linarith
    have hZK : 0 ≤ P.Z * K := mul_nonneg hZ hK
    have hK3 : √(K ^ 3) = K * √K := by
      rw [show K ^ 3 = (K * √K) ^ 2 by rw [mul_pow, Real.sq_sqrt hK]; ring]
      exact Real.sqrt_sq (mul_nonneg hK (Real.sqrt_nonneg K))
    have hsq : √(√K * u ^ 2) = √(√K) * u := by
      rw [Real.sqrt_mul (Real.sqrt_nonneg K), Real.sqrt_sq hu0]
    calc ω ≤ √(K ^ 3 * (P.Z * K + Y)) := hω
      _ ≤ √(K ^ 3 * (3 * P.Z * K + √K * u ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 (pow_nonneg hK 3))
      _ = √(K ^ 3) * √(3 * P.Z * K + √K * u ^ 2) := Real.sqrt_mul (pow_nonneg hK 3) _
      _ ≤ √(K ^ 3) * (√(3 * P.Z * K) + √(√K * u ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact sqrt_add_le' (by positivity) (mul_nonneg (Real.sqrt_nonneg K) (sq_nonneg u))
      _ = K * √K * (√(3 * P.Z * K) + √(√K) * u) := by rw [hK3, hsq]
  have hνb : ν ≤ P.nuBar u := by
    unfold Params.nuBar
    have := mul_le_mul_of_nonneg_left hYb (mul_nonneg CC1_nonneg hK2)
    have := mul_le_mul_of_nonneg_left hωb (mul_nonneg zero_le_two CC2_nonneg)
    linarith
  have hYbar0 : 0 ≤ P.Ybar u := hY0.trans hYb
  have h1 : 8 * P.Z * Y + P.q * K ≤ 8 * P.Z * P.Ybar u + P.q * K := by
    have := mul_le_mul_of_nonneg_left hYb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hZ); linarith
  have h2 : (s + 8 * P.Z * Y + P.q * K) * ν ≤ (s + 8 * P.Z * P.Ybar u + P.q * K) * P.nuBar u :=
    mul_le_mul (by linarith) hνb hν0 (by have := mul_nonneg hq hK; positivity)
  have h3 := mul_le_mul_of_nonneg_right h1 hs
  unfold Params.fPoly
  rw [hu8, hu4]
  linarith

/-- **Proposition 3, Steps 2–4 at one time** (l.115–131). For `ζ, ζ′, ζ″` with `ζ(±X) = 0`, `0 ≤ ζ ≤ 1`,
`|ζ′| ≤ Z`, `|ζ″| ≤ Z₂`; coefficients `a ∈ [a_min, 1]`, `|c_j| ≤ C_j′`; `|p₁| = |h_xx| ≤ K₂`;
`|h₀‴|, |h₀⁗| ≤ M`, `‖h₀⁽⁵⁾‖ ≤ M`; `‖g₃‖ ≤ κ`: `−∫ (ζ⁴g₃)″ G_xx ≤ C_*/2`. -/
theorem slice_bound (P : Params) {Cs : ℝ} (hX : 0 < P.X) (hZ : 0 ≤ P.Z) (hZ2 : 0 ≤ P.Z2) (hK : 0 ≤ P.kappa)
    (hCs : P.CsBound Cs)
    {ζ ζ1 ζ2 a c1 c2 c3 c4 p1 p2 p3 p4 j3 j4 j5 : ℝ → ℝ}
    (hζ : C1On (-P.X) P.X ζ ζ1) (cζ2 : ContinuousOn ζ2 (Icc (-P.X) P.X))
    (hζa : ζ (-P.X) = 0) (hζb : ζ P.X = 0)
    (hζ0 : ∀ x ∈ Icc (-P.X) P.X, 0 ≤ ζ x) (hζ1 : ∀ x ∈ Icc (-P.X) P.X, ζ x ≤ 1)
    (hZb : ∀ x ∈ Icc (-P.X) P.X, |ζ1 x| ≤ P.Z) (hZ2b : ∀ x ∈ Icc (-P.X) P.X, |ζ2 x| ≤ P.Z2)
    (ca : ContinuousOn a (Icc (-P.X) P.X)) (cc1 : ContinuousOn c1 (Icc (-P.X) P.X))
    (cc2 : ContinuousOn c2 (Icc (-P.X) P.X)) (cc3 : ContinuousOn c3 (Icc (-P.X) P.X))
    (cc4 : ContinuousOn c4 (Icc (-P.X) P.X)) (cp1 : ContinuousOn p1 (Icc (-P.X) P.X))
    (haL : ∀ x ∈ Icc (-P.X) P.X, aMin ≤ a x) (haU : ∀ x ∈ Icc (-P.X) P.X, a x ≤ 1)
    (hc1 : ∀ x ∈ Icc (-P.X) P.X, |c1 x| ≤ CC1) (hc2 : ∀ x ∈ Icc (-P.X) P.X, |c2 x| ≤ CC2)
    (hc3 : ∀ x ∈ Icc (-P.X) P.X, |c3 x| ≤ CC3) (hc4 : ∀ x ∈ Icc (-P.X) P.X, |c4 x| ≤ CC4)
    (hp1 : ∀ x ∈ Icc (-P.X) P.X, |p1 x| ≤ P.K2)
    (hp2 : C1On (-P.X) P.X p2 p3) (hp3 : C1On (-P.X) P.X p3 p4)
    (hj3 : C1On (-P.X) P.X j3 j4) (hj4 : C1On (-P.X) P.X j4 j5)
    (hj3b : ∀ x ∈ Icc (-P.X) P.X, |j3 x| ≤ P.M) (hj4b : ∀ x ∈ Icc (-P.X) P.X, |j4 x| ≤ P.M)
    (hj5b : l2 (-P.X) P.X j5 ≤ P.M)
    (hg3 : l2 (-P.X) P.X (fun x => p2 x - j3 x) ≤ P.kappa) :
    -(∫ x in (-P.X)..P.X,
        (ζ x ^ 4 * (p4 x - j5 x) + 8 * ζ x ^ 3 * ζ1 x * (p3 x - j4 x)
          + (12 * ζ x ^ 2 * ζ1 x ^ 2 + 4 * ζ x ^ 3 * ζ2 x) * (p2 x - j3 x)) *
        (a x * p4 x + c1 x * p1 x * p3 x + c2 x * p2 x ^ 2 + c3 x * p1 x ^ 2 * p2 x + c4 x * p1 x ^ 4))
      ≤ Cs / 2 := by
  have hab : -P.X ≤ P.X := by linarith
  have h0I : (0 : ℝ) ∈ Icc (-P.X) P.X := ⟨by linarith, hX.le⟩
  have hlam : √(P.X - -P.X) = P.lam := by rw [show P.X - -P.X = 2 * P.X by ring]; rfl
  have hM : 0 ≤ P.M := (abs_nonneg _).trans (hj3b 0 h0I)
  have hK2 : 0 ≤ P.K2 := (abs_nonneg _).trans (hp1 0 h0I)
  have hlam0 : 0 ≤ P.lam := Real.sqrt_nonneg _
  have hCC1 := CC1_nonneg
  have hCC2 := CC2_nonneg
  have hCC3 : (0 : ℝ) ≤ CC3 := by unfold CC3; norm_num
  have hCC4 : (0 : ℝ) ≤ CC4 := by unfold CC4; norm_num
  have hq : 0 ≤ P.q := by unfold Params.q; positivity
  -- the functions of the text
  set g3 : ℝ → ℝ := fun x => p2 x - j3 x with hg3e
  set g4 : ℝ → ℝ := fun x => p3 x - j4 x with hg4e
  set g5 : ℝ → ℝ := fun x => p4 x - j5 x with hg5e
  have dg3 : C1On (-P.X) P.X g3 g4 := hp2.sub hj3
  have dg4 : C1On (-P.X) P.X g4 g5 := hp3.sub hj4
  have cζ := hζ.cont; have cζ1 := hζ.cont'
  have cg3 := dg3.cont; have cg4 := dg4.cont; have cg5 := dg4.cont'
  have cp2 := hp2.cont; have cp3 := hp3.cont; have cp4 := hp3.cont'
  have cj3 := hj3.cont; have cj4 := hj4.cont; have cj5 := hj4.cont'
  set Q : ℝ → ℝ := fun x => 12 * ζ x ^ 2 * ζ1 x ^ 2 + 4 * ζ x ^ 3 * ζ2 x with hQe
  set N : ℝ → ℝ := fun x => a x * j5 x + c1 x * p1 x * j4 x + c1 x * p1 x * g4 x + c2 x * p2 x ^ 2
    + c3 x * p1 x ^ 2 * j3 x + c3 x * p1 x ^ 2 * g3 x + c4 x * p1 x ^ 4 with hNe
  have cQ : ContinuousOn Q (Icc (-P.X) P.X) := by rw [hQe]; fun_prop
  have cN : ContinuousOn N (Icc (-P.X) P.X) := by rw [hNe]; fun_prop
  clear_value g3 g4 g5 Q N
  -- pointwise facts
  have hz2 : ∀ x ∈ Icc (-P.X) P.X, |ζ x ^ 2| ≤ 1 := fun x hx => by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hζ0 x hx, hζ1 x hx]
  have hz1 : ∀ x ∈ Icc (-P.X) P.X, |ζ x| ≤ 1 := fun x hx => by
    rw [abs_of_nonneg (hζ0 x hx)]; exact hζ1 x hx
  have ha1 : ∀ x ∈ Icc (-P.X) P.X, |a x| ≤ 1 := fun x hx => by
    rw [abs_of_nonneg (aMin_pos.le.trans (haL x hx))]; exact haU x hx
  have hQ : ∀ x ∈ Icc (-P.X) P.X, |Q x| ≤ P.q * ζ x ^ 2 := by
    intro x hx
    have z0 := hζ0 x hx; have z1 := hζ1 x hx
    have e1 : ζ1 x ^ 2 ≤ P.Z ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hZb x hx) 2
    have e3 : ζ x ^ 3 ≤ ζ x ^ 2 := by
      have := mul_le_mul_of_nonneg_left z1 (sq_nonneg (ζ x)); rw [pow_succ]; linarith
    have e4 : |ζ x ^ 3 * ζ2 x| ≤ ζ x ^ 2 * P.Z2 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg z0 3)]
      exact mul_le_mul e3 (hZ2b x hx) (abs_nonneg _) (sq_nonneg _)
    obtain ⟨e5a, e5b⟩ := abs_le.1 e4
    have e6 : 12 * ζ x ^ 2 * ζ1 x ^ 2 ≤ 12 * ζ x ^ 2 * P.Z ^ 2 :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have e7 : 0 ≤ 12 * ζ x ^ 2 * ζ1 x ^ 2 := by positivity
    have e8 : 0 ≤ ζ x ^ 2 * P.Z ^ 2 := by positivity
    have hqe : P.q * ζ x ^ 2 = 12 * ζ x ^ 2 * P.Z ^ 2 + 4 * (ζ x ^ 2 * P.Z2) := by unfold Params.q; ring
    simp only [hQe]
    rw [abs_le]; constructor <;> linarith only [e5a, e5b, e6, e7, e8, hqe]
  have cs5 : ContinuousOn (fun x => ζ x ^ 2 * g5 x) (Icc (-P.X) P.X) := by fun_prop
  have cY4 : ContinuousOn (fun x => ζ x * g4 x) (Icc (-P.X) P.X) := by fun_prop
  have cνN : ContinuousOn (fun x => ζ x ^ 2 * N x) (Icc (-P.X) P.X) := by fun_prop
  have cω3 : ContinuousOn (fun x => ζ x ^ 2 * g3 x ^ 2) (Icc (-P.X) P.X) := by fun_prop
  -- the norms of the text
  set s := l2 (-P.X) P.X (fun x => ζ x ^ 2 * g5 x) with hs
  set Y := l2 (-P.X) P.X (fun x => ζ x * g4 x) with hY
  set ν := l2 (-P.X) P.X (fun x => ζ x ^ 2 * N x) with hν
  set ω := l2 (-P.X) P.X (fun x => ζ x ^ 2 * g3 x ^ 2) with hω
  set Kg := l2 (-P.X) P.X g3 with hKg
  have hs0 : 0 ≤ s := l2_nonneg _
  have hY0 : 0 ≤ Y := l2_nonneg _
  have hν0 : 0 ≤ ν := l2_nonneg _
  have hKg0 : 0 ≤ Kg := l2_nonneg _
  -- Step 3, (Y): `Y ≤ 2ZK + √(K s)`
  have bY : Y ≤ 2 * P.Z * P.kappa + √(P.kappa * s) := by
    have h := l2_mul_le_ibp hab hζ dg3 dg4 hζa hζb hZb
    have h1 : 2 * P.Z * Kg ≤ 2 * P.Z * P.kappa := mul_le_mul_of_nonneg_left hg3 (by positivity)
    have h2 : √(Kg * s) ≤ √(P.kappa * s) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hg3 hs0)
    exact h.trans (by linarith only [h1, h2])
  -- Step 3, (L4): `ω² ≤ K^{3/2}(Y + ZK)^{1/2}`
  have bω : ω ≤ √(P.kappa ^ 3 * (P.Z * P.kappa + Y)) := by
    have du : C1On (-P.X) P.X (fun x => ζ x * g3 x) (fun x => ζ1 x * g3 x + ζ x * g4 x) := hζ.mul dg3
    have h4 := integral_pow_four_le hab du (by simp [hζa]) (by simp [hζb])
    have hu : l2 (-P.X) P.X (fun x => ζ x * g3 x) ≤ P.kappa :=
      (l2_mul_le hab cζ cg3 hz1).trans hg3
    have hu' : l2 (-P.X) P.X (fun x => ζ1 x * g3 x + ζ x * g4 x) ≤ P.Z * P.kappa + Y := by
      have t1 := l2_add_le hab (by fun_prop : ContinuousOn (fun x => ζ1 x * g3 x) (Icc (-P.X) P.X))
        (by fun_prop : ContinuousOn (fun x => ζ x * g4 x) (Icc (-P.X) P.X))
      have t2 : l2 (-P.X) P.X (fun x => ζ1 x * g3 x) ≤ P.Z * Kg := by
        refine l2_le_of_abs_le (g := g3) hab hZ (by fun_prop) cg3 (fun x hx => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hZb x hx) (abs_nonneg _)
      have t3 : P.Z * Kg ≤ P.Z * P.kappa := mul_le_mul_of_nonneg_left hg3 hZ
      exact (t1 : l2 _ _ (fun x => ζ1 x * g3 x + ζ x * g4 x) ≤ _).trans (by linarith only [t2, t3])
    have e : ω = √(∫ x in (-P.X)..P.X, (ζ x * g3 x) ^ 4) := by
      rw [hω]; unfold l2; congr 1; congr 1; funext x; ring
    rw [e]
    apply Real.sqrt_le_sqrt
    refine h4.trans ?_
    exact mul_le_mul (pow_le_pow_left₀ (l2_nonneg _) hu 3) hu' (l2_nonneg _) (pow_nonneg hK 3)
  have hω0 : 0 ≤ ω := l2_nonneg _
  -- Step 3, the bound for `ν`: seven pieces of `ζ²N`
  have bν : ν ≤ P.nu0 + CC1 * P.K2 * Y + 2 * CC2 * ω := by
    set fA : ℝ → ℝ := fun x => ζ x ^ 2 * (a x * j5 x)
    set fB : ℝ → ℝ := fun x => ζ x ^ 2 * (c1 x * p1 x * j4 x)
    set fC : ℝ → ℝ := fun x => ζ x ^ 2 * (c1 x * p1 x * g4 x)
    set fD : ℝ → ℝ := fun x => ζ x ^ 2 * (c2 x * p2 x ^ 2)
    set fE : ℝ → ℝ := fun x => ζ x ^ 2 * (c3 x * p1 x ^ 2 * j3 x)
    set fF : ℝ → ℝ := fun x => ζ x ^ 2 * (c3 x * p1 x ^ 2 * g3 x)
    set fG : ℝ → ℝ := fun x => ζ x ^ 2 * (c4 x * p1 x ^ 4)
    have cA : ContinuousOn fA (Icc (-P.X) P.X) := by fun_prop
    have cB : ContinuousOn fB (Icc (-P.X) P.X) := by fun_prop
    have cC : ContinuousOn fC (Icc (-P.X) P.X) := by fun_prop
    have cD : ContinuousOn fD (Icc (-P.X) P.X) := by fun_prop
    have cE : ContinuousOn fE (Icc (-P.X) P.X) := by fun_prop
    have cF : ContinuousOn fF (Icc (-P.X) P.X) := by fun_prop
    have cG : ContinuousOn fG (Icc (-P.X) P.X) := by fun_prop
    have esum : (fun x => ζ x ^ 2 * N x) = fA + fB + fC + fD + fE + fF + fG := by
      funext x; simp only [Pi.add_apply, fA, fB, fC, fD, fE, fF, fG, hNe]; ring
    have tri : ν ≤ l2 (-P.X) P.X fA + l2 (-P.X) P.X fB + l2 (-P.X) P.X fC + l2 (-P.X) P.X fD
        + l2 (-P.X) P.X fE + l2 (-P.X) P.X fF + l2 (-P.X) P.X fG := by
      rw [hν, esum]
      have t6 := l2_add_le hab (((((cA.add cB).add cC).add cD).add cE).add cF) cG
      have t5 := l2_add_le hab ((((cA.add cB).add cC).add cD).add cE) cF
      have t4 := l2_add_le hab (((cA.add cB).add cC).add cD) cE
      have t3 := l2_add_le hab ((cA.add cB).add cC) cD
      have t2 := l2_add_le hab (cA.add cB) cC
      have t1 := l2_add_le hab cA cB
      linarith only [t1, t2, t3, t4, t5, t6]
    -- piece by piece (Step 3 of the text)
    have lA : l2 (-P.X) P.X fA ≤ P.M := by
      refine (l2_le_of_abs_le hab zero_le_one cA cj5 fun x hx => ?_).trans (by linarith only [hj5b])
      have := am2 (hz2 x hx) (am2 (ha1 x hx) (le_refl |j5 x|)); simpa [fA] using this
    have lB : l2 (-P.X) P.X fB ≤ CC1 * P.K2 * P.M * P.lam := by
      refine (l2_le_const (C := CC1 * P.K2 * P.M) hab (by positivity) cB fun x hx => ?_).trans_eq (by rw [hlam])
      have := am2 (hz2 x hx) (am2 (am2 (hc1 x hx) (hp1 x hx)) (hj4b x hx)); simpa [fB] using this
    have lC : l2 (-P.X) P.X fC ≤ CC1 * P.K2 * Y := by
      refine l2_le_of_abs_le (g := fun x => ζ x * g4 x) hab (by positivity) cC cY4 fun x hx => ?_
      have := am2 (am2 (hz1 x hx) (am2 (hc1 x hx) (hp1 x hx))) (le_refl |ζ x * g4 x|)
      calc |fC x| = |ζ x * (c1 x * p1 x) * (ζ x * g4 x)| := by simp only [fC]; ring_nf
        _ ≤ 1 * (CC1 * P.K2) * |ζ x * g4 x| := this
        _ = CC1 * P.K2 * |ζ x * g4 x| := by ring
    have lD : l2 (-P.X) P.X fD ≤ CC2 * (2 * (P.M ^ 2 * P.lam) + 2 * ω) := by
      have cJ : ContinuousOn (fun x => 2 * (ζ x ^ 2 * j3 x ^ 2)) (Icc (-P.X) P.X) := by fun_prop
      have cW : ContinuousOn (fun x => 2 * (ζ x ^ 2 * g3 x ^ 2)) (Icc (-P.X) P.X) := by fun_prop
      have d1 : l2 (-P.X) P.X fD ≤ CC2 * l2 (-P.X) P.X
          ((fun x => 2 * (ζ x ^ 2 * j3 x ^ 2)) + (fun x => 2 * (ζ x ^ 2 * g3 x ^ 2))) := by
        refine l2_le_of_abs_le hab hCC2 cD (cJ.add cW) fun x hx => ?_
        have z := sq_nonneg (ζ x)
        have hpj : p2 x ^ 2 ≤ 2 * j3 x ^ 2 + 2 * g3 x ^ 2 := by
          simp only [hg3e]; nlinarith [sq_nonneg (p2 x - 2 * j3 x)]
        have h2 := hc2 x hx
        simp only [fD, Pi.add_apply]
        rw [abs_of_nonneg (by positivity : 0 ≤ 2 * (ζ x ^ 2 * j3 x ^ 2) + 2 * (ζ x ^ 2 * g3 x ^ 2)),
          abs_mul, abs_of_nonneg z, abs_mul, abs_of_nonneg (sq_nonneg (p2 x))]
        calc ζ x ^ 2 * (|c2 x| * p2 x ^ 2) ≤ ζ x ^ 2 * (CC2 * (2 * j3 x ^ 2 + 2 * g3 x ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ z
              exact mul_le_mul h2 hpj (sq_nonneg _) hCC2
          _ = CC2 * (2 * (ζ x ^ 2 * j3 x ^ 2) + 2 * (ζ x ^ 2 * g3 x ^ 2)) := by ring
      have d2 := l2_add_le hab cJ cW
      have d3 : l2 (-P.X) P.X (fun x => 2 * (ζ x ^ 2 * j3 x ^ 2)) ≤ 2 * P.M ^ 2 * P.lam := by
        refine (l2_le_const (C := 2 * P.M ^ 2) hab (by positivity) cJ fun x hx => ?_).trans_eq (by rw [hlam])
        have := am2 (le_refl |(2 : ℝ)|) (am2 (hz2 x hx) (apow 2 (hj3b x hx)))
        rw [abs_two] at this; linarith only [this]
      have d4 : l2 (-P.X) P.X (fun x => 2 * (ζ x ^ 2 * g3 x ^ 2)) ≤ 2 * ω :=
        l2_le_of_abs_le (g := fun x => ζ x ^ 2 * g3 x ^ 2) hab zero_le_two cW cω3 fun x _ => by
          rw [abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left (d2.trans (add_le_add d3 d4)) hCC2
      linarith only [d1, this]
    have lE : l2 (-P.X) P.X fE ≤ CC3 * P.K2 ^ 2 * P.M * P.lam := by
      refine (l2_le_const (C := CC3 * P.K2 ^ 2 * P.M) hab (by positivity) cE fun x hx => ?_).trans_eq (by rw [hlam])
      have := am2 (hz2 x hx) (am2 (am2 (hc3 x hx) (apow 2 (hp1 x hx))) (hj3b x hx)); simpa [fE] using this
    have lF : l2 (-P.X) P.X fF ≤ CC3 * P.K2 ^ 2 * P.kappa := by
      refine (l2_le_of_abs_le (C := CC3 * P.K2 ^ 2) hab (by positivity) cF cg3 fun x hx => ?_).trans
        (mul_le_mul_of_nonneg_left hg3 (by positivity))
      have := am2 (am2 (hz2 x hx) (am2 (hc3 x hx) (apow 2 (hp1 x hx)))) (le_refl |g3 x|)
      calc |fF x| = |ζ x ^ 2 * (c3 x * p1 x ^ 2) * g3 x| := by simp only [fF]; ring_nf
        _ ≤ 1 * (CC3 * P.K2 ^ 2) * |g3 x| := this
        _ = CC3 * P.K2 ^ 2 * |g3 x| := by ring
    have lG : l2 (-P.X) P.X fG ≤ CC4 * P.K2 ^ 4 * P.lam := by
      refine (l2_le_const (C := CC4 * P.K2 ^ 4) hab (by positivity) cG fun x hx => ?_).trans_eq (by rw [hlam])
      have := am2 (hz2 x hx) (am2 (hc4 x hx) (apow 4 (hp1 x hx))); simpa [fG] using this
    have hnu0 : P.nu0 = P.M + CC1 * P.K2 * (P.lam * P.M) + 2 * CC2 * P.lam * P.M ^ 2
        + CC3 * P.K2 ^ 2 * (P.lam * P.M + P.kappa) + P.lam * CC4 * P.K2 ^ 4 := rfl
    rw [hnu0]
    linarith only [tri, lA, lB, lC, lD, lE, lF, lG]
  -- Step 2: the six terms
  set F1 : ℝ → ℝ := fun x => a x * (ζ x ^ 2 * g5 x) ^ 2 with hF1
  set F2 : ℝ → ℝ := fun x => (ζ x ^ 2 * g5 x) * (ζ x ^ 2 * N x) with hF2
  set F3 : ℝ → ℝ := fun x => 8 * ζ1 x * a x * ((ζ x * g4 x) * (ζ x ^ 2 * g5 x)) with hF3
  set F4 : ℝ → ℝ := fun x => 8 * ζ1 x * ((ζ x * g4 x) * (ζ x ^ 2 * N x)) with hF4
  set F5 : ℝ → ℝ := fun x => Q x * a x * (g3 x * g5 x) with hF5
  set F6 : ℝ → ℝ := fun x => Q x * (g3 x * N x) with hF6
  have c1' : ContinuousOn F1 (Icc (-P.X) P.X) := by rw [hF1]; fun_prop
  have c2' : ContinuousOn F2 (Icc (-P.X) P.X) := by rw [hF2]; fun_prop
  have c3' : ContinuousOn F3 (Icc (-P.X) P.X) := by rw [hF3]; fun_prop
  have c4' : ContinuousOn F4 (Icc (-P.X) P.X) := by rw [hF4]; fun_prop
  have c5' : ContinuousOn F5 (Icc (-P.X) P.X) := by rw [hF5]; fun_prop
  have c6' : ContinuousOn F6 (Icc (-P.X) P.X) := by rw [hF6]; fun_prop
  clear_value F1 F2 F3 F4 F5 F6
  have hc2 : ContinuousOn (fun x => F1 x + F2 x) (Icc (-P.X) P.X) := c1'.add c2'
  have hc3 : ContinuousOn (fun x => F1 x + F2 x + F3 x) (Icc (-P.X) P.X) := hc2.add c3'
  have hc4 : ContinuousOn (fun x => F1 x + F2 x + F3 x + F4 x) (Icc (-P.X) P.X) := hc3.add c4'
  have hc5 : ContinuousOn (fun x => F1 x + F2 x + F3 x + F4 x + F5 x) (Icc (-P.X) P.X) := hc4.add c5'
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (-P.X) P.X) → IntervalIntegrable f volume (-P.X) P.X :=
    fun hf => hf.intervalIntegrable_of_Icc hab
  have hsplit : (∫ x in (-P.X)..P.X,
        (ζ x ^ 4 * (p4 x - j5 x) + 8 * ζ x ^ 3 * ζ1 x * (p3 x - j4 x)
          + (12 * ζ x ^ 2 * ζ1 x ^ 2 + 4 * ζ x ^ 3 * ζ2 x) * (p2 x - j3 x)) *
        (a x * p4 x + c1 x * p1 x * p3 x + c2 x * p2 x ^ 2 + c3 x * p1 x ^ 2 * p2 x + c4 x * p1 x ^ 4)) =
      (∫ x in (-P.X)..P.X, F1 x) + (∫ x in (-P.X)..P.X, F2 x) + (∫ x in (-P.X)..P.X, F3 x)
        + (∫ x in (-P.X)..P.X, F4 x) + (∫ x in (-P.X)..P.X, F5 x) + (∫ x in (-P.X)..P.X, F6 x) := by
    rw [intervalIntegral.integral_congr (g := fun x => F1 x + F2 x + F3 x + F4 x + F5 x + F6 x) (fun x _ => by
        simp only [hF1, hF2, hF3, hF4, hF5, hF6, hQe, hNe, hg3e, hg4e, hg5e]; ring)]
    rw [intervalIntegral.integral_add (ii hc5) (ii c6'), intervalIntegral.integral_add (ii hc4) (ii c5'),
      intervalIntegral.integral_add (ii hc3) (ii c4'), intervalIntegral.integral_add (ii hc2) (ii c3'),
      intervalIntegral.integral_add (ii c1') (ii c2')]
  -- the bounds of Step 2
  have b1 : aMin * s ^ 2 ≤ ∫ x in (-P.X)..P.X, F1 x := by
    rw [hF1]; exact integral_mul_sq_ge (f := fun x => ζ x ^ 2 * g5 x) hab ca cs5 haL
  have b2 : |∫ x in (-P.X)..P.X, F2 x| ≤ 1 * (s * ν) :=
    abs_integral_le_of_abs_le (f := fun x => ζ x ^ 2 * g5 x) (g := fun x => ζ x ^ 2 * N x)
      hab zero_le_one c2' cs5 cνN fun x _ => by rw [hF2, one_mul]
  have b3 : |∫ x in (-P.X)..P.X, F3 x| ≤ (8 * P.Z) * (Y * s) :=
    abs_integral_le_of_abs_le (f := fun x => ζ x * g4 x) (g := fun x => ζ x ^ 2 * g5 x)
      hab (by positivity) c3' cY4 cs5 fun x hx => by
      have := am2 (am2 (le_refl |(8 : ℝ)|) (hZb x hx)) (ha1 x hx)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)] at this
      rw [hF3, abs_mul]
      have := mul_le_mul_of_nonneg_right this (abs_nonneg ((ζ x * g4 x) * (ζ x ^ 2 * g5 x)))
      exact this.trans_eq (by ring)
  have b4 : |∫ x in (-P.X)..P.X, F4 x| ≤ (8 * P.Z) * (Y * ν) :=
    abs_integral_le_of_abs_le (f := fun x => ζ x * g4 x) (g := fun x => ζ x ^ 2 * N x)
      hab (by positivity) c4' cY4 cνN fun x hx => by
      have := am2 (le_refl |(8 : ℝ)|) (hZb x hx)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)] at this
      rw [hF4, abs_mul]
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have b5 : |∫ x in (-P.X)..P.X, F5 x| ≤ P.q * (Kg * s) :=
    abs_integral_le_of_abs_le (f := g3) (g := fun x => ζ x ^ 2 * g5 x) hab hq c5' cg3 cs5 fun x hx => by
      have h1 := am2 (hQ x hx) (ha1 x hx)
      rw [hF5, abs_mul, show g3 x * (ζ x ^ 2 * g5 x) = ζ x ^ 2 * (g3 x * g5 x) by ring, abs_mul (ζ x ^ 2),
        abs_of_nonneg (sq_nonneg (ζ x))]
      have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (g3 x * g5 x))
      exact this.trans_eq (by ring)
  have b6 : |∫ x in (-P.X)..P.X, F6 x| ≤ P.q * (Kg * ν) :=
    abs_integral_le_of_abs_le (f := g3) (g := fun x => ζ x ^ 2 * N x) hab hq c6' cg3 cνN fun x hx => by
      rw [hF6, abs_mul, show g3 x * (ζ x ^ 2 * N x) = ζ x ^ 2 * (g3 x * N x) by ring, abs_mul (ζ x ^ 2),
        abs_of_nonneg (sq_nonneg (ζ x))]
      have := mul_le_mul_of_nonneg_right (hQ x hx) (abs_nonneg (g3 x * N x))
      exact this.trans_eq (by ring)
  -- Step 4
  have hKs : Kg * s ≤ P.kappa * s := mul_le_mul_of_nonneg_right hg3 hs0
  have hKν : Kg * ν ≤ P.kappa * ν := mul_le_mul_of_nonneg_right hg3 hν0
  have alg := e3_algebra P hZ hq hK hK2 hs0 hY0 hν0 bY bω bν
  have hf := hCs (√(√s)) (Real.sqrt_nonneg _)
  rw [hsplit]
  have n2 := neg_abs_le (∫ x in (-P.X)..P.X, F2 x)
  have n3 := neg_abs_le (∫ x in (-P.X)..P.X, F3 x)
  have n4 := neg_abs_le (∫ x in (-P.X)..P.X, F4 x)
  have n5 := neg_abs_le (∫ x in (-P.X)..P.X, F5 x)
  have n6 := neg_abs_le (∫ x in (-P.X)..P.X, F6 x)
  have m1 := mul_le_mul_of_nonneg_left hKs hq
  have m2 := mul_le_mul_of_nonneg_left hKν hq
  linarith only [b1, b2, b3, b4, b5, b6, n2, n3, n4, n5, n6, m1, m2, alg, hf]

end CWFlow.Hairclip.LemmaO
