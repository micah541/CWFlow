import CWFlow.Hairclip.LemmaO.E3Slice
import CWFlow.Hairclip.LemmaO.E3Ibp
import CWFlow.Hairclip.LemmaO.CutoffEnergy
import CWFlow.Hairclip.LemmaO.Partials
import CWFlow.Hairclip.LemmaO.OStatement

/-!
# Lemma O, level 3 (WP-3): proof of `E3_statement`

Proposition 3 of `writeup/lemmaO/lemmaO.tex` (l.105–133) on the cylinder `[-X, X]` of `lemmaO_v2.tex`:
`E₃(t) = ∫ ζ_E⁴ g_xxx² ≤ C_* t`.

* Step 1 (l.115): `∂ₜ g₃ = ∂ₓ³ ∂ₜ h = −∂ₓ⁴ G` (`pdt_pdx_iterate`, WP-2's `Partials.lean`), and two integrations by
  parts (`integral_ibp2`) give `½E₃′ = −∫ (ζ⁴g₃)″ G_xx`; `G_xx` is identified with the (Gxx) expression of
  Lemma 1 (`Coef.lean`).
* Steps 2–4 (l.117–131): `slice_bound` (`E3Slice.lean`) gives `−∫ (ζ⁴g₃)″ G_xx ≤ C_*/2`.
* `E₃(0) = 0` and `cutoffEnergy_le` (WP-2's `CutoffEnergy.lean`) give `E₃(t) ≤ C_* t`.
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.LemmaO

/-- `∂ₜ` commutes with `∂ₓᵏ` on the closed rectangle. -/
theorem pdt_pdx_iterate {t₁ a b : ℝ} {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u (rect t₁ a b)) (ht : 0 < t₁)
    (hab : a < b) (k : ℕ) :
    ∀ q ∈ rect t₁ a b, pdt t₁ a b ((pdx t₁ a b)^[k] u) q = (pdx t₁ a b)^[k] (pdt t₁ a b u) q := by
  induction k with
  | zero => intro q _; rfl
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      pdt_pdx (contDiffOn_pdx_iterate hu ht hab k) ht hab hq]
    exact pdx_congr (fun p hp => ih p hp) hq

/-- **Proposition 3** (l.106–113): `E₃(t) = ∫ ζ_E⁴ (h_xxx − h₀‴)² ≤ C_* t` for every `C_* ≥ 2 max f`. -/
theorem E3_holds : E3_statement := by
  intro P t₁ Cs h hO hCs t ht
  obtain ⟨⟨hX1, hw, hwX, hK3⟩, hcdf, hA, hI⟩ := hO
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with h0 | ht1
  · have : t = 0 := by linarith [ht.1, ht.2]
    subst this; simp
  -- notation
  have hX : 0 < P.X := by linarith
  have hab : -P.X < P.X := by linarith
  have habl : -P.X ≤ P.X := hab.le
  have hwE : 0 < wE P.X P.w := by unfold wE; linarith
  have hρ : 0 < 1 + 2 * P.w := by linarith
  have hu : ContDiffOn ℝ ∞ h (rect t₁ (-P.X) P.X) := hcdf.smooth
  have h0t : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht1.le⟩
  have h0X : (0 : ℝ) ∈ Icc (-P.X) P.X := ⟨by linarith, hX.le⟩
  set D : ℕ → ℝ × ℝ → ℝ := fun k => (pdx t₁ (-P.X) P.X)^[k] h with hDe
  have hD : ∀ k, ContDiffOn ℝ ∞ (D k) (rect t₁ (-P.X) P.X) := contDiffOn_pdx_iterate hu ht1 hab
  have hdx : ∀ k (s x : ℝ), s ∈ Icc 0 t₁ → x ∈ Icc (-P.X) P.X → dx P.X h k s x = D k (s, x) :=
    fun k s x hs hx => iteratedDerivWithin_eq_pdx_iterate hu ht1 hab hs k x hx
  have hsl : ∀ s ∈ Icc 0 t₁, ContDiffOn ℝ ∞ (fun y => h (s, y)) (Icc (-P.X) P.X) := fun s hs =>
    hu.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hs, hy⟩)
  have hsD : ∀ k, ∀ s ∈ Icc 0 t₁, ContDiffOn ℝ ∞ (dx P.X h k s) (Icc (-P.X) P.X) := fun k s hs =>
    ((hD k).comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hs, hy⟩)).congr
      fun y hy => hdx k s y hs hy
  have chain : ∀ k, ∀ s ∈ Icc 0 t₁, C1On (-P.X) P.X (dx P.X h k s) (dx P.X h (k + 1) s) :=
    fun k s hs => c1On_iteratedDerivWithin hab (hsl s hs) k
  have hdxd : ∀ k, ∀ s ∈ Icc 0 t₁, ∀ y ∈ Icc (-P.X) P.X,
      HasDerivWithinAt (dx P.X h k s) (dx P.X h (k + 1) s y) (Icc (-P.X) P.X) y :=
    fun k s hs y hy => hasDerivWithinAt_iteratedDerivWithin hab (hsl s hs) k hy
  -- the cutoff
  set ζ : ℝ → ℝ := zetaE P.X P.w with hζe
  set ζ1 : ℝ → ℝ := cutoff1 (1 + 2 * P.w) (wE P.X P.w) with hζ1e
  set ζ2 : ℝ → ℝ := cutoff2 (1 + 2 * P.w) (wE P.X P.w) with hζ2e
  have dζ : C1On (-P.X) P.X ζ ζ1 := c1On_cutoff hρ hwE
  have dζ1 : C1On (-P.X) P.X ζ1 ζ2 := c1On_cutoff1 hρ hwE
  have hζa : ζ (-P.X) = 0 := zetaE_eq_zero hwX (by rw [abs_neg, abs_of_pos hX])
  have hζb : ζ P.X = 0 := zetaE_eq_zero hwX (by rw [abs_of_pos hX])
  -- constants
  have hM : 0 ≤ P.M := (abs_nonneg _).trans (hI.jets 1 le_rfl (by norm_num) 0 h0X)
  have hZ : 0 ≤ P.Z := by unfold Params.Z S1; positivity
  have hZ2 : 0 ≤ P.Z2 := by unfold Params.Z2 S2; positivity
  have hK : 0 ≤ P.kappa := by
    unfold Params.kappa; have := Real.sqrt_nonneg (2 * P.X)
    exact add_nonneg hK3 (le_min (mul_nonneg this hM) hK3)
  -- `u = g₃` and `v = ∂ₜ g₃` as functions on the rectangle
  set u : ℝ × ℝ → ℝ := fun q => D 3 q - D 3 (0, q.2) with hue
  set v : ℝ × ℝ → ℝ := pdt t₁ (-P.X) P.X (D 3) with hve
  have cu : ContinuousOn u (Icc 0 t₁ ×ˢ Icc (-P.X) P.X) := by
    show ContinuousOn (fun q => D 3 q - D 3 (0, q.2)) _
    exact (hD 3).continuousOn.sub ((hD 3).continuousOn.comp (f := fun q : ℝ × ℝ => ((0 : ℝ), q.2))
      (by fun_prop) fun q hq => ⟨h0t, hq.2⟩)
  have cv : ContinuousOn v (Icc 0 t₁ ×ˢ Icc (-P.X) P.X) := (contDiffOn_pdt (hD 3) ht1 hab).continuousOn
  have hdu : ∀ s ∈ Ioo 0 t₁, ∀ x ∈ Icc (-P.X) P.X, HasDerivAt (fun r => u (r, x)) (v (s, x)) s :=
    fun s hs x hx => by
      show HasDerivAt (fun r => D 3 (r, x) - D 3 (0, x)) (pdt t₁ (-P.X) P.X (D 3) (s, x)) s
      exact (hasDerivAt_pdt (hD 3) hs hx).sub_const (D 3 (0, x))
  have cφ : ContinuousOn (fun x => ζ x ^ 4) (Icc (-P.X) P.X) := (dζ.cont).pow 4
  -- Step 1 + Steps 2–4 at each interior time
  have hL : ∀ s ∈ Ioo 0 t₁, ∫ x in (-P.X)..P.X, ζ x ^ 4 * (2 * u (s, x) * v (s, x)) ≤ Cs := by
    intro s hs
    have hsI : s ∈ Icc 0 t₁ := ⟨hs.1.le, hs.2.le⟩
    -- `G = G(h)(s, ·)` and its derivatives within `[-X, X]`
    set Gs : ℝ → ℝ := fun y => Gop P.X h s y with hGse
    have hGs : ContDiffOn ℝ ∞ Gs (Icc (-P.X) P.X) := by
      have h1 := hsD 1 s hsI; have h2 := hsD 2 s hsI; have h3 := hsD 3 s hsI
      exact ((contDiff_coefA.comp_contDiffOn h1).mul h3).add ((contDiff_coefB.comp_contDiffOn h1).mul (h2.pow 2))
    set G : ℕ → ℝ → ℝ := fun k => iteratedDerivWithin k Gs (Icc (-P.X) P.X) with hGe
    -- (Gx) and (Gxx) of Lemma 1
    have hG1 : ∀ y ∈ Icc (-P.X) P.X, G 1 y = coefA (dx P.X h 1 s y) * dx P.X h 4 s y
        + coefC2 (dx P.X h 1 s y) * dx P.X h 2 s y * dx P.X h 3 s y
        + coefB1 (dx P.X h 1 s y) * dx P.X h 2 s y ^ 3 := by
      intro y hy
      simp only [hGe, iteratedDerivWithin_one]
      exact (hasDerivWithinAt_G (hdxd 1 s hsI y hy) (hdxd 2 s hsI y hy) (hdxd 3 s hsI y hy)).derivWithin
        (uniqueDiffOn_Icc hab y hy)
    have hG2 : ∀ y ∈ Icc (-P.X) P.X, G 2 y = coefA (dx P.X h 1 s y) * dx P.X h 5 s y
        + coefC1 (dx P.X h 1 s y) * dx P.X h 2 s y * dx P.X h 4 s y + coefC2 (dx P.X h 1 s y) * dx P.X h 3 s y ^ 2
        + coefC3 (dx P.X h 1 s y) * dx P.X h 2 s y ^ 2 * dx P.X h 3 s y
        + coefC4 (dx P.X h 1 s y) * dx P.X h 2 s y ^ 4 := by
      intro y hy
      have e : G 2 y = derivWithin (G 1) (Icc (-P.X) P.X) y := by
        simp only [hGe]
        show iteratedDerivWithin (1 + 1) Gs (Icc (-P.X) P.X) y = _
        rw [iteratedDerivWithin_succ]
      rw [e, derivWithin_congr (fun z hz => hG1 z hz) (hG1 y hy)]
      exact (hasDerivWithinAt_Gx (hdxd 1 s hsI y hy) (hdxd 2 s hsI y hy) (hdxd 3 s hsI y hy)
        (hdxd 4 s hsI y hy)).derivWithin (uniqueDiffOn_Icc hab y hy)
    -- `v = ∂ₓ³ ∂ₜ h = −∂ₓ⁴ G`
    have hv : ∀ x ∈ Icc (-P.X) P.X, v (s, x) = -G 4 x := by
      intro x hx
      have hq : (s, x) ∈ rect t₁ (-P.X) P.X := ⟨hsI, hx⟩
      have hut := contDiffOn_pdt hu ht1 hab
      have e1 : v (s, x) = iteratedDerivWithin 3 (fun y => pdt t₁ (-P.X) P.X h (s, y)) (Icc (-P.X) P.X) x := by
        rw [hve]; simp only [hDe]
        rw [pdt_pdx_iterate hu ht1 hab 3 _ hq]
        exact (iteratedDerivWithin_eq_pdx_iterate hut ht1 hab hsI 3 x hx).symm
      have e2 : Set.EqOn (fun y => pdt t₁ (-P.X) P.X h (s, y)) (-(derivWithin Gs (Icc (-P.X) P.X)))
          (Icc (-P.X) P.X) := by
        intro y hy
        show pdt t₁ (-P.X) P.X h (s, y) = -(derivWithin Gs (Icc (-P.X) P.X) y)
        rw [← derivWithin_eq_pdt hu ht1 ⟨hsI, hy⟩]
        exact hcdf.eqn s hsI y hy
      rw [e1, iteratedDerivWithin_congr e2 hx, iteratedDerivWithin_neg, ← iteratedDerivWithin_succ']
    -- the test function `φ = ζ⁴ g₃` and its derivatives
    set g3 : ℝ → ℝ := fun x => dx P.X h 3 s x - dx P.X h 3 0 x with hg3e
    set g4 : ℝ → ℝ := fun x => dx P.X h 4 s x - dx P.X h 4 0 x with hg4e
    set g5 : ℝ → ℝ := fun x => dx P.X h 5 s x - dx P.X h 5 0 x with hg5e
    have dg3 : C1On (-P.X) P.X g3 g4 := (chain 3 s hsI).sub (chain 3 0 h0t)
    have dg4 : C1On (-P.X) P.X g4 g5 := (chain 4 s hsI).sub (chain 4 0 h0t)
    have dφ : C1On (-P.X) P.X (fun x => ζ x ^ 4 * g3 x) (fun x => 4 * ζ x ^ 3 * ζ1 x * g3 x + ζ x ^ 4 * g4 x) :=
      { cont := (dζ.cont.pow 4).mul dg3.cont
        hasDeriv := fun x hx =>
          (((dζ.hasDeriv x hx).pow 4).mul (dg3.hasDeriv x hx)).congr_deriv
            (by simp only [Pi.pow_apply]; push_cast; ring)
        cont' := by have := dζ.cont; have := dζ.cont'; have := dg3.cont; have := dg3.cont'; fun_prop }
    have dφ1 : C1On (-P.X) P.X (fun x => 4 * ζ x ^ 3 * ζ1 x * g3 x + ζ x ^ 4 * g4 x)
        (fun x => ζ x ^ 4 * g5 x + 8 * ζ x ^ 3 * ζ1 x * g4 x
          + (12 * ζ x ^ 2 * ζ1 x ^ 2 + 4 * ζ x ^ 3 * ζ2 x) * g3 x) :=
      { cont := by have := dζ.cont; have := dζ.cont'; have := dg3.cont; have := dg3.cont'; fun_prop
        hasDeriv := fun x hx => by
          have h1 := dζ.hasDeriv x hx; have h2 := dζ1.hasDeriv x hx
          have h3 := dg3.hasDeriv x hx; have h4 := dg4.hasDeriv x hx
          exact ((((h1.pow 3).const_mul 4).mul h2).mul h3 |>.add ((h1.pow 4).mul h4)).congr_deriv
            (by simp only [Pi.pow_apply, Pi.mul_apply]; push_cast; ring)
        cont' := by
          have := dζ.cont; have := dζ.cont'; have := dζ1.cont'; have := dg3.cont; have := dg4.cont
          have := dg4.cont'; fun_prop }
    have hGc : ∀ k, C1On (-P.X) P.X (G k) (G (k + 1)) := fun k => c1On_iteratedDerivWithin hab hGs k
    have hG23 : C1On (-P.X) P.X (G 2) (G 3) := hGc 2
    have hG34 : C1On (-P.X) P.X (G 3) (G 4) := hGc 3
    have ibp := integral_ibp2 habl dφ dφ1 hG23 hG34 (by simp [hζa]) (by simp [hζb])
      (by simp [hζa]) (by simp [hζb])
    -- rewrite the energy derivative
    have e1 : ∫ x in (-P.X)..P.X, ζ x ^ 4 * (2 * u (s, x) * v (s, x)) =
        -2 * ∫ x in (-P.X)..P.X, ζ x ^ 4 * g3 x * G 4 x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le habl] at hx
      simp only [hue, hg3e]
      rw [hv x hx, hdx 3 s x hsI hx, hdx 3 0 x h0t hx]; ring
    have e2 : ∫ x in (-P.X)..P.X, (ζ x ^ 4 * g5 x + 8 * ζ x ^ 3 * ζ1 x * g4 x
          + (12 * ζ x ^ 2 * ζ1 x ^ 2 + 4 * ζ x ^ 3 * ζ2 x) * g3 x) * G 2 x =
        ∫ x in (-P.X)..P.X, (ζ x ^ 4 * (dx P.X h 5 s x - dx P.X h 5 0 x)
          + 8 * ζ x ^ 3 * ζ1 x * (dx P.X h 4 s x - dx P.X h 4 0 x)
          + (12 * ζ x ^ 2 * ζ1 x ^ 2 + 4 * ζ x ^ 3 * ζ2 x) * (dx P.X h 3 s x - dx P.X h 3 0 x)) *
          (coefA (dx P.X h 1 s x) * dx P.X h 5 s x
            + coefC1 (dx P.X h 1 s x) * dx P.X h 2 s x * dx P.X h 4 s x
            + coefC2 (dx P.X h 1 s x) * dx P.X h 3 s x ^ 2
            + coefC3 (dx P.X h 1 s x) * dx P.X h 2 s x ^ 2 * dx P.X h 3 s x
            + coefC4 (dx P.X h 1 s x) * dx P.X h 2 s x ^ 4) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le habl] at hx
      simp only [hg3e, hg4e, hg5e]
      rw [hG2 x hx]
    -- Steps 2–4
    have hsl1 : ∀ x ∈ Icc (-P.X) P.X, |dx P.X h 1 s x| ≤ 1 / 4 := hA.slope s hsI
    have c1s := (chain 1 s hsI).cont
    have hκ : l2 (-P.X) P.X (fun x => dx P.X h 3 s x - dx P.X h 3 0 x) ≤ P.kappa := by
      have c3s := (chain 3 s hsI).cont; have c30 := (chain 3 0 h0t).cont
      have c30n : ContinuousOn (fun x => -dx P.X h 3 0 x) (Icc (-P.X) P.X) := c30.neg
      have t1 := l2_add_le habl c3s c30n
      have t2 : l2 (-P.X) P.X (dx P.X h 3 s) ≤ P.K3 := by
        unfold l2; exact (Real.sqrt_le_sqrt (hA.l2 s hsI)).trans_eq (Real.sqrt_sq hK3)
      have t3 : l2 (-P.X) P.X (fun x => -dx P.X h 3 0 x) ≤ l2 (-P.X) P.X (dx P.X h 3 0) :=
        l2_le_l2 habl c30n c30 fun x _ => by simp
      have t4 : l2 (-P.X) P.X (dx P.X h 3 0) ≤ P.K3 := by
        unfold l2; exact (Real.sqrt_le_sqrt (hA.l2 0 h0t)).trans_eq (Real.sqrt_sq hK3)
      have t5 : l2 (-P.X) P.X (dx P.X h 3 0) ≤ P.M * P.lam := by
        refine (l2_le_const habl hM c30 fun x hx => hI.jets 3 (by norm_num) (by norm_num) x hx).trans_eq ?_
        rw [show P.X - -P.X = 2 * P.X by ring]; rfl
      have t6 : l2 (-P.X) P.X (dx P.X h 3 0) ≤ min (P.lam * P.M) P.K3 :=
        le_min (by linarith only [t5, mul_comm P.M P.lam]) t4
      have e : (fun x => dx P.X h 3 s x - dx P.X h 3 0 x) = dx P.X h 3 s + fun x => -dx P.X h 3 0 x := by
        funext x; simp [sub_eq_add_neg]
      rw [e]; unfold Params.kappa
      linarith only [t1, t2, t3, t6]
    have hj5 : l2 (-P.X) P.X (dx P.X h 5 0) ≤ P.M := by
      unfold l2; exact (Real.sqrt_le_sqrt hI.fifth).trans_eq (Real.sqrt_sq hM)
    have ch2s : C1On (-P.X) P.X (dx P.X h 2 s) (dx P.X h 3 s) := chain 2 s hsI
    have ch3s : C1On (-P.X) P.X (dx P.X h 3 s) (dx P.X h 4 s) := chain 3 s hsI
    have ch4s : C1On (-P.X) P.X (dx P.X h 4 s) (dx P.X h 5 s) := chain 4 s hsI
    have ch30 : C1On (-P.X) P.X (dx P.X h 3 0) (dx P.X h 4 0) := chain 3 0 h0t
    have ch40 : C1On (-P.X) P.X (dx P.X h 4 0) (dx P.X h 5 0) := chain 4 0 h0t
    have hsb := slice_bound P hX hZ hZ2 hK hCs (ζ := ζ) (ζ1 := ζ1) (ζ2 := ζ2)
      (a := fun x => coefA (dx P.X h 1 s x)) (c1 := fun x => coefC1 (dx P.X h 1 s x))
      (c2 := fun x => coefC2 (dx P.X h 1 s x)) (c3 := fun x => coefC3 (dx P.X h 1 s x))
      (c4 := fun x => coefC4 (dx P.X h 1 s x))
      dζ dζ1.cont' hζa hζb (fun x _ => cutoff_nonneg x) (fun x _ => cutoff_le_one x)
      (fun x _ => abs_cutoff1_le hwE x) (fun x _ => abs_cutoff2_le hwE x)
      (continuous_coefA.comp_continuousOn c1s) (continuous_coefC1.comp_continuousOn c1s)
      (continuous_coefC2.comp_continuousOn c1s) (continuous_coefC3.comp_continuousOn c1s)
      (continuous_coefC4.comp_continuousOn c1s) ch2s.cont
      (fun x hx => aMin_le_coefA (hsl1 x hx)) (fun x _ => coefA_le_one)
      (fun x hx => abs_coefC1_le (hsl1 x hx)) (fun x hx => abs_coefC2_le (hsl1 x hx))
      (fun x hx => abs_coefC3_le (hsl1 x hx)) (fun x hx => abs_coefC4_le (hsl1 x hx))
      (hA.curv s hsI) ch3s ch4s ch30 ch40
      (fun x hx => hI.jets 3 (by norm_num) (by norm_num) x hx)
      (fun x hx => hI.jets 4 (by norm_num) (by norm_num) x hx) hj5 hκ
    rw [e1, ibp, e2]
    linarith only [hsb]
  -- conclusion from WP-2's `cutoffEnergy_le`
  have key := cutoffEnergy_le habl cφ cu cv hdu hL t ht
  have e0 : ∫ x in (-P.X)..P.X, ζ x ^ 4 * u (0, x) ^ 2 = 0 := by simp [hue]
  have et : ∫ x in (-P.X)..P.X, ζ x ^ 4 * (dx P.X h 3 t x - dx P.X h 3 0 x) ^ 2 =
      ∫ x in (-P.X)..P.X, ζ x ^ 4 * u (t, x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le habl] at hx
    simp only [hue]
    rw [hdx 3 t x ht hx, hdx 3 0 x h0t hx]
  rw [et]
  linarith only [key, e0]

/-- info: 'CWFlow.Hairclip.LemmaO.E3_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E3_holds

end CWFlow.Hairclip.LemmaO
