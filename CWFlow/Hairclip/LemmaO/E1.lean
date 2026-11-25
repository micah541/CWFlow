import CWFlow.Hairclip.LemmaO.OStatement
import CWFlow.Hairclip.LemmaO.CutoffEnergy
import CWFlow.Hairclip.LemmaO.Partials
import CWFlow.Hairclip.LemmaO.E1Core

/-!
# Lemma O level 1: proof of `E1_statement` (WP-2)

`lemmaO.tex` Prop. 2 (l.83–104; cylinder form v2 l.26–28, `κ` of v3.2 l.11):
`E₁(t) = ∫_{-X}^{X} ζ_E² g_x² ≤ Λ₁ t`, `g = h − h₀`.

Proof: `E₁(0) = 0`; `E₁′ = ∫ ζ² · 2g₁ · ∂ₜg₁` (`cutoffEnergy_le`); `∂ₜ g₁ = ∂ₓ∂ₜ h = −∂ₓ² G` (`pdt_pdx` and the
graph equation); at each time the one-dimensional estimate `E1_core` gives `E₁′ ≤ Λ₁`.
-/

open Set Real MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.LemmaO

section

variable {α β : ℝ} {f f' g g' : ℝ → ℝ}

theorem C1On.sub (hf : C1On α β f f') (hg : C1On α β g g') :
    C1On α β (fun x => f x - g x) (fun x => f' x - g' x) :=
  ⟨hf.cont.sub hg.cont, fun x hx => (hf.hasDeriv x hx).sub (hg.hasDeriv x hx), hf.cont'.sub hg.cont'⟩

end

variable {t₁ a b : ℝ}

private lemma cont_slice (t : ℝ) : ContinuousOn (fun x : ℝ => ((t, x) : ℝ × ℝ)) (Icc a b) :=
  (continuous_const.prodMk continuous_id).continuousOn

/-- A time slice of a smooth function on the rectangle is `C¹` on `[a, b]`, with derivative `pdx`. -/
theorem c1On_slice {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w (rect t₁ a b)) (ht : 0 < t₁) (hab : a < b) {t : ℝ}
    (htI : t ∈ Icc 0 t₁) : C1On a b (fun x => w (t, x)) (fun x => pdx t₁ a b w (t, x)) where
  cont := hw.continuousOn.comp (cont_slice t) fun _ hx => ⟨htI, hx⟩
  hasDeriv _ hx :=
    (hasDerivWithinAt_pdx hw ⟨htI, Ioo_subset_Icc_self hx⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  cont' := (contDiffOn_pdx hw ht hab).continuousOn.comp (cont_slice t) fun _ hx => ⟨htI, hx⟩

theorem contDiff_coefA : ContDiff ℝ ∞ coefA := by
  have h : ContDiff ℝ ∞ fun p : ℝ => (1 + p ^ 2) ^ 2 := by fun_prop
  exact h.inv fun p => by positivity

theorem contDiff_coefB : ContDiff ℝ ∞ coefB := by
  have h : ContDiff ℝ ∞ fun p : ℝ => (1 + p ^ 2) ^ 3 := by fun_prop
  have h2 := h.inv fun p => by positivity
  unfold coefB
  exact (contDiff_const.mul contDiff_id).mul h2

private lemma cutoff2_eq_zero {ρ wd : ℝ} (hw : 0 < wd) {x : ℝ} (hx : |x| ≤ ρ) : cutoff2 ρ wd x = 0 := by
  have h1 : 1 ≤ (ρ + wd - |x|) / wd := by rw [le_div_iff₀ hw]; linarith
  simp [cutoff2, sstep2, clamp01_of_one_le h1, sPoly2]

private lemma cutoff1_eq_zero {ρ wd : ℝ} (hw : 0 < wd) {x : ℝ} (hx : |x| ≤ ρ) : cutoff1 ρ wd x = 0 := by
  by_contra hne
  have := (cutoff1_ne_zero hw hne).1
  linarith

/-- The graph operator `G = a(h_x)h_xxx + b(h_x)h_xx²` built from the partials `pdx` on the rectangle. -/
def Gfun (t₁ X : ℝ) (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  coefA (pdx t₁ (-X) X h q) * pdx t₁ (-X) X (pdx t₁ (-X) X (pdx t₁ (-X) X h)) q
    + coefB (pdx t₁ (-X) X h q) * pdx t₁ (-X) X (pdx t₁ (-X) X h) q ^ 2

section Graph

variable {X t₁ : ℝ} {h : ℝ × ℝ → ℝ}

theorem dx_eq_pdx (hsm : ContDiffOn ℝ ∞ h (rect t₁ (-X) X)) (ht₁ : 0 < t₁) (hab : -X < X) (k : ℕ)
    {s x : ℝ} (hs : s ∈ Icc 0 t₁) (hx : x ∈ Icc (-X) X) :
    dx X h k s x = (pdx t₁ (-X) X)^[k] h (s, x) :=
  iteratedDerivWithin_eq_pdx_iterate hsm ht₁ hab hs k x hx

theorem contDiffOn_Gfun (hsm : ContDiffOn ℝ ∞ h (rect t₁ (-X) X)) (ht₁ : 0 < t₁) (hab : -X < X) :
    ContDiffOn ℝ ∞ (Gfun t₁ X h) (rect t₁ (-X) X) := by
  have s1 := contDiffOn_pdx hsm ht₁ hab
  have s2 := contDiffOn_pdx s1 ht₁ hab
  have s3 := contDiffOn_pdx s2 ht₁ hab
  exact ((contDiff_coefA.comp_contDiffOn s1).mul s3).add ((contDiff_coefB.comp_contDiffOn s1).mul (s2.pow 2))

/-- The graph equation in partials: `∂ₜ ∂ₓ h = −∂ₓ² G` on the rectangle. -/
theorem pdt_pdx_eq (cdf : GraphCDF X t₁ h) (ht₁ : 0 < t₁) (hab : -X < X) {q : ℝ × ℝ}
    (hq : q ∈ rect t₁ (-X) X) :
    pdt t₁ (-X) X (pdx t₁ (-X) X h) q = -pdx t₁ (-X) X (pdx t₁ (-X) X (Gfun t₁ X h)) q := by
  have hsm : ContDiffOn ℝ ∞ h (rect t₁ (-X) X) := cdf.smooth
  have sG := contDiffOn_Gfun hsm ht₁ hab
  have hT : ∀ q ∈ rect t₁ (-X) X, pdt t₁ (-X) X h q = -pdx t₁ (-X) X (Gfun t₁ X h) q := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    have e := cdf.eqn s hs x hx
    rw [show dt t₁ h s x = pdt t₁ (-X) X h (s, x) from derivWithin_eq_pdt hsm ht₁ ⟨hs, hx⟩] at e
    have hG : ∀ y ∈ Icc (-X) X, Gop X h s y = Gfun t₁ X h (s, y) := fun y hy => by
      simp only [Gop, Gfun, dx_eq_pdx hsm ht₁ hab 1 hs hy, dx_eq_pdx hsm ht₁ hab 2 hs hy,
        dx_eq_pdx hsm ht₁ hab 3 hs hy]
      rfl
    rw [e, derivWithin_congr (f₁ := fun y => Gop X h s y) (f := fun y => Gfun t₁ X h (s, y)) hG (hG x hx),
      derivWithin_eq_pdx sG hab ⟨hs, hx⟩]
  rw [pdt_pdx hsm ht₁ hab hq, pdx_congr (w := fun p => -pdx t₁ (-X) X (Gfun t₁ X h) p) (fun p hp => hT p hp) hq,
    pdx_neg ht₁ hab hq]

end Graph

/-- The level-1 estimate at a fixed time `s`, in partials. -/
theorem E1_deriv_le {P : Params} {t₁ : ℝ} {h : ℝ × ℝ → ℝ} (hO : OHyp P t₁ h) (ht₁ : 0 < t₁) {s : ℝ}
    (hsI : s ∈ Icc 0 t₁) :
    ∫ x in (-P.X)..P.X, zetaE P.X P.w x ^ 2 * (2 * (pdx t₁ (-P.X) P.X h (s, x) - pdx t₁ (-P.X) P.X h (0, x)) *
      -pdx t₁ (-P.X) P.X (pdx t₁ (-P.X) P.X (Gfun t₁ P.X h)) (s, x)) ≤ P.Lam1 := by
  obtain ⟨⟨hX1, hw, hw2, hK3⟩, cdf, hA, hI⟩ := hO
  have hab : -P.X < P.X := by linarith
  have hsm : ContDiffOn ℝ ∞ h (rect t₁ (-P.X) P.X) := cdf.smooth
  set H1 := pdx t₁ (-P.X) P.X h with hH1
  set H2 := pdx t₁ (-P.X) P.X H1 with hH2
  set H3 := pdx t₁ (-P.X) P.X H2 with hH3
  set H4 := pdx t₁ (-P.X) P.X H3 with hH4
  have s1 : ContDiffOn ℝ ∞ H1 (rect t₁ (-P.X) P.X) := contDiffOn_pdx hsm ht₁ hab
  have s2 : ContDiffOn ℝ ∞ H2 (rect t₁ (-P.X) P.X) := contDiffOn_pdx s1 ht₁ hab
  have s3 : ContDiffOn ℝ ∞ H3 (rect t₁ (-P.X) P.X) := contDiffOn_pdx s2 ht₁ hab
  have s4 : ContDiffOn ℝ ∞ H4 (rect t₁ (-P.X) P.X) := contDiffOn_pdx s3 ht₁ hab
  have sG := contDiffOn_Gfun hsm ht₁ hab
  have sG1 := contDiffOn_pdx sG ht₁ hab
  have hd1 : ∀ s ∈ Icc 0 t₁, ∀ x ∈ Icc (-P.X) P.X, dx P.X h 1 s x = H1 (s, x) := fun s hs x hx =>
    dx_eq_pdx hsm ht₁ hab 1 hs hx
  have hd2 : ∀ s ∈ Icc 0 t₁, ∀ x ∈ Icc (-P.X) P.X, dx P.X h 2 s x = H2 (s, x) := fun s hs x hx =>
    dx_eq_pdx hsm ht₁ hab 2 hs hx
  have hd3 : ∀ s ∈ Icc 0 t₁, ∀ x ∈ Icc (-P.X) P.X, dx P.X h 3 s x = H3 (s, x) := fun s hs x hx =>
    dx_eq_pdx hsm ht₁ hab 3 hs hx
  have hd4 : ∀ s ∈ Icc 0 t₁, ∀ x ∈ Icc (-P.X) P.X, dx P.X h 4 s x = H4 (s, x) := fun s hs x hx =>
    dx_eq_pdx hsm ht₁ hab 4 hs hx
  have h0I : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht₁.le⟩
  have hρ : 0 < 1 + 2 * P.w := by linarith
  have hW : 0 < wE P.X P.w := by unfold wE; linarith
  have hm : 2 * (P.X - (1 + 2 * P.w)) = P.m := by unfold Params.m wE; ring
  have hγe : ∀ x ∈ Icc (-P.X) P.X, pdx t₁ (-P.X) P.X (Gfun t₁ P.X h) (s, x) =
      coefA (H1 (s, x)) * (H4 (0, x) + (H4 (s, x) - H4 (0, x))) + coefC2 (H1 (s, x)) * H2 (s, x) * H3 (s, x)
        + coefB1 (H1 (s, x)) * H2 (s, x) ^ 3 := fun x hx => by
    have hG := hasDerivWithinAt_G (s := Icc (-P.X) P.X) (x := x) (p := fun y => H1 (s, y))
      (p1 := fun y => H2 (s, y)) (p2 := fun y => H3 (s, y)) (p3 := H4 (s, x))
      (hasDerivWithinAt_pdx s1 ⟨hsI, hx⟩) (hasDerivWithinAt_pdx s2 ⟨hsI, hx⟩)
      (hasDerivWithinAt_pdx s3 ⟨hsI, hx⟩)
    have hG2 := hasDerivWithinAt_pdx sG ⟨hsI, hx⟩
    rw [UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hab x hx) hG2 hG]
    ring
  have hl2s : ∫ x in (-P.X)..P.X, H3 (s, x) ^ 2 ≤ P.K3 ^ 2 := by
    have e : ∫ x in (-P.X)..P.X, dx P.X h 3 s x ^ 2 = ∫ x in (-P.X)..P.X, H3 (s, x) ^ 2 :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le hab.le] at hx; simp only [hd3 s hsI x hx]
    rw [← e]; exact hA.l2 s hsI
  have hl20 : ∫ x in (-P.X)..P.X, H3 (0, x) ^ 2 ≤ P.K3 ^ 2 := by
    have e : ∫ x in (-P.X)..P.X, dx P.X h 3 0 x ^ 2 = ∫ x in (-P.X)..P.X, H3 (0, x) ^ 2 :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le hab.le] at hx; simp only [hd3 0 h0I x hx]
    rw [← e]; exact hA.l2 0 h0I
  have hpb : ∀ x ∈ Icc (-P.X) P.X, |H1 (s, x)| ≤ 1 / 4 := fun x hx => by
    rw [← hd1 s hsI x hx]; exact hA.slope s hsI x hx
  have hp1b : ∀ x ∈ Icc (-P.X) P.X, |H2 (s, x)| ≤ P.K2 := fun x hx => by
    rw [← hd2 s hsI x hx]; exact hA.curv s hsI x hx
  have hg1b : ∀ x ∈ Icc (-P.X) P.X, |H1 (s, x) - H1 (0, x)| ≤ P.p1 := fun x hx => by
    have h1 := hA.slope s hsI x hx; have h2 := hI.jets 1 le_rfl (by norm_num) x hx
    rw [hd1 s hsI x hx] at h1; rw [hd1 0 h0I x hx] at h2
    unfold Params.p1
    exact (abs_sub _ _).trans (by linarith)
  have hg2b : ∀ x ∈ Icc (-P.X) P.X, |H2 (s, x) - H2 (0, x)| ≤ P.k2 := fun x hx => by
    have h1 := hA.curv s hsI x hx; have h2 := hI.jets 2 (by norm_num) (by norm_num) x hx
    rw [hd2 s hsI x hx] at h1; rw [hd2 0 h0I x hx] at h2
    unfold Params.k2
    exact (abs_sub _ _).trans (by linarith)
  have hq3b : ∀ x ∈ Icc (-P.X) P.X, |H3 (0, x)| ≤ P.M := fun x hx => by
    rw [← hd3 0 h0I x hx]; exact hI.jets 3 (by norm_num) (by norm_num) x hx
  have hq4b : ∀ x ∈ Icc (-P.X) P.X, |H4 (0, x)| ≤ P.M := fun x hx => by
    rw [← hd4 0 h0I x hx]; exact hI.jets 4 (by norm_num) (by norm_num) x hx
  have core := E1_core (X := P.X) (r := 1 + 2 * P.w) (Z := P.Z) (Z2 := P.Z2) (M := P.M) (K2 := P.K2)
    (K3 := P.K3) (pc := P.p1) (kc := P.k2)
    (ζ := zetaE P.X P.w) (ζ1 := cutoff1 (1 + 2 * P.w) (wE P.X P.w)) (ζ2 := cutoff2 (1 + 2 * P.w) (wE P.X P.w))
    (p := fun x => H1 (s, x)) (p1 := fun x => H2 (s, x)) (p2 := fun x => H3 (s, x))
    (q3 := fun x => H3 (0, x)) (q4 := fun x => H4 (0, x))
    (g1 := fun x => H1 (s, x) - H1 (0, x)) (g2 := fun x => H2 (s, x) - H2 (0, x))
    (g3 := fun x => H3 (s, x) - H3 (0, x)) (g4 := fun x => H4 (s, x) - H4 (0, x))
    (γ := fun x => pdx t₁ (-P.X) P.X (Gfun t₁ P.X h) (s, x))
    (γ2 := fun x => pdx t₁ (-P.X) P.X (pdx t₁ (-P.X) P.X (Gfun t₁ P.X h)) (s, x))
    hρ.le (by linarith)
    (hasDerivAt_cutoff hρ hW) (hasDerivAt_cutoff1 hρ hW) continuous_cutoff2
    (fun x => cutoff_nonneg x) (fun x => cutoff_le_one x)
    (fun x => abs_cutoff1_le hW x) (fun x => abs_cutoff2_le hW x)
    (fun x hx => cutoff1_eq_zero hW hx) (fun x hx => cutoff2_eq_zero hW hx)
    (zetaE_eq_zero hw2 (by rw [abs_of_pos (by linarith)]))
    (zetaE_eq_zero hw2 (by rw [abs_neg, abs_of_pos (by linarith)]))
    (c1On_slice s1 ht₁ hab hsI)
    ((c1On_slice s1 ht₁ hab hsI).sub (c1On_slice s1 ht₁ hab h0I))
    ((c1On_slice s2 ht₁ hab hsI).sub (c1On_slice s2 ht₁ hab h0I))
    ((c1On_slice s3 ht₁ hab hsI).sub (c1On_slice s3 ht₁ hab h0I))
    (c1On_slice sG1 ht₁ hab hsI)
    (c1On_slice s3 ht₁ hab hsI).cont (c1On_slice s3 ht₁ hab h0I).cont (c1On_slice s4 ht₁ hab h0I).cont
    (fun x _ => rfl) hγe hpb hp1b hg1b hg2b hq3b hq4b hK3 hl2s hl20
  rw [hm] at core
  exact core

/-- **Proposition 2 of Lemma O** (`lemmaO.tex` l.83–90, v2 l.26–28): `∫ ζ_E² g_x² ≤ Λ₁ t`. -/
theorem E1_holds : E1_statement := by
  intro P t₁ h hO t ht
  rcases le_or_gt t₁ 0 with ht₁ | ht₁
  · have : t = 0 := le_antisymm (ht.2.trans ht₁) ht.1
    subst this; simp
  have hX1 := hO.adm.1; have hw := hO.adm.2.1; have hw2 := hO.adm.2.2.1
  have hab : -P.X < P.X := by linarith
  have hsm : ContDiffOn ℝ ∞ h (rect t₁ (-P.X) P.X) := hO.cdf.smooth
  have s1 := contDiffOn_pdx hsm ht₁ hab
  have h0I : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht₁.le⟩
  have hρ : 0 < 1 + 2 * P.w := by linarith
  have hW : 0 < wE P.X P.w := by unfold wE; linarith
  have key := cutoffEnergy_le (t₁ := t₁) (a := -P.X) (b := P.X) (φ := fun x => zetaE P.X P.w x ^ 2)
    (u := fun q => pdx t₁ (-P.X) P.X h q - pdx t₁ (-P.X) P.X h (0, q.2))
    (v := pdt t₁ (-P.X) P.X (pdx t₁ (-P.X) P.X h)) hab.le
    ((contDiff_cutoff hρ hW).continuous.pow 2).continuousOn
    (s1.continuousOn.sub (s1.continuousOn.comp
      (continuous_const.prodMk continuous_snd : Continuous fun q : ℝ × ℝ => ((0 : ℝ), q.2)).continuousOn
      fun q hq => ⟨h0I, hq.2⟩))
    (contDiffOn_pdt s1 ht₁ hab).continuousOn
    (fun s hs x hx => (hasDerivAt_pdt s1 hs hx).sub_const (pdx t₁ (-P.X) P.X h (0, x)))
    (L := P.Lam1) (fun s hs => by
      have hsI : s ∈ Icc 0 t₁ := ⟨hs.1.le, hs.2.le⟩
      have e : ∫ x in (-P.X)..P.X, zetaE P.X P.w x ^ 2 *
            (2 * (pdx t₁ (-P.X) P.X h (s, x) - pdx t₁ (-P.X) P.X h (0, x)) *
              pdt t₁ (-P.X) P.X (pdx t₁ (-P.X) P.X h) (s, x)) =
          ∫ x in (-P.X)..P.X, zetaE P.X P.w x ^ 2 *
            (2 * (pdx t₁ (-P.X) P.X h (s, x) - pdx t₁ (-P.X) P.X h (0, x)) *
              -pdx t₁ (-P.X) P.X (pdx t₁ (-P.X) P.X (Gfun t₁ P.X h)) (s, x)) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hab.le] at hx
        simp only [pdt_pdx_eq hO.cdf ht₁ hab (q := (s, x)) ⟨hsI, hx⟩]
      show ∫ x in (-P.X)..P.X, zetaE P.X P.w x ^ 2 *
          (2 * (pdx t₁ (-P.X) P.X h (s, x) - pdx t₁ (-P.X) P.X h (0, x)) *
            pdt t₁ (-P.X) P.X (pdx t₁ (-P.X) P.X h) (s, x)) ≤ P.Lam1
      rw [e]
      exact E1_deriv_le hO ht₁ hsI)
  have hE0 : ∫ x in (-P.X)..P.X, zetaE P.X P.w x ^ 2 *
      (pdx t₁ (-P.X) P.X h (0, x) - pdx t₁ (-P.X) P.X h (0, x)) ^ 2 = 0 := by simp
  have k := key t ht
  simp only [hE0, zero_add] at k
  calc ∫ x in (-P.X)..P.X, zetaE P.X P.w x ^ 2 * (dx P.X h 1 t x - dx P.X h 1 0 x) ^ 2
      = ∫ x in (-P.X)..P.X, zetaE P.X P.w x ^ 2 *
          (pdx t₁ (-P.X) P.X h (t, x) - pdx t₁ (-P.X) P.X h (0, x)) ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hab.le] at hx
        simp only [dx_eq_pdx hsm ht₁ hab 1 ht hx, dx_eq_pdx hsm ht₁ hab 1 h0I hx]
        rfl
    _ ≤ P.Lam1 * t := k

/-- info: 'CWFlow.Hairclip.LemmaO.E1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E1_holds

end CWFlow.Hairclip.LemmaO
