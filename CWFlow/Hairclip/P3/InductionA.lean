import CWFlow.Hairclip.P3.Glue

/-!
# WP-27, Step 6's induction `P(m)` (l.86): statement-level window quantities, uniform over the class

`Cls h`: `P3Hyp a b 0 T Σ K E h` and `h(0, ·) = h₀` on `[a, b]` (the dependence clause, l.56).
`AnS h α β n t = ∫_α^β φ_n²`. `SupW n α β`: `sup_t AnS_n` bounded uniformly over `Cls`;
`IntW n α β`: `∫₀^{t₁} AnS_n` bounded uniformly over `Cls` and `t₁ < T`.
`close_S`: a rectangle step inequality with uniform constants gives `SupW m` and `IntW (m + 2)` on `[c, d]`.
-/

open Set Real Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

open CWFlow.Hairclip.LemmaO

variable {a b T Sg K E : ℝ} {h₀ : ℝ → ℝ}

/-- The class of solutions with the same data and initial slice. -/
def Cls (a b T Sg K E : ℝ) (h₀ : ℝ → ℝ) (h : ℝ × ℝ → ℝ) : Prop :=
  P3Hyp a b 0 T Sg K E h ∧ ∀ x ∈ Icc a b, h (0, x) = h₀ x

/-- `AnS_n(t) = ∫_α^β φ_n(t, ·)²`. -/
def AnS (a b : ℝ) (h : ℝ × ℝ → ℝ) (α β : ℝ) (n : ℕ) (t : ℝ) : ℝ := ∫ x in α..β, phi a b h n t x ^ 2

def SupW (a b T Sg K E : ℝ) (h₀ : ℝ → ℝ) (n : ℕ) (α β : ℝ) : Prop :=
  ∃ C : ℝ, ∀ h, Cls a b T Sg K E h₀ h → ∀ t ∈ Ico 0 T, AnS a b h α β n t ≤ C

def IntW (a b T Sg K E : ℝ) (h₀ : ℝ → ℝ) (n : ℕ) (α β : ℝ) : Prop :=
  ∃ C : ℝ, ∀ h, Cls a b T Sg K E h₀ h → ∀ t₁ ∈ Ioo 0 T, ∫ t in (0 : ℝ)..t₁, AnS a b h α β n t ≤ C

/-- `φ_n(0, ·)` depends only on `h(0, ·)` on `[a, b]`. -/
theorem phi_init {h h' : ℝ × ℝ → ℝ} (he : ∀ x ∈ Icc a b, h (0, x) = h' (0, x)) (n : ℕ) :
    ∀ x ∈ Icc a b, phi a b h n 0 x = phi a b h' n 0 x := by
  have hd : ∀ k, ∀ x ∈ Icc a b, dxk a b h k 0 x = dxk a b h' k 0 x := fun k x hx =>
    iteratedDerivWithin_congr (f := fun y => h (0, y)) (g := fun y => h' (0, y)) (fun y hy => he y hy) hx
  have hg : ∀ x ∈ Icc a b, gv a b h 0 x = gv a b h' 0 x := fun x hx => by simp only [gv, hd 1 x hx]
  induction n with
  | zero => intro x hx; simp only [phi, kap, hd 2 x hx, hg x hx]
  | succ n ih =>
    intro x hx
    simp only [phi, hg x hx]
    rw [derivWithin_congr (f := fun y => phi a b h' n 0 y) (fun y hy => ih y hy) (ih x hx)]

section
variable {h : ℝ × ℝ → ℝ} (H : P3Hyp a b 0 T Sg K E h) {t₁ : ℝ} (ht₁ : 0 < t₁) (hT : t₁ < T) {α β : ℝ}
  (hα : a ≤ α) (hαβ : α ≤ β) (hβ : β ≤ b)
include H ht₁ hT hα hαβ hβ

theorem P3Hyp.An_eq (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 t₁) : An t₁ a b h α β n t = AnS a b h α β n t := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hαβ] at hx
  simp only [H.phi_eq ht₁ hT n ⟨ht, hα.trans hx.1, hx.2.trans hβ⟩]

theorem P3Hyp.Yc_eq (η : ℝ → ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 t₁) :
    Yc t₁ a b h η α β n t = ∫ x in α..β, η x ^ 4 * phi a b h n t x ^ 2 := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hαβ] at hx
  simp only [H.phi_eq ht₁ hT n ⟨ht, hα.trans hx.1, hx.2.trans hβ⟩]

/-- `∫₀^{t₁} c(1 + An_i + An_j) ≤ c(T + C_i + C_j)`. -/
theorem P3Hyp.int_bound {c Ci Cj : ℝ} (hc : 0 ≤ c) (i j : ℕ)
    (hi : ∫ t in (0 : ℝ)..t₁, AnS a b h α β i t ≤ Ci) (hj : ∫ t in (0 : ℝ)..t₁, AnS a b h α β j t ≤ Cj) :
    ∫ t in (0 : ℝ)..t₁, c * (1 + An t₁ a b h α β i t + An t₁ a b h α β j t) ≤ c * (T + Ci + Cj) := by
  have C := H.rctx ht₁ hT
  have ci := (C.cont_An hα hαβ hβ i).intervalIntegrable_of_Icc (μ := volume) ht₁.le
  have cj := (C.cont_An hα hαβ hβ j).intervalIntegrable_of_Icc (μ := volume) ht₁.le
  have ei : ∫ t in (0 : ℝ)..t₁, An t₁ a b h α β i t = ∫ t in (0 : ℝ)..t₁, AnS a b h α β i t :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le ht₁.le] at ht; exact H.An_eq ht₁ hT hα hαβ hβ i ht
  have ej : ∫ t in (0 : ℝ)..t₁, An t₁ a b h α β j t = ∫ t in (0 : ℝ)..t₁, AnS a b h α β j t :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le ht₁.le] at ht; exact H.An_eq ht₁ hT hα hαβ hβ j ht
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (intervalIntegrable_const.add ci) cj,
    intervalIntegral.integral_add intervalIntegrable_const ci, intervalIntegral.integral_const, smul_eq_mul, ei, ej]
  have : (t₁ - 0) * 1 ≤ T := by linarith
  exact mul_le_mul_of_nonneg_left (by linarith) hc

end

/-- `∫_c^d f ≤ ∫_α^β g` if `f = g` on `[c, d] ⊆ [α, β]` and `g ≥ 0` on `[α, β]`. -/
theorem integral_le_of_sub {f g : ℝ → ℝ} {c d α β : ℝ} (hcd : c ≤ d) (hα : α ≤ c) (hβ : d ≤ β)
    (hg : ContinuousOn g (Icc α β)) (hg0 : ∀ x ∈ Icc α β, 0 ≤ g x) (hfg : ∀ x ∈ Icc c d, f x = g x) :
    ∫ x in c..d, f x ≤ ∫ x in α..β, g x := by
  rw [intervalIntegral.integral_congr (g := g) (fun x hx => by rw [uIcc_of_le hcd] at hx; exact hfg x hx)]
  apply intervalIntegral.integral_mono_interval hα hcd hβ
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hg0 x ⟨hx.1.le, hx.2⟩
  · exact hg.intervalIntegrable_of_Icc (hα.trans (hcd.trans hβ))

/-- **Closing a step at the statement level.** -/
theorem close_S {c d δ : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b) (hδ : 0 < δ) (hδa : a ≤ c - 2 * δ)
    (hδb : d + 2 * δ ≤ b) (m : ℕ) {cA cB I23 Im : ℝ} (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hstep : ∀ h, Cls a b T Sg K E h₀ h → ∀ t₁ ∈ Ioo 0 T, ∀ t ∈ Ioo 0 t₁,
      ∫ x in (c - 2 * δ)..(d + 2 * δ), EIint t₁ a b h (ctf c d δ) (S1 / δ) (S2 / δ ^ 2) Sg K m t x ≤
        -Yc t₁ a b h (ctf c d δ) (c - 2 * δ) (d + 2 * δ) (m + 2) t +
          cA * (1 + An t₁ a b h (c - 2 * δ) (d + 2 * δ) 2 t + An t₁ a b h (c - 2 * δ) (d + 2 * δ) 3 t) *
            Yc t₁ a b h (ctf c d δ) (c - 2 * δ) (d + 2 * δ) m t +
          cB * (1 + An t₁ a b h (c - 2 * δ) (d + 2 * δ) m t + An t₁ a b h (c - 2 * δ) (d + 2 * δ) (m + 1) t))
    (hI23 : ∀ h, Cls a b T Sg K E h₀ h → ∀ t₁ ∈ Ioo 0 T,
      ∫ t in (0 : ℝ)..t₁, cA * (1 + An t₁ a b h (c - 2 * δ) (d + 2 * δ) 2 t +
        An t₁ a b h (c - 2 * δ) (d + 2 * δ) 3 t) ≤ I23)
    (hIm : ∀ h, Cls a b T Sg K E h₀ h → ∀ t₁ ∈ Ioo 0 T,
      ∫ t in (0 : ℝ)..t₁, cB * (1 + An t₁ a b h (c - 2 * δ) (d + 2 * δ) m t +
        An t₁ a b h (c - 2 * δ) (d + 2 * δ) (m + 1) t) ≤ Im) :
    SupW a b T Sg K E h₀ m c d ∧ IntW a b T Sg K E h₀ (m + 2) c d := by
  set α := c - 2 * δ
  set β := d + 2 * δ
  have hαβ : α ≤ β := by simp only [α, β]; linarith
  have hαc : α ≤ c := by simp only [α]; linarith
  have hdβ : d ≤ β := by simp only [β]; linarith
  have hcut := ctf_cut hcd hδ
  set η := ctf c d δ
  by_cases hne : ∃ h, Cls a b T Sg K E h₀ h
  swap
  · push_neg at hne
    exact ⟨⟨0, fun h hh => absurd hh (hne h)⟩, ⟨0, fun h hh => absurd hh (hne h)⟩⟩
  obtain ⟨hs, hs_cls⟩ := hne
  set Y0 := ∫ x in α..β, η x ^ 4 * phi a b hs m 0 x ^ 2
  have hY0 : ∀ h, Cls a b T Sg K E h₀ h → ∀ t₁ ∈ Ioo 0 T, Yc t₁ a b h η α β m 0 = Y0 := by
    intro h hh t₁ ht₁
    rw [hh.1.Yc_eq ht₁.1 ht₁.2 (hδa) hαβ hδb η m ⟨le_rfl, ht₁.1.le⟩]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hαβ] at hx
    have hx' : x ∈ Icc a b := ⟨hδa.trans hx.1, hx.2.trans hδb⟩
    simp only [phi_init (fun y hy => (hh.2 y hy).trans (hs_cls.2 y hy).symm) m x hx']
  have key : ∀ h, Cls a b T Sg K E h₀ h → ∀ t₁ ∈ Ioo 0 T,
      (∀ t ∈ Icc 0 t₁, Yc t₁ a b h η α β m t ≤ (Y0 + Im) * exp I23) ∧
        ∫ t in (0 : ℝ)..t₁, Yc t₁ a b h η α β (m + 2) t ≤ Y0 + Im + I23 * ((Y0 + Im) * exp I23) := by
    intro h hh t₁ ht₁
    have C := hh.1.rctx ht₁.1 ht₁.2
    have := close_step C hδa hαβ hδb hcut m hcA hcB (hstep h hh t₁ ht₁) (hI23 h hh t₁ ht₁) (hIm h hh t₁ ht₁)
    rwa [hY0 h hh t₁ ht₁] at this
  have hη0 : ∀ x, 0 ≤ η x ^ 4 := fun x => pow_nonneg (hcut.nonneg x) 4
  -- `AnS_{[c,d]} n ≤ Yc_n` (η = 1 on `[c, d]`)
  have hAY : ∀ h, Cls a b T Sg K E h₀ h → ∀ t₁ ∈ Ioo 0 T, ∀ n, ∀ t ∈ Icc 0 t₁,
      AnS a b h c d n t ≤ Yc t₁ a b h η α β n t := by
    intro h hh t₁ ht₁ n t ht
    have C := hh.1.rctx ht₁.1 ht₁.2
    rw [hh.1.Yc_eq ht₁.1 ht₁.2 hδa hαβ hδb η n ht]
    refine integral_le_of_sub hcd hαc hdβ ?_ (fun x _ => mul_nonneg (hη0 x) (sq_nonneg _)) (fun x hx => ?_)
    · have := (slice_cont (sm_Phi C.ht C.hab C.hh n) ht hδa hδb).pow 2
      refine ((hcut.cont0.pow 4).continuousOn.mul this).congr fun x hx => ?_
      simp only [hh.1.phi_eq ht₁.1 ht₁.2 n ⟨ht, hδa.trans hx.1, hx.2.trans hδb⟩, Pi.mul_apply, Pi.pow_apply]
    · simp only [η, ctf_one hδ hx, one_pow, one_mul]
  refine ⟨⟨(Y0 + Im) * exp I23, fun h hh t ht => ?_⟩, ⟨Y0 + Im + I23 * ((Y0 + Im) * exp I23), fun h hh t₁ ht₁ => ?_⟩⟩
  · have ht1 : (t + T) / 2 ∈ Ioo 0 T := ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
    have htI : t ∈ Icc 0 ((t + T) / 2) := ⟨ht.1, by linarith [ht.2]⟩
    exact (hAY h hh _ ht1 m t htI).trans ((key h hh _ ht1).1 t htI)
  · refine le_trans ?_ (key h hh t₁ ht₁).2
    have C := hh.1.rctx ht₁.1 ht₁.2
    have hc1 := (C.cont_Yc hδa hαβ hδb hcut.cont0 (m + 2))
    have hc2 : ContinuousOn (fun t => AnS a b h c d (m + 2) t) (Icc 0 t₁) :=
      (C.cont_An (hδa.trans hαc) hcd (hdβ.trans hδb) (m + 2)).congr fun t ht =>
        (hh.1.An_eq ht₁.1 ht₁.2 (hδa.trans hαc) hcd (hdβ.trans hδb) (m + 2) ht).symm
    exact intervalIntegral.integral_mono_on ht₁.1.le (hc2.intervalIntegrable_of_Icc ht₁.1.le)
      (hc1.intervalIntegrable_of_Icc ht₁.1.le) fun t ht => hAY h hh t₁ ht₁ (m + 2) t ht

end CWFlow.Hairclip.P3
