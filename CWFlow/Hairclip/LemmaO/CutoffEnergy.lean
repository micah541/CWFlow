import CWFlow.Hairclip.Prelude

/-!
# d/dt of a cutoff energy (WP-2, reusable)

For `u : ℝ × ℝ → ℝ` continuous on the closed rectangle `[0, t₁] × [a, b]`, with a time derivative `v` that is
continuous on the rectangle, and a weight `φ` continuous on `[a, b]`, the energy
`E(s) = ∫_a^b φ(x) u(s, x)² dx` is continuous on `[0, t₁]`, differentiable on `(0, t₁)` with
`E′(s) = ∫_a^b φ(x) · 2u(s, x) v(s, x) dx`, and `E′ ≤ L` on `(0, t₁)` gives `E(t) ≤ E(0) + L t` on `[0, t₁]`.

The time derivative is asked only at interior times `s ∈ (0, t₁)`, but at every `x ∈ [a, b]` (endpoints
included). From a within-derivative on `[0, t₁]` it follows by `HasDerivWithinAt.hasDerivAt` with
`Icc_mem_nhds`.

Used by Lemma O level 1 (`E₁ = ∫ ζ² g_x²`, `lemmaO.tex` l.92) and level 3 (`E₃ = ∫ ζ⁴ g_xxx²`, l.115).
-/

open Set Real MeasureTheory Filter Topology

noncomputable section

namespace CWFlow.Hairclip.LemmaO

namespace CutoffEnergy

/-- Projection of `ℝ` onto `[a, b]` (for `a ≤ b`). -/
def clampI (a b x : ℝ) : ℝ := max a (min x b)

theorem continuous_clampI (a b : ℝ) : Continuous (clampI a b) := by unfold clampI; fun_prop

theorem clampI_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clampI a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

theorem clampI_of_mem {a b x : ℝ} (hx : x ∈ Icc a b) : clampI a b x = x := by
  simp [clampI, min_eq_left hx.2, max_eq_right hx.1]

/-- Extension of a function on the rectangle to `ℝ × ℝ`, constant along the projection. -/
def ext2 (t₁ a b : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := u (clampI 0 t₁ q.1, clampI a b q.2)

theorem continuous_ext2 {t₁ a b : ℝ} (ht : 0 ≤ t₁) (hab : a ≤ b) {u : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 t₁ ×ˢ Icc a b)) : Continuous (ext2 t₁ a b u) := by
  unfold ext2
  refine hu.comp_continuous (by have := continuous_clampI 0 t₁; have := continuous_clampI a b; fun_prop) ?_
  intro q; exact ⟨clampI_mem ht _, clampI_mem hab _⟩

theorem ext2_eq {t₁ a b : ℝ} {u : ℝ × ℝ → ℝ} {s x : ℝ} (hs : s ∈ Icc 0 t₁) (hx : x ∈ Icc a b) :
    ext2 t₁ a b u (s, x) = u (s, x) := by
  simp [ext2, clampI_of_mem hs, clampI_of_mem hx]

end CutoffEnergy

open CutoffEnergy

variable {t₁ a b : ℝ} {u v : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}

/-- The energy agrees on `[0, t₁]` with that of the continuous extensions. -/
private theorem energy_eq_ext (hab : a ≤ b) {s : ℝ} (hs : s ∈ Icc 0 t₁) :
    ∫ x in a..b, φ x * u (s, x) ^ 2 =
      ∫ x in a..b, φ (clampI a b x) * ext2 t₁ a b u (s, x) ^ 2 := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  simp only [clampI_of_mem hx, ext2_eq hs hx]

/-- **Continuity of a cutoff energy** on `[0, t₁]`. -/
theorem cutoffEnergy_continuousOn (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b))
    (hu : ContinuousOn u (Icc 0 t₁ ×ˢ Icc a b)) :
    ContinuousOn (fun s => ∫ x in a..b, φ x * u (s, x) ^ 2) (Icc 0 t₁) := by
  rcases lt_or_ge t₁ 0 with ht | ht
  · rw [Icc_eq_empty (not_le.2 ht)]; exact continuousOn_empty _
  have hφ' : Continuous fun x => φ (clampI a b x) :=
    hφ.comp_continuous (continuous_clampI a b) (clampI_mem hab)
  have hu' := continuous_ext2 ht hab hu
  have hc : Continuous fun s => ∫ x in a..b, φ (clampI a b x) * ext2 t₁ a b u (s, x) ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s x => φ (clampI a b x) * ext2 t₁ a b u (s, x) ^ 2) (by
        show Continuous fun q : ℝ × ℝ => φ (clampI a b q.2) * ext2 t₁ a b u (q.1, q.2) ^ 2
        exact (hφ'.comp continuous_snd).mul ((hu'.comp (continuous_fst.prodMk continuous_snd)).pow 2)) a b
  exact hc.continuousOn.congr fun s hs => energy_eq_ext hab hs

/-- **d/dt of a cutoff energy.** If `∂ₛ u(s, x) = v(s, x)` for `s ∈ (0, t₁)`, `x ∈ [a, b]`, with `u, v`
continuous on `[0, t₁] × [a, b]` and `φ` continuous on `[a, b]`, then at every `t ∈ (0, t₁)`
`d/dt ∫_a^b φ u² = ∫_a^b φ · 2uv`. -/
theorem cutoffEnergy_hasDerivAt (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b))
    (hu : ContinuousOn u (Icc 0 t₁ ×ˢ Icc a b)) (hv : ContinuousOn v (Icc 0 t₁ ×ˢ Icc a b))
    (hd : ∀ s ∈ Ioo 0 t₁, ∀ x ∈ Icc a b, HasDerivAt (fun r => u (r, x)) (v (s, x)) s)
    {t : ℝ} (ht : t ∈ Ioo 0 t₁) :
    HasDerivAt (fun s => ∫ x in a..b, φ x * u (s, x) ^ 2)
      (∫ x in a..b, φ x * (2 * u (t, x) * v (t, x))) t := by
  have ht₁ : 0 ≤ t₁ := ht.1.le.trans ht.2.le
  set φ' : ℝ → ℝ := fun x => φ (clampI a b x)
  set u' := ext2 t₁ a b u
  set v' := ext2 t₁ a b v
  have hφ' : Continuous φ' := hφ.comp_continuous (continuous_clampI a b) (clampI_mem hab)
  have hu' : Continuous u' := continuous_ext2 ht₁ hab hu
  have hv' : Continuous v' := continuous_ext2 ht₁ hab hv
  set F : ℝ → ℝ → ℝ := fun s x => φ' x * u' (s, x) ^ 2
  set F' : ℝ → ℝ → ℝ := fun s x => φ' x * (2 * u' (s, x) * v' (s, x))
  have hFc : Continuous fun q : ℝ × ℝ => F' q.1 q.2 := by
    show Continuous fun q : ℝ × ℝ => φ' q.2 * (2 * u' (q.1, q.2) * v' (q.1, q.2))
    have h1 : Continuous fun q : ℝ × ℝ => u' (q.1, q.2) := hu'.comp (continuous_fst.prodMk continuous_snd)
    have h2 : Continuous fun q : ℝ × ℝ => v' (q.1, q.2) := hv'.comp (continuous_fst.prodMk continuous_snd)
    have h3 : Continuous fun q : ℝ × ℝ => φ' q.2 := hφ'.comp continuous_snd
    fun_prop
  -- a uniform bound for `F'`
  have hG : ContinuousOn (fun q : ℝ × ℝ => φ q.2 * (2 * u q * v q)) (Icc 0 t₁ ×ˢ Icc a b) :=
    (hφ.comp continuousOn_snd fun q hq => hq.2).mul ((continuousOn_const.mul hu).mul hv)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  have hbound : ∀ s x, ‖F' s x‖ ≤ C := by
    intro s x
    have := hC (clampI 0 t₁ s, clampI a b x) ⟨clampI_mem ht₁ s, clampI_mem hab x⟩
    simpa [F', φ', u', v', ext2] using this
  have hFx : ∀ x, Continuous (F · x) := fun x => by
    show Continuous fun s => φ' x * u' (s, x) ^ 2
    exact continuous_const.mul ((hu'.comp (continuous_id.prodMk continuous_const)).pow 2)
  have hF'x : ∀ x, Continuous (F' · x) := fun x => by
    show Continuous fun s => φ' x * (2 * u' (s, x) * v' (s, x))
    fun_prop
  have hFs : ∀ s, Continuous (F s) := fun s => by
    show Continuous fun x => φ' x * u' (s, x) ^ 2
    exact hφ'.mul ((hu'.comp (continuous_const.prodMk continuous_id)).pow 2)
  have hF's : ∀ s, Continuous (F' s) := fun s => hFc.comp (continuous_const.prodMk continuous_id)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := a) (b := b)
    (F := F) (F' := F') (x₀ := t) (s := Ioo 0 t₁) (bound := fun _ => C) (Ioo_mem_nhds ht.1 ht.2)
    (Eventually.of_forall fun s => (hFs s).aestronglyMeasurable)
    ((hFs t).intervalIntegrable _ _) (hF's t).aestronglyMeasurable
    (Eventually.of_forall fun x _ s _ => hbound s x) intervalIntegrable_const
    (Eventually.of_forall fun x hx s hs => by
      have hxI : x ∈ Icc a b := by
        rw [uIoc_of_le hab] at hx; exact ⟨hx.1.le, hx.2⟩
      have hsI : s ∈ Icc 0 t₁ := ⟨hs.1.le, hs.2.le⟩
      have h1 : HasDerivAt (fun r => u' (r, x)) (v' (s, x)) s := by
        rw [show v' (s, x) = v (s, x) from ext2_eq hsI hxI]
        refine (hd s hs x hxI).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        exact ext2_eq ⟨hr.1.le, hr.2.le⟩ hxI
      have := (h1.pow 2).const_mul (φ' x)
      exact this.congr_deriv (by simp only [F']; push_cast; ring))
  have e1 : (fun s => ∫ x in a..b, φ x * u (s, x) ^ 2) =ᶠ[𝓝 t] fun s => ∫ x in a..b, F s x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact energy_eq_ext hab ⟨hs.1.le, hs.2.le⟩
  have e2 : ∫ x in a..b, φ x * (2 * u (t, x) * v (t, x)) = ∫ x in a..b, F' t x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    have htI : t ∈ Icc 0 t₁ := ⟨ht.1.le, ht.2.le⟩
    simp only [F', φ', u', v', clampI_of_mem hx, ext2_eq htI hx]
  rw [e2]
  exact key.2.congr_of_eventuallyEq e1

/-- **Linear growth of a cutoff energy.** Under the hypotheses of `cutoffEnergy_hasDerivAt`, if
`∫_a^b φ · 2uv ≤ L` at every `t ∈ (0, t₁)`, then `E(t) ≤ E(0) + L t` for `t ∈ [0, t₁]`. -/
theorem cutoffEnergy_le (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b))
    (hu : ContinuousOn u (Icc 0 t₁ ×ˢ Icc a b)) (hv : ContinuousOn v (Icc 0 t₁ ×ˢ Icc a b))
    (hd : ∀ s ∈ Ioo 0 t₁, ∀ x ∈ Icc a b, HasDerivAt (fun r => u (r, x)) (v (s, x)) s)
    {L : ℝ} (hL : ∀ t ∈ Ioo 0 t₁, ∫ x in a..b, φ x * (2 * u (t, x) * v (t, x)) ≤ L) :
    ∀ t ∈ Icc 0 t₁, ∫ x in a..b, φ x * u (t, x) ^ 2 ≤ (∫ x in a..b, φ x * u (0, x) ^ 2) + L * t := by
  intro t ht
  set E := fun s => ∫ x in a..b, φ x * u (s, x) ^ 2
  have hD : ∀ s ∈ Ioo 0 t₁, HasDerivAt (fun s => E s - L * s)
      ((∫ x in a..b, φ x * (2 * u (s, x) * v (s, x))) - L * 1) s := fun s hs =>
    (cutoffEnergy_hasDerivAt hab hφ hu hv hd hs).sub ((hasDerivAt_id' s).const_mul L)
  have hanti : AntitoneOn (fun s => E s - L * s) (Icc 0 t₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁)
    · exact (cutoffEnergy_continuousOn hab hφ hu).sub (continuousOn_const.mul continuousOn_id)
    · rw [interior_Icc]
      intro s hs
      exact (hD s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hD s hs).deriv]
      linarith [hL s hs]
  have h0 : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht.1.trans ht.2⟩
  have := hanti h0 ht ht.1
  simp only [E, mul_zero, sub_zero] at this
  linarith

/-- info: 'CWFlow.Hairclip.LemmaO.cutoffEnergy_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cutoffEnergy_hasDerivAt
/-- info: 'CWFlow.Hairclip.LemmaO.cutoffEnergy_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cutoffEnergy_continuousOn
/-- info: 'CWFlow.Hairclip.LemmaO.cutoffEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cutoffEnergy_le

end CWFlow.Hairclip.LemmaO
