import CWFlow.Hairclip.EnergyV0Statement

/-!
# WP-17, proof: the level-0 energy identity `½ d/dτ V₀² = ⟨v, v_τ⟩_W`

Proof of `energyV0_identity_statement` (`EnergyV0Statement.lean`), along the lines of Lemma `U:lem:leib` of
`U1_regularity_v44.tex`:

1. parameter integrals of functions continuous on the rectangle are continuous on `[τ_a, τ_b]` (by clamping to the
   rectangle and `continuous_parametric_intervalIntegral_of_continuous'`);
2. at interior `τ`, differentiation under the integral sign (dominated by the sup of the continuous derivative on the
   compact rectangle);
3. `V₀²(τ) = V₀²(τ_a) + ∫_{τ_a}^τ 2⟨v, v_τ⟩_W` (fundamental theorem of calculus, step 2 and continuity), whence the
   derivative within `[τ_a, τ_b]` at every point, including the ends.
-/

namespace CWFlow.Hairclip

open Set Filter Topology intervalIntegral MeasureTheory

/-- Clamp to `[lo, hi]`. -/
private def clampR (lo hi s : ℝ) : ℝ := max lo (min s hi)

private theorem clampR_mem {lo hi : ℝ} (h : lo ≤ hi) (s : ℝ) : clampR lo hi s ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

private theorem clampR_eq {lo hi s : ℝ} (hs : s ∈ Icc lo hi) : clampR lo hi s = s := by
  simp [clampR, hs.1, hs.2]

private theorem continuous_clampR (lo hi : ℝ) : Continuous (clampR lo hi) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- Parameter integrals of functions continuous on the closed rectangle are continuous on `[τ_a, τ_b]`. -/
private theorem continuousOn_param {F : ℝ → ℝ → ℝ} {a b τa τb : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Icc τa τb ×ˢ Icc a b)) :
    ContinuousOn (fun τ => ∫ x in a..b, F τ x) (Icc τa τb) := by
  rcases lt_or_ge τb τa with hτ | hτ
  · intro τ hτ'; exact absurd (hτ'.1.trans hτ'.2) (not_le.2 hτ)
  set Fh : ℝ → ℝ → ℝ := fun τ x => F (clampR τa τb τ) (clampR a b x) with hFh
  have hc : Continuous (fun q : ℝ × ℝ => Fh q.1 q.2) := by
    refine hF.comp_continuous (((continuous_clampR τa τb).comp continuous_fst).prodMk
      ((continuous_clampR a b).comp continuous_snd)) ?_
    exact fun q => ⟨clampR_mem hτ _, clampR_mem hab _⟩
  have hc' : Continuous fun τ => ∫ x in a..b, Fh τ x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := Fh) hc a b
  refine hc'.continuousOn.congr fun τ hτ' => ?_
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  simp only [hFh, clampR_eq hτ', clampR_eq hx]

/-- **WP-17** (`ei_lemma_v4c_v44.tex:74`; Theorem U-1 (b)): `V₀²` is `C¹` on `[τ_a, τ_b]` with
`½ d/dτ V₀² = ⟨v, v_τ⟩_W`. -/
theorem energyV0_identity : energyV0_identity_statement := by
  intro W ζ g gτ a b τa τb hab hW hζ hg hgτ hd
  set R := Icc τa τb ×ˢ Icc a b with hR
  -- the integrands as functions on the rectangle
  have hWR : ContinuousOn (fun q : ℝ × ℝ => W q.2) R :=
    hW.comp continuousOn_snd fun q hq => hq.2
  have hζR : ContinuousOn (fun q : ℝ × ℝ => ζ q.2) R :=
    hζ.comp continuousOn_snd fun q hq => hq.2
  have hgR : ContinuousOn (fun q : ℝ × ℝ => g (q.1, q.2)) R := hg
  have hgτR : ContinuousOn (fun q : ℝ × ℝ => gτ (q.1, q.2)) R := hgτ
  have hfR : ContinuousOn (fun q : ℝ × ℝ => W q.2 * (ζ q.2 * g (q.1, q.2)) ^ 2) R :=
    hWR.mul ((hζR.mul hgR).pow 2)
  have hpR : ContinuousOn
      (fun q : ℝ × ℝ => W q.2 * (ζ q.2 * g (q.1, q.2)) * (ζ q.2 * gτ (q.1, q.2))) R :=
    (hWR.mul (hζR.mul hgR)).mul (hζR.mul hgτR)
  have hVc : ContinuousOn (V0sq W ζ g a b) (Icc τa τb) := continuousOn_param hab hfR
  have hPc : ContinuousOn (V0pair W ζ g gτ a b) (Icc τa τb) := continuousOn_param hab hpR
  refine ⟨?_, hPc⟩
  rcases lt_or_ge τb τa with hτ | hτ
  · intro τ hτ'; exact absurd (hτ'.1.trans hτ'.2) (not_le.2 hτ)
  -- interior derivative: differentiation under the integral sign
  have hab' : uIoc a b = Ioc a b := uIoc_of_le hab
  have hsub : uIoc a b ⊆ Icc a b := by rw [hab']; exact Ioc_subset_Icc_self
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hpR.const_smul (2 : ℝ))
  have hint : ∀ τ ∈ Ioo τa τb, HasDerivAt (V0sq W ζ g a b) (2 * V0pair W ζ g gτ a b τ) τ := by
    intro τ₀ hτ₀
    have hsec : ∀ τ ∈ Icc τa τb, ∀ (F : ℝ → ℝ → ℝ),
        ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) R → ContinuousOn (F τ) (Icc a b) := by
      intro τ hτ F hF
      exact hF.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hτ, hx⟩
    have hτ₀' : τ₀ ∈ Icc τa τb := Ioo_subset_Icc_self hτ₀
    set fF : ℝ → ℝ → ℝ := fun τ x => W x * (ζ x * g (τ, x)) ^ 2 with hfF
    set fP : ℝ → ℝ → ℝ := fun τ x => W x * (ζ x * g (τ, x)) * (ζ x * gτ (τ, x)) with hfP
    have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := a) (b := b) (x₀ := τ₀) (s := Ioo τa τb)
      (F := fun τ x => W x * (ζ x * g (τ, x)) ^ 2)
      (F' := fun τ x => 2 * (W x * (ζ x * g (τ, x)) * (ζ x * gτ (τ, x))))
      (bound := fun _ => M) (isOpen_Ioo.mem_nhds hτ₀)
      (by
        filter_upwards [isOpen_Ioo.mem_nhds hτ₀] with τ hτ
        exact ((hsec τ (Ioo_subset_Icc_self hτ) fF hfR).mono hsub).aestronglyMeasurable
          measurableSet_uIoc)
      ((hsec τ₀ hτ₀' fF hfR).mono (by rw [uIcc_of_le hab])).intervalIntegrable
      ((((hsec τ₀ hτ₀' fP hpR).const_smul (2 : ℝ)).mono hsub).aestronglyMeasurable
        measurableSet_uIoc)
      (Eventually.of_forall fun x hx τ hτ => by
        have := hM (τ, x) ⟨Ioo_subset_Icc_self hτ, hsub hx⟩
        simpa [smul_eq_mul] using this)
      intervalIntegrable_const
      (Eventually.of_forall fun x hx τ hτ => by
        have h1 := ((hd x (hsub hx) τ hτ).const_mul (ζ x)).pow 2 |>.const_mul (W x)
        refine h1.congr_deriv ?_
        push_cast; ring)
    have h2 := key.2
    rw [intervalIntegral.integral_const_mul] at h2
    exact h2
  -- FTC: `V₀²(τ) = V₀²(τ_a) + ∫_{τ_a}^τ 2⟨v, v_τ⟩_W`
  set ph : ℝ → ℝ := fun s => 2 * V0pair W ζ g gτ a b (clampR τa τb s) with hph
  have hphc : Continuous ph :=
    continuous_const.mul (hPc.comp_continuous (continuous_clampR τa τb) (clampR_mem hτ))
  have hrep : ∀ τ ∈ Icc τa τb,
      V0sq W ζ g a b τ = V0sq W ζ g a b τa + ∫ s in τa..τ, ph s := by
    intro τ hτ'
    have hsubτ : Icc τa τ ⊆ Icc τa τb := Icc_subset_Icc_right hτ'.2
    have hcongr : ∫ s in τa..τ, ph s = ∫ s in τa..τ, 2 * V0pair W ζ g gτ a b s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hτ'.1] at hs
      simp only [hph, clampR_eq (hsubτ hs)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ'.1 (hVc.mono hsubτ)
      (fun s hs => (hint s ⟨hs.1, hs.2.trans_le hτ'.2⟩).hasDerivWithinAt)
      ((continuousOn_const.mul hPc).mono (by rw [uIcc_of_le hτ'.1]; exact hsubτ)).intervalIntegrable
    rw [hcongr, hftc]; ring
  intro τ hτ'
  have hD : HasDerivAt (fun τ => V0sq W ζ g a b τa + ∫ s in τa..τ, ph s) (ph τ) τ :=
    ((hphc.integral_hasStrictDerivAt τa τ).hasDerivAt).const_add _
  have hpτ : ph τ = 2 * V0pair W ζ g gτ a b τ := by simp only [hph, clampR_eq hτ']
  rw [← hpτ]
  exact hD.hasDerivWithinAt.congr (fun s hs => hrep s hs) (hrep τ hτ')

/-- K5 instance: the verifier's support `[10.25, 60]` (`EI_SPEC.md` §1). -/
theorem energyV0_identity_K5 (W ζ : ℝ → ℝ) (g gτ : ℝ × ℝ → ℝ) (τa τb : ℝ)
    (hW : ContinuousOn W (Icc (41 / 4) 60)) (hζ : ContinuousOn ζ (Icc (41 / 4) 60))
    (hg : ContinuousOn g (Icc τa τb ×ˢ Icc (41 / 4) 60))
    (hgτ : ContinuousOn gτ (Icc τa τb ×ˢ Icc (41 / 4) 60))
    (hd : ∀ x ∈ Icc (41 / 4 : ℝ) 60, ∀ τ ∈ Ioo τa τb, HasDerivAt (fun s => g (s, x)) (gτ (τ, x)) τ) :
    (∀ τ ∈ Icc τa τb, HasDerivWithinAt (V0sq W ζ g (41 / 4) 60)
        (2 * V0pair W ζ g gτ (41 / 4) 60 τ) (Icc τa τb) τ) ∧
      ContinuousOn (V0pair W ζ g gτ (41 / 4) 60) (Icc τa τb) :=
  energyV0_identity W ζ g gτ (41 / 4) 60 τa τb (by norm_num) hW hζ hg hgτ hd

/-- info: 'CWFlow.Hairclip.energyV0_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energyV0_identity

/-- info: 'CWFlow.Hairclip.energyV0_identity_K5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energyV0_identity_K5

end CWFlow.Hairclip
