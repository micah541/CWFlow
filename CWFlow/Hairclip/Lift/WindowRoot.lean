import CWFlow.Hairclip.Prelude

/-!
# WP-15b: a smooth root near a compact set (implicit function theorem with a moving window)

`writeup/lean_wp/K5_VERDICT/K5_VERDICT.md`, condition C1 (a), (b), (e); records `writeup/lean_wp/WP15b/`.
Source of the argument: `writeup/lemmaU/bulk/fix27_texts_v44/U1_regularity_v44.tex:133` (proof of Lemma
`U:lem:graph`: "The implicit function theorem … gives `θ = Θ(P, x)` smooth near each point …; the local solutions agree
on overlaps by uniqueness of `θ(x)`, and compactness …") and `GS_lemma_v44.tex:110` (Lemma `GS:lem:open`: "compactness,
finitely many local inverses glued by uniqueness of `θ(x)`").

Setting: a real equation `G(p, θ) = 0` with parameter `p` in a normed space `E` (in use: `E = ℝ × ℝ`, `p = (τ, x)`, or
`E = (ℝ × ℝ × ℝ) × ℝ`, `p = ((t, λ, ξ), x)`), `G` `C^∞` on an open `O`, and a *continuous* root `c` on a compact set `K`
with `∂_θ G > 0` there. Then there is one radius `ρ > 0` and one open `W ⊇ K` on which the root of `G(p, ·)` in the
window `[c(p) − ρ, c(p) + ρ]` exists, is unique, is `C^∞` in `p`, and equals `c` on `K`.

The gluing of local implicit functions is replaced by the window: uniqueness in a window of fixed radius around a
continuous reference root is the "uniqueness of `θ(x)`" of the text, and compactness of `K` gives the fixed radius.

* `exists_implicit_E`: the implicit function theorem for `G(p, θ) = const`, `p ∈ E`;
* `window_root` (**headline**).
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The partial derivative of `G : E × ℝ → ℝ` in its last (real) variable, `∂_θ G(p, θ)`. -/
def pz (G : E × ℝ → ℝ) (q : E × ℝ) : ℝ := fderiv ℝ G q (0, 1)

theorem hasDerivAt_slice {G : E × ℝ → ℝ} {p : E} {θ : ℝ} (h : DifferentiableAt ℝ G (p, θ)) :
    HasDerivAt (fun z => G (p, z)) (pz G (p, θ)) θ := by
  have hc : HasDerivAt (fun z : ℝ => ((p, z) : E × ℝ)) ((0, 1) : E × ℝ) θ :=
    (hasDerivAt_const θ p).prodMk (hasDerivAt_id θ)
  exact h.hasFDerivAt.comp_hasDerivAt θ hc

theorem continuousOn_pz {G : E × ℝ → ℝ} {O : Set (E × ℝ)} (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O) :
    ContinuousOn (pz G) O := by
  have h : ContinuousOn (fderiv ℝ G) O := hG.continuousOn_fderiv_of_isOpen hO (by simp)
  exact h.clm_apply continuousOn_const

/-- **Implicit function theorem** for `G(p, θ) = G(p₀, θ₀)`, `p ∈ E`, `θ ∈ ℝ`, where `∂_θ G(p₀, θ₀) ≠ 0`. -/
theorem exists_implicit_E {G : E × ℝ → ℝ} {O : Set (E × ℝ)} (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
    {p₀ : E} {θ₀ : ℝ} (h0 : (p₀, θ₀) ∈ O) (hne : pz G (p₀, θ₀) ≠ 0) :
    ∃ φ : E → ℝ, ContDiffAt ℝ ∞ φ p₀ ∧ φ p₀ = θ₀ ∧ ∀ᶠ p in 𝓝 p₀, G (p, φ p) = G (p₀, θ₀) := by
  have cdf : ContDiffAt ℝ ∞ G (p₀, θ₀) := hG.contDiffAt (hO.mem_nhds h0)
  have if₂ : (fderiv ℝ G (p₀, θ₀) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne), ?_⟩
    apply ContinuousLinearMap.ext_ring
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0,
      one_mul]
    simp [pz]
  refine ⟨cdf.implicitFunction (by simp) if₂, cdf.contDiffAt_implicitFunction (by simp) if₂,
    cdf.implicitFunction_apply_self (by simp) if₂, ?_⟩
  filter_upwards [cdf.eventually_apply_implicitFunction (by simp) if₂] with p hp
  exact hp

open scoped Classical in
/-- The root of `G(p, ·)` in the window `[c(p) − ρ, c(p) + ρ]` (junk `c(p)` if there is none). -/
def windowRoot (G : E × ℝ → ℝ) (c : E → ℝ) (ρ : ℝ) (p : E) : ℝ :=
  if h : ∃ θ ∈ Icc (c p - ρ) (c p + ρ), G (p, θ) = 0 then h.choose else c p

/-- **A smooth root near a compact set.** Let `G` be `C^∞` on an open `O ⊆ E × ℝ`, `K ⊆ E` compact and `c : E → ℝ`
continuous with `(p, c p) ∈ O`, `G(p, c p) = 0` and `∂_θ G(p, c p) > 0` for `p ∈ K`. Then there are an open `W ⊇ K`, a
radius `ρ > 0` and `Θ` `C^∞` on `W` with `G(p, Θ p) = 0`, `|Θ p − c p| < ρ` on `W`, `Θ = c` on `K`, and `Θ p` is the
only root of `G(p, ·)` in `[c p − ρ, c p + ρ]` for `p ∈ W`. -/
theorem window_root {G : E × ℝ → ℝ} {O : Set (E × ℝ)} (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
    {K : Set E} (hK : IsCompact K) {c : E → ℝ} (hc : Continuous c)
    (hKO : ∀ p ∈ K, (p, c p) ∈ O) (hroot : ∀ p ∈ K, G (p, c p) = 0)
    (hpos : ∀ p ∈ K, 0 < pz G (p, c p)) :
    ∃ (W : Set E) (Θ : E → ℝ) (ρ : ℝ), IsOpen W ∧ K ⊆ W ∧ 0 < ρ ∧ ContDiffOn ℝ ∞ Θ W ∧
      (∀ p ∈ W, (p, Θ p) ∈ O ∧ G (p, Θ p) = 0 ∧ |Θ p - c p| < ρ) ∧
      (∀ p ∈ W, ∀ θ, |θ - c p| ≤ ρ → G (p, θ) = 0 → θ = Θ p) ∧ (∀ p ∈ K, Θ p = c p) := by
  -- the open set where `∂_θ G > 0`, and a uniform thickening of the graph of `c` over `K` inside it
  set U₁ : Set (E × ℝ) := O ∩ pz G ⁻¹' Ioi 0 with hU₁
  have hU₁o : IsOpen U₁ := (continuousOn_pz hO hG).isOpen_inter_preimage hO isOpen_Ioi
  have hgc : Continuous fun p : E => ((p, c p) : E × ℝ) := continuous_id.prodMk hc
  have hK' : IsCompact ((fun p : E => ((p, c p) : E × ℝ)) '' K) := hK.image hgc
  have hK'U : (fun p : E => ((p, c p) : E × ℝ)) '' K ⊆ U₁ := by
    rintro _ ⟨p, hp, rfl⟩; exact ⟨hKO p hp, hpos p hp⟩
  obtain ⟨r, hr, hthick⟩ := hK'.exists_thickening_subset_open hU₁o hK'U
  set ρ : ℝ := r / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  -- `W₁`: points within `ρ` of `K`, with `c` within `ρ`
  set W₁ : Set E := {p | ∃ p' ∈ K, dist p p' < ρ ∧ |c p - c p'| < ρ} with hW₁
  have hW₁o : IsOpen W₁ := by
    rw [isOpen_iff_forall_mem_open]
    rintro p ⟨p', hp', h1, h2⟩
    refine ⟨ball p' ρ ∩ c ⁻¹' ball (c p') ρ, ?_, isOpen_ball.inter (isOpen_ball.preimage hc), ?_⟩
    · rintro q ⟨hq1, hq2⟩
      exact ⟨p', hp', hq1, by simpa [Real.dist_eq] using hq2⟩
    · exact ⟨h1, by simpa [Real.dist_eq] using h2⟩
  have hKW₁ : K ⊆ W₁ := fun p hp => ⟨p, hp, by simp [hρ0], by simp [hρ0]⟩
  -- the window around `c p` lies in `U₁` for `p ∈ W₁`
  have hwin : ∀ p ∈ W₁, ∀ θ, |θ - c p| ≤ ρ → (p, θ) ∈ U₁ := by
    rintro p ⟨p', hp', h1, h2⟩ θ hθ
    apply hthick
    rw [mem_thickening_iff]
    refine ⟨(p', c p'), ⟨p', hp', rfl⟩, ?_⟩
    rw [Prod.dist_eq]
    refine max_lt (by linarith) ?_
    rw [Real.dist_eq]
    calc |θ - c p'| = |(θ - c p) + (c p - c p')| := by ring_nf
      _ ≤ |θ - c p| + |c p - c p'| := abs_add_le _ _
      _ < r := by linarith
  have hdiff : ∀ q ∈ U₁, DifferentiableAt ℝ G q := fun q hq =>
    (hG.contDiffAt (hO.mem_nhds hq.1)).differentiableAt (by simp)
  -- strict monotonicity in the window
  have hmono : ∀ p ∈ W₁, StrictMonoOn (fun z => G (p, z)) (Icc (c p - ρ) (c p + ρ)) := by
    intro p hp
    have hin : ∀ z ∈ Icc (c p - ρ) (c p + ρ), (p, z) ∈ U₁ := fun z hz =>
      hwin p hp z (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun z hz => (hasDerivAt_slice (hdiff _ (hin z hz))).continuousAt.continuousWithinAt
    · intro z hz
      have hz' := interior_subset hz
      rw [(hasDerivAt_slice (hdiff _ (hin z hz'))).deriv]
      exact (hin z hz').2
  have hcontW : ∀ p ∈ W₁, ContinuousOn (fun z => G (p, z)) (Icc (c p - ρ) (c p + ρ)) := by
    intro p hp z hz
    exact (hasDerivAt_slice (hdiff _ (hwin p hp z (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)))).continuousAt.continuousWithinAt
  -- the ends of the window
  have hGc : ContinuousOn G O := hG.continuousOn
  have hm_c : ContinuousOn (fun p => G (p, c p - ρ)) W₁ :=
    hGc.comp (continuous_id.prodMk (hc.sub continuous_const)).continuousOn fun p hp =>
      (hwin p hp _ (by rw [show c p - ρ - c p = -ρ by ring, abs_neg, abs_of_pos hρ0])).1
  have hp_c : ContinuousOn (fun p => G (p, c p + ρ)) W₁ :=
    hGc.comp (continuous_id.prodMk (hc.add continuous_const)).continuousOn fun p hp =>
      (hwin p hp _ (by rw [show c p + ρ - c p = ρ by ring, abs_of_pos hρ0])).1
  set W₂ : Set E := W₁ ∩ (fun p => G (p, c p - ρ)) ⁻¹' Iio 0 with hW₂
  have hW₂o : IsOpen W₂ := hm_c.isOpen_inter_preimage hW₁o isOpen_Iio
  set W : Set E := W₂ ∩ (fun p => G (p, c p + ρ)) ⁻¹' Ioi 0 with hW
  have hWo : IsOpen W := (hp_c.mono inter_subset_left).isOpen_inter_preimage hW₂o isOpen_Ioi
  have hWW₁ : W ⊆ W₁ := fun p hp => hp.1.1
  have hKW : K ⊆ W := by
    intro p hp
    have hp1 := hKW₁ hp
    have hle : c p - ρ < c p := by linarith
    have hle' : c p < c p + ρ := by linarith
    have hm := hmono p hp1
    refine ⟨⟨hp1, ?_⟩, ?_⟩
    · show G (p, c p - ρ) < 0
      have := hm ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ hle
      simp only at this; rw [hroot p hp] at this; exact this
    · show 0 < G (p, c p + ρ)
      have := hm ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ hle'
      simp only at this; rw [hroot p hp] at this; exact this
  -- existence, uniqueness and location of the root on `W`
  have hex : ∀ p ∈ W, ∃ θ ∈ Icc (c p - ρ) (c p + ρ), G (p, θ) = 0 := by
    intro p hp
    have h := intermediate_value_Icc (show c p - ρ ≤ c p + ρ by linarith) (hcontW p (hWW₁ hp))
    exact h ⟨hp.1.2.le, hp.2.le⟩
  have hspec : ∀ p ∈ W, windowRoot G c ρ p ∈ Icc (c p - ρ) (c p + ρ) ∧ G (p, windowRoot G c ρ p) = 0 := by
    intro p hp
    unfold windowRoot
    rw [dif_pos (hex p hp)]
    exact (hex p hp).choose_spec
  have huniq : ∀ p ∈ W, ∀ θ, |θ - c p| ≤ ρ → G (p, θ) = 0 → θ = windowRoot G c ρ p := by
    intro p hp θ hθ hG0
    have hθI : θ ∈ Icc (c p - ρ) (c p + ρ) := ⟨by linarith [(abs_le.1 hθ).1], by linarith [(abs_le.1 hθ).2]⟩
    exact (hmono p (hWW₁ hp)).injOn hθI (hspec p hp).1
      (show G (p, θ) = G (p, windowRoot G c ρ p) by rw [hG0, (hspec p hp).2])
  have hin : ∀ p ∈ W, |windowRoot G c ρ p - c p| < ρ := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hspec p hp
    rw [abs_lt]
    refine ⟨lt_of_le_of_ne (by linarith) fun h => ?_, lt_of_le_of_ne (by linarith) fun h => ?_⟩
    · have : windowRoot G c ρ p = c p - ρ := by linarith
      have h4 : G (p, c p - ρ) < 0 := hp.1.2
      rw [← this, h3] at h4; exact lt_irrefl _ h4
    · have : windowRoot G c ρ p = c p + ρ := by linarith
      have h4 : 0 < G (p, c p + ρ) := hp.2
      rw [← this, h3] at h4; exact lt_irrefl _ h4
  have hOmem : ∀ p ∈ W, (p, windowRoot G c ρ p) ∈ O := fun p hp =>
    (hwin p (hWW₁ hp) _ (hin p hp).le).1
  -- smoothness: the root agrees near each point with an implicit function
  have hsmooth : ContDiffOn ℝ ∞ (windowRoot G c ρ) W := by
    intro p₀ hp₀
    have hne : pz G (p₀, windowRoot G c ρ p₀) ≠ 0 :=
      (hwin p₀ (hWW₁ hp₀) _ (hin p₀ hp₀).le).2.ne'
    obtain ⟨φ, hφ, hφ0, hφG⟩ := exists_implicit_E hO hG (hOmem p₀ hp₀) hne
    rw [(hspec p₀ hp₀).2] at hφG
    have hφc : ContinuousAt (fun p => |φ p - c p|) p₀ := (hφ.continuousAt.sub hc.continuousAt).abs
    have hclose : ∀ᶠ p in 𝓝 p₀, |φ p - c p| < ρ := by
      have h0 : |φ p₀ - c p₀| < ρ := by rw [hφ0]; exact hin p₀ hp₀
      exact hφc.eventually (isOpen_Iio.mem_nhds h0)
    have hev : windowRoot G c ρ =ᶠ[𝓝 p₀] φ := by
      filter_upwards [hWo.mem_nhds hp₀, hφG, hclose] with p hpW hpG hpc
      exact (huniq p hpW (φ p) hpc.le hpG).symm
    exact (hφ.congr_of_eventuallyEq hev).contDiffWithinAt
  refine ⟨W, windowRoot G c ρ, ρ, hWo, hKW, hρ0, hsmooth, fun p hp => ⟨hOmem p hp, (hspec p hp).2, hin p hp⟩,
    huniq, fun p hp => ?_⟩
  exact (huniq p (hKW hp) (c p) (by simp [hρ0.le]) (hroot p hp)).symm

end CWFlow.Hairclip.Lift
