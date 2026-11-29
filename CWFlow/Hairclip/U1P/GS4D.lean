import CWFlow.Hairclip.U1P.GS4C

/-!
# WP-19: GS-4 for frame points (`gs_limit_frame`)

Records `writeup/lean_wp/WP19/`. If `q_n → q*` with `t* ∈ I`, `λ* ≠ 0` and (GS) holds for `Γ_{q_n}`, then (GS) holds
for `Γ_{q*}` (`GS_lemma_v44.tex`, GS:lem:boot "Closed"; `U1_regularity_v44.tex:157`). The `C¹` convergence
`Γ_{q_n} → Γ_{q*}` uniformly on `ℝ` comes from uniform continuity of `Γ` and `∂_θΓ` on the compact
`closedBall q* r × [0, 2π]` and periodicity in `θ` (`IsCDF.periodic`).
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp Lift

theorem frameFam_periodic {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ) (q : ℝ × ℝ × ℝ) (θ : ℝ) :
    frameFam γ (q, θ + 2 * Real.pi) = frameFam γ (q, θ) := by
  simp only [frameFam, hγ.periodic]

theorem deriv_frameFam_periodic {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ) (q : ℝ × ℝ × ℝ) (θ : ℝ) :
    deriv (fun θ' => frameFam γ (q, θ')) (θ + 2 * Real.pi) = deriv (fun θ' => frameFam γ (q, θ')) θ := by
  set f : ℝ → ℂ := fun θ' => frameFam γ (q, θ') with hf
  have hf' : f = fun y => f (y + 2 * Real.pi) := funext fun y => (frameFam_periodic hγ q y).symm
  show deriv f (θ + 2 * Real.pi) = deriv f θ
  conv_rhs => rw [hf']
  rw [deriv_comp_add_const]

theorem frameFam_slice_hasDerivAt {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ) {q : ℝ × ℝ × ℝ}
    (hq : q.1 ∈ I ∧ q.2.1 ≠ 0) (θ : ℝ) :
    HasDerivAt (fun θ' => frameFam γ (q, θ')) (pzF (frameFam γ) (q, θ)) θ := by
  obtain ⟨hDo, hDs⟩ := frameFam_smooth hγ
  exact hasDerivAt_sliceF ((hDs.contDiffAt (hDo.mem_nhds (show (q, θ) ∈ frameDom I from hq))).differentiableAt
    (by simp))

/-- **GS-4 for frame points.** -/
theorem gs_limit_frame (S : Shrinker) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} (hγ : IsCDF I γ)
    (hsym : SymAbout I γ θtip) {q : ℕ → ℝ × ℝ × ℝ} {qs : ℝ × ℝ × ℝ} (hq : Tendsto q atTop (𝓝 qs))
    (hI : qs.1 ∈ I) (hl : qs.2.1 ≠ 0) (hGS : ∀ n, GS S (fun θ => frameFam γ (q n, θ)) θtip) :
    GS S (fun θ => frameFam γ (qs, θ)) θtip := by
  obtain ⟨hDo, hDs⟩ := frameFam_smooth hγ
  set D' : Set (ℝ × ℝ × ℝ) := {p | p.1 ∈ I ∧ p.2.1 ≠ 0} with hD'
  have hD'o : IsOpen D' :=
    (hγ.isOpen.preimage continuous_fst).inter (isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const)
  have hsl : ∀ p ∈ D', ContDiff ℝ ∞ (fun θ => frameFam γ (p, θ)) := fun p hp =>
    contDiffOn_univ.1 (hDs.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun θ _ => (show (p, θ) ∈ frameDom I
      from hp))
  have hqs : qs ∈ D' := ⟨hI, hl⟩
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD'o qs hqs
  have hcb : closedBall qs (r / 2) ⊆ D' := (closedBall_subset_ball (half_lt_self hr)).trans hrD
  set K : Set ((ℝ × ℝ × ℝ) × ℝ) := closedBall qs (r / 2) ×ˢ Icc 0 (2 * Real.pi) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKD : K ⊆ frameDom I := fun p hp => hcb hp.1
  have huc1 := Metric.uniformContinuousOn_iff.1 (hKc.uniformContinuousOn_of_continuous (hDs.continuousOn.mono hKD))
  have huc2 := Metric.uniformContinuousOn_iff.1 (hKc.uniformContinuousOn_of_continuous
    ((continuousOn_pzF hDo hDs).mono hKD))
  have hder : ∀ p ∈ D', ∀ θ, deriv (fun θ' => frameFam γ (p, θ')) θ = pzF (frameFam γ) (p, θ) := fun p hp θ =>
    (frameFam_slice_hasDerivAt hγ hp θ).deriv
  refine gs_limit_curve S (hsl qs hqs) (frameFam_periodic hγ qs) (fun θ => ?_) (frameFam_tip_im hsym hI)
    (fun ε hε => ?_) hGS
  · -- regularity of the limit curve
    have h1 : HasDerivAt (fun θ' => γ (qs.1, θ')) (deriv (fun θ' => γ (qs.1, θ')) θ) θ :=
      (((hγ.smooth.contDiffAt (hγ.isOpen.prod isOpen_univ |>.mem_nhds ⟨hI, mem_univ _⟩)).comp θ
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun θ' => frameFam γ (qs, θ')) (deriv (fun θ' => γ (qs.1, θ')) θ / (qs.2.1 : ℂ)) θ := by
      have := (h1.sub_const (qs.2.2 : ℂ)).div_const (qs.2.1 : ℂ)
      simpa [frameFam] using this
    rw [h2.deriv]
    exact div_ne_zero (hγ.reg qs.1 hI θ) (by exact_mod_cast hl)
  · obtain ⟨η1, hη1, h1⟩ := huc1 ε hε
    obtain ⟨η2, hη2, h2⟩ := huc2 ε hε
    have hball : ball qs (min (r / 2) (min η1 η2)) ∈ 𝓝 qs := ball_mem_nhds _ (lt_min (by linarith) (lt_min hη1 hη2))
    filter_upwards [hq hball] with n hn
    have hn' : dist (q n) qs < min (r / 2) (min η1 η2) := hn
    have hqn : q n ∈ closedBall qs (r / 2) := (le_of_lt (lt_of_lt_of_le hn' (min_le_left _ _)))
    have hqD := hcb hqn
    have hmemK : ∀ p ∈ closedBall qs (r / 2), ∀ θ ∈ Icc 0 (2 * Real.pi), (p, θ) ∈ K := fun p hp θ hθ => ⟨hp, hθ⟩
    have hqsK : qs ∈ closedBall qs (r / 2) := mem_closedBall_self (by linarith)
    have hdist : ∀ θ, dist ((q n, θ) : (ℝ × ℝ × ℝ) × ℝ) (qs, θ) = dist (q n) qs := fun θ => by
      simp [Prod.dist_eq]
    refine ⟨(hsl _ hqD).differentiable (by simp), fun θ => ?_⟩
    have hp1 : Function.Periodic (fun θ => ‖frameFam γ (q n, θ) - frameFam γ (qs, θ)‖) (2 * Real.pi) := fun θ => by
      simp only [frameFam_periodic hγ]
    have hp2 : Function.Periodic (fun θ => ‖deriv (fun θ' => frameFam γ (q n, θ')) θ -
        deriv (fun θ' => frameFam γ (qs, θ')) θ‖) (2 * Real.pi) := fun θ => by
      simp only [deriv_frameFam_periodic hγ]
    obtain ⟨y1, hy1, e1⟩ := hp1.exists_mem_Ico₀ (by positivity) θ
    obtain ⟨y2, hy2, e2⟩ := hp2.exists_mem_Ico₀ (by positivity) θ
    refine ⟨?_, ?_⟩
    · rw [show ‖frameFam γ (q n, θ) - frameFam γ (qs, θ)‖ = ‖frameFam γ (q n, y1) - frameFam γ (qs, y1)‖ from e1]
      have := h1 _ (hmemK _ hqn y1 (Ico_subset_Icc_self hy1)) _ (hmemK _ hqsK y1 (Ico_subset_Icc_self hy1))
        (by rw [hdist]; exact lt_of_lt_of_le hn' ((min_le_right _ _).trans (min_le_left _ _)))
      rw [dist_eq_norm] at this; exact this.le
    · rw [show ‖deriv (fun θ' => frameFam γ (q n, θ')) θ - deriv (fun θ' => frameFam γ (qs, θ')) θ‖ =
        ‖deriv (fun θ' => frameFam γ (q n, θ')) y2 - deriv (fun θ' => frameFam γ (qs, θ')) y2‖ from e2,
        hder _ hqD, hder _ hqs]
      have := h2 _ (hmemK _ hqn y2 (Ico_subset_Icc_self hy2)) _ (hmemK _ hqsK y2 (Ico_subset_Icc_self hy2))
        (by rw [hdist]; exact lt_of_lt_of_le hn' ((min_le_right _ _).trans (min_le_right _ _)))
      rw [dist_eq_norm] at this; exact this.le

/-- info: 'CWFlow.Hairclip.U1P.gs_limit_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gs_limit_frame

end CWFlow.Hairclip.U1P
