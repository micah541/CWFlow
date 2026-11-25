import CWFlow.Hairclip.Chart.ArcPersist

/-!
# Extension and persistence of monotone arcs (WP-6)

Continuation of `ArcPersist.lean`: the uniform step `MonoArc.step`, the one-step extension `MonoArc.extend` and
the persistence `MonoArc.persist` (generic form of Lemma O2, `author_items.tex` l.134–136).
-/

open Set Filter Topology Real Metric CWFlow.Curve
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Chart

variable {F : ℝ × ℝ → ℝ} {A B : ℝ}

/-- The uniform step length `min (c/(4(M₃+1))) (cδ/(8(M₁+1)))`, `δ = c/(4(M₂+1))`. -/
def stepLen (c M1 M2 M3 : ℝ) : ℝ := min (c / (4 * (M3 + 1))) (c * (c / (4 * (M2 + 1))) / (8 * (M1 + 1)))

theorem stepLen_pos {c M1 M2 M3 : ℝ} (hc : 0 < c) (h1 : 0 ≤ M1) (h2 : 0 ≤ M2) (h3 : 0 ≤ M3) :
    0 < stepLen c M1 M2 M3 := by
  unfold stepLen
  apply lt_min <;> positivity

theorem slice_t {G : ℝ × ℝ → ℝ} {t u : ℝ} (h : DifferentiableAt ℝ G (t, u)) :
    DifferentiableAt ℝ (fun s => G (s, u)) t :=
  h.comp t (differentiableAt_id.prodMk (differentiableAt_const _))

theorem slice_u {G : ℝ × ℝ → ℝ} {t u : ℝ} (h : DifferentiableAt ℝ G (t, u)) :
    DifferentiableAt ℝ (fun v => G (t, v)) u :=
  h.comp u ((differentiableAt_const _).prodMk differentiableAt_id)

/-- **Uniform step.** An arc at time `t₀` with `∂_u F ≥ c` on `[a₀, b₀]` extends to `[t₀, min (t₀ + ε) tb]`,
`ε = stepLen c M₁ M₂ M₃`. -/
theorem MonoArc.step {V : Set (ℝ × ℝ)} (hV : IsOpen V) {ta tb : ℝ} (hsub : Icc ta tb ×ˢ univ ⊆ V)
    (hF : ContDiffOn ℝ ∞ F V) {c M1 M2 M3 : ℝ} (hc : 0 < c) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3)
    (b1 : ∀ t ∈ Icc ta tb, ∀ u, |pt F (t, u)| ≤ M1) (b2 : ∀ t ∈ Icc ta tb, ∀ u, |pθ (pθ F) (t, u)| ≤ M2)
    (b3 : ∀ t ∈ Icc ta tb, ∀ u, |pt (pθ F) (t, u)| ≤ M3)
    {t₀ a₀ b₀ : ℝ} (ht₀ : t₀ ∈ Icc ta tb) (hab : a₀ ≤ b₀) (hA : F (t₀, a₀) = A) (hB : F (t₀, b₀) = B)
    (hpos : ∀ u ∈ Icc a₀ b₀, c ≤ pθ F (t₀, u)) :
    ∃ um up : ℝ → ℝ, MonoArc F A B t₀ (min (t₀ + stepLen c M1 M2 M3) tb) um up ∧ um t₀ = a₀ ∧
      up t₀ = b₀ := by
  classical
  set δ := c / (4 * (M2 + 1)) with hδ
  set ε := stepLen c M1 M2 M3 with hε
  have hδpos : 0 < δ := by positivity
  have hεpos : 0 < ε := stepLen_pos hc hM1 hM2 hM3
  have hε1 : ε ≤ c / (4 * (M3 + 1)) := min_le_left _ _
  have hε2 : ε ≤ c * δ / (8 * (M1 + 1)) := min_le_right _ _
  have hM2δ : M2 * δ ≤ c / 4 := by
    calc M2 * δ ≤ (M2 + 1) * δ := by nlinarith
      _ = c / 4 := by rw [hδ]; field_simp
  have hM3ε : M3 * ε ≤ c / 4 := by
    calc M3 * ε ≤ (M3 + 1) * ε := by nlinarith
      _ ≤ (M3 + 1) * (c / (4 * (M3 + 1))) := by gcongr
      _ = c / 4 := by field_simp
  have hM1ε : M1 * ε ≤ c * δ / 8 := by
    calc M1 * ε ≤ (M1 + 1) * ε := by nlinarith
      _ ≤ (M1 + 1) * (c * δ / (8 * (M1 + 1))) := by gcongr
      _ = c * δ / 8 := by field_simp
  set t₁ := min (t₀ + ε) tb with ht₁
  have ht₀t₁ : t₀ ≤ t₁ := le_min (by linarith) ht₀.2
  have hT : ∀ t ∈ Icc t₀ t₁, t ∈ Icc ta tb := fun t ht =>
    ⟨ht₀.1.trans ht.1, ht.2.trans (min_le_right _ _)⟩
  have hTε : ∀ t ∈ Icc t₀ t₁, |t - t₀| ≤ ε := fun t ht => by
    rw [abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2, min_le_left (t₀ + ε) tb]
  set D := Icc (a₀ - δ) (b₀ + δ) with hD
  have hdF : ∀ t ∈ Icc ta tb, ∀ u, DifferentiableAt ℝ F (t, u) := fun t ht u =>
    (hF.contDiffAt (hV.mem_nhds (hsub ⟨ht, trivial⟩))).differentiableAt (by simp)
  have hpF := contDiffOn_pθ hV hF
  have hdpF : ∀ t ∈ Icc ta tb, ∀ u, DifferentiableAt ℝ (pθ F) (t, u) := fun t ht u =>
    (hpF.contDiffAt (hV.mem_nhds (hsub ⟨ht, trivial⟩))).differentiableAt (by simp)
  -- mean value estimates
  have mvtF : ∀ t ∈ Icc t₀ t₁, ∀ u, |F (t, u) - F (t₀, u)| ≤ M1 * ε := by
    intro t ht u
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s => F (s, u)) (s := Icc ta tb)
      (fun s hs => slice_t (hdF s hs u)) (fun s hs => by rw [Real.norm_eq_abs]; exact b1 s hs u)
      (convex_Icc ta tb) ht₀ (hT t ht)
    simp only [Real.norm_eq_abs] at h
    calc |F (t, u) - F (t₀, u)| ≤ M1 * |t - t₀| := h
      _ ≤ M1 * ε := by gcongr; exact hTε t ht
  have mvtP : ∀ t ∈ Icc t₀ t₁, ∀ u, |pθ F (t, u) - pθ F (t₀, u)| ≤ c / 4 := by
    intro t ht u
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s => pθ F (s, u)) (s := Icc ta tb)
      (fun s hs => slice_t (hdpF s hs u)) (fun s hs => by rw [Real.norm_eq_abs]; exact b3 s hs u)
      (convex_Icc ta tb) ht₀ (hT t ht)
    simp only [Real.norm_eq_abs] at h
    calc |pθ F (t, u) - pθ F (t₀, u)| ≤ M3 * |t - t₀| := h
      _ ≤ M3 * ε := by gcongr; exact hTε t ht
      _ ≤ c / 4 := hM3ε
  have mvtPu : ∀ u v, |pθ F (t₀, u) - pθ F (t₀, v)| ≤ M2 * |u - v| := by
    intro u v
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun w => pθ F (t₀, w)) (s := univ)
      (fun w _ => slice_u (hdpF t₀ ht₀ w)) (fun w _ => by rw [Real.norm_eq_abs]; exact b2 t₀ ht₀ w)
      convex_univ (mem_univ v) (mem_univ u)
    simpa only [Real.norm_eq_abs] using h
  -- positivity of `∂_u F` on `[t₀, t₁] × D`
  have hP : ∀ t ∈ Icc t₀ t₁, ∀ u ∈ D, c / 2 ≤ pθ F (t, u) := by
    intro t ht u hu
    set u' := max a₀ (min u b₀)
    have hu' : u' ∈ Icc a₀ b₀ := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    have e1 : u' ≤ u + δ := max_le (by linarith [hu.1]) (by linarith [min_le_left u b₀])
    have e2 : u - δ ≤ u' := le_trans (le_min (by linarith) (by linarith [hu.2])) (le_max_right _ _)
    have hdist : |u - u'| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
    have h1 := abs_le.1 (mvtP t ht u)
    have h2 := abs_le.1 ((mvtPu u u').trans (mul_le_mul_of_nonneg_left hdist hM2))
    have h3 := hpos u' hu'
    linarith [h1.1, h2.1]
  have hmono : ∀ t ∈ Icc t₀ t₁, StrictMonoOn (fun u => F (t, u)) D := fun t ht =>
    strictMonoOn_slice fun u hu => by linarith [hP t ht u hu]
  have ht₀T : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, ht₀t₁⟩
  have hlow : ∀ x ∈ D, ∀ y ∈ D, x ≤ y → c / 2 * (y - x) ≤ F (t₀, y) - F (t₀, x) := by
    apply Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc _ _)
    · exact fun u _ => (slice_u (hdF t₀ ht₀ u)).continuousAt.continuousWithinAt
    · exact fun u _ => (slice_u (hdF t₀ ht₀ u)).differentiableWithinAt
    · exact fun u hu => hP t₀ ht₀T u (interior_subset hu)
  have mD : ∀ u, a₀ - δ ≤ u → u ≤ b₀ + δ → u ∈ D := fun u h1 h2 => ⟨h1, h2⟩
  -- the values at `e ± δ`
  have hside : ∀ e C0, e - δ ∈ D → e ∈ D → e + δ ∈ D → F (t₀, e) = C0 → ∀ t ∈ Icc t₀ t₁,
      F (t, e - δ) < C0 ∧ C0 < F (t, e + δ) := by
    intro e C0 hm he hp hFe t ht
    have l1 := hlow (e - δ) hm e he (by linarith)
    have l2 := hlow e he (e + δ) hp (by linarith)
    have m1 := abs_le.1 (mvtF t ht (e - δ))
    have m2 := abs_le.1 (mvtF t ht (e + δ))
    have hcd : 0 < c * δ := mul_pos hc hδpos
    constructor <;> nlinarith
  -- roots
  have root : ∀ t ∈ Icc t₀ t₁, ∀ e C0 : ℝ, F (t, e - δ) < C0 → C0 < F (t, e + δ) →
      ∃ u ∈ Ioo (e - δ) (e + δ), F (t, u) = C0 := by
    intro t ht e C0 hl hr
    have hcont : ContinuousOn (fun u => F (t, u)) (Icc (e - δ) (e + δ)) := fun u _ =>
      (slice_u (hdF t (hT t ht) u)).continuousAt.continuousWithinAt
    obtain ⟨u, hu, hFu⟩ := intermediate_value_Icc (by linarith : e - δ ≤ e + δ) hcont ⟨hl.le, hr.le⟩
    refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, hFu⟩
    · intro h
      rw [h] at hl
      exact absurd hFu (ne_of_lt hl)
    · intro h
      rw [← h] at hr
      exact absurd hFu (ne_of_gt hr)
  have sA := hside a₀ A (mD _ le_rfl (by linarith)) (mD _ (by linarith) (by linarith))
    (mD _ (by linarith) (by linarith)) hA
  have sB := hside b₀ B (mD _ (by linarith) (by linarith)) (mD _ (by linarith) (by linarith))
    (mD _ (by linarith) le_rfl) hB
  let um : ℝ → ℝ := fun t => if h : ∃ u ∈ Ioo (a₀ - δ) (a₀ + δ), F (t, u) = A then h.choose else a₀
  let up : ℝ → ℝ := fun t => if h : ∃ u ∈ Ioo (b₀ - δ) (b₀ + δ), F (t, u) = B then h.choose else b₀
  have hum : ∀ t ∈ Icc t₀ t₁, um t ∈ Ioo (a₀ - δ) (a₀ + δ) ∧ F (t, um t) = A := by
    intro t ht
    have h := root t ht a₀ A (sA t ht).1 (sA t ht).2
    simp only [um, dif_pos h]
    exact h.choose_spec
  have hup : ∀ t ∈ Icc t₀ t₁, up t ∈ Ioo (b₀ - δ) (b₀ + δ) ∧ F (t, up t) = B := by
    intro t ht
    have h := root t ht b₀ B (sB t ht).1 (sB t ht).2
    simp only [up, dif_pos h]
    exact h.choose_spec
  have humD : ∀ t ∈ Icc t₀ t₁, um t ∈ Ioo (a₀ - δ) (b₀ + δ) := fun t ht =>
    ⟨(hum t ht).1.1, by linarith [(hum t ht).1.2]⟩
  have hupD : ∀ t ∈ Icc t₀ t₁, up t ∈ Ioo (a₀ - δ) (b₀ + δ) := fun t ht =>
    ⟨by linarith [(hup t ht).1.1], (hup t ht).1.2⟩
  have hFcont : ContinuousOn F (Icc t₀ t₁ ×ˢ D) := fun q hq =>
    (hdF q.1 (hT q.1 hq.1) q.2).continuousAt.continuousWithinAt
  have hAB : A ≤ B := by
    rw [← hA, ← hB]
    exact (hmono t₀ ht₀T).monotoneOn (mD _ (by linarith) (by linarith)) (mD _ (by linarith) (by linarith)) hab
  refine ⟨um, up, ⟨continuousOn_root hFcont hmono humD fun t ht => (hum t ht).2,
    continuousOn_root hFcont hmono hupD fun t ht => (hup t ht).2, ?_, ?_, fun t ht => (hum t ht).2,
    fun t ht => (hup t ht).2⟩, ?_, ?_⟩
  · intro t ht
    refine ((hmono t ht).le_iff_le (Ioo_subset_Icc_self (humD t ht)) (Ioo_subset_Icc_self (hupD t ht))).1 ?_
    show F (t, um t) ≤ F (t, up t)
    rw [(hum t ht).2, (hup t ht).2]
    exact hAB
  · intro t ht u hu
    have huD : u ∈ D := ⟨by linarith [(humD t ht).1, hu.1], by linarith [(hupD t ht).2, hu.2]⟩
    linarith [hP t ht u huD]
  · exact (hmono t₀ ht₀T).injOn (Ioo_subset_Icc_self (humD t₀ ht₀T)) (mD _ (by linarith) (by linarith))
      (by show F (t₀, um t₀) = F (t₀, a₀); rw [(hum t₀ ht₀T).2, hA])
  · exact (hmono t₀ ht₀T).injOn (Ioo_subset_Icc_self (hupD t₀ ht₀T)) (mD _ (by linarith) (by linarith))
      (by show F (t₀, up t₀) = F (t₀, b₀); rw [(hup t₀ ht₀T).2, hB])

/-- **Extension.** An arc on `[ta, s]`, `s < tb`, extends to `[ta, s']` for some `s' ∈ (s, tb]`. -/
theorem MonoArc.extend {V : Set (ℝ × ℝ)} (hV : IsOpen V) {ta s tb : ℝ} (hts : ta ≤ s) (hstb : s < tb)
    (hsub : Icc ta tb ×ˢ univ ⊆ V) (hF : ContDiffOn ℝ ∞ F V) (hper : ∀ t u, F (t, u + 2 * π) = F (t, u))
    {um up : ℝ → ℝ} (hJ : MonoArc F A B ta s um up) :
    ∃ s' ∈ Ioc s tb, ∃ um' up' : ℝ → ℝ, MonoArc F A B ta s' um' up' ∧
      ∀ t ∈ Icc ta s, um' t = um t ∧ up' t = up t := by
  obtain ⟨M1, M2, M3, h1, h2, h3, b1, b2, b3⟩ := exists_bounds hV hsub hF hper
  have hsI : s ∈ Icc ta s := ⟨hts, le_rfl⟩
  have hcont : ContinuousOn (fun u => pθ F (s, u)) (Icc (um s) (up s)) :=
    (contDiffOn_pθ hV hF).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun u _ => hsub ⟨⟨hts, hstb.le⟩, trivial⟩
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (hJ.le s hsI)) hcont
  have hc : 0 < pθ F (s, u₀) := hJ.pos s hsI u₀ hu₀
  obtain ⟨um2, up2, hJ2, hm2, hp2⟩ := MonoArc.step hV hsub hF hc h1 h2 h3 b1 b2 b3 ⟨hts, hstb.le⟩
    (hJ.le s hsI) (hJ.left s hsI) (hJ.right s hsI) fun u hu => isMinOn_iff.1 hmin u hu
  have hε := stepLen_pos hc h1 h2 h3
  refine ⟨_, ⟨lt_min (by linarith) hstb, min_le_right _ _⟩, _, _,
    hJ.glue hJ2 hts (le_min (by linarith) hstb.le) hm2 hp2, fun t ht => ?_⟩
  simp [ht.2]

/-- **Persistence.** If `∂_u F ≥ c > 0` on `J(s)` for every arc from `J(ta) = [a, b]` on any `[ta, s] ⊆ [ta, tb]`,
then there is an arc from `J(ta)` on all of `[ta, tb]`. -/
theorem MonoArc.persist {V : Set (ℝ × ℝ)} (hV : IsOpen V) {ta tb : ℝ} (htab : ta ≤ tb)
    (hsub : Icc ta tb ×ˢ univ ⊆ V) (hF : ContDiffOn ℝ ∞ F V) (hper : ∀ t u, F (t, u + 2 * π) = F (t, u))
    {a b c : ℝ} (hc : 0 < c) (h0 : MonoArc F A B ta ta (fun _ => a) (fun _ => b))
    (hpos : ∀ s ∈ Icc ta tb, ∀ um up : ℝ → ℝ, MonoArc F A B ta s um up → um ta = a → up ta = b →
      ∀ u ∈ Icc (um s) (up s), c ≤ pθ F (s, u)) :
    ∃ um up : ℝ → ℝ, MonoArc F A B ta tb um up ∧ um ta = a ∧ up ta = b := by
  obtain ⟨M1, M2, M3, h1, h2, h3, b1, b2, b3⟩ := exists_bounds hV hsub hF hper
  set ε := stepLen c M1 M2 M3 with hεdef
  have hε := stepLen_pos hc h1 h2 h3
  have key : ∀ n : ℕ, ∃ um up : ℝ → ℝ, MonoArc F A B ta (min (ta + n * ε) tb) um up ∧ um ta = a ∧
      up ta = b := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => a, fun _ => b, ?_, rfl, rfl⟩
      simpa [min_eq_left htab] using h0
    | succ n ih =>
      obtain ⟨um, up, hJ, hma, hpa⟩ := ih
      set s := min (ta + n * ε) tb with hs
      have hn0 : (0 : ℝ) ≤ n * ε := by positivity
      have hts : ta ≤ s := le_min (by linarith) htab
      have hsI : s ∈ Icc ta tb := ⟨hts, min_le_right _ _⟩
      have hsI' : s ∈ Icc ta s := ⟨hts, le_rfl⟩
      rcases min_cases (ta + n * ε) tb with ⟨hmin, hle⟩ | ⟨hmin, hle⟩
      · -- `s = ta + nε < tb` or `= tb`
        by_cases hst : s = tb
        · refine ⟨um, up, ?_, hma, hpa⟩
          have : min (ta + ((n + 1 : ℕ) : ℝ) * ε) tb = s := by
            rw [hst]; apply min_eq_right; push_cast; nlinarith
          rw [this]; exact hJ
        have hslt : s < tb := lt_of_le_of_ne (min_le_right _ _) hst
        obtain ⟨um2, up2, hJ2, hm2, hp2⟩ := MonoArc.step hV hsub hF hc h1 h2 h3 b1 b2 b3 hsI
          (hJ.le s hsI') (hJ.left s hsI') (hJ.right s hsI') (hpos s hsI um up hJ hma hpa)
        have hglue := hJ.glue hJ2 hts (le_min (by linarith) hslt.le) hm2 hp2
        have e : min (s + stepLen c M1 M2 M3) tb = min (ta + ((n + 1 : ℕ) : ℝ) * ε) tb := by
          rw [hs, hmin]; congr 1; push_cast; ring
        refine ⟨_, _, e ▸ hglue, ?_, ?_⟩
        · simp [hts, hma]
        · simp [hts, hpa]
      · refine ⟨um, up, ?_, hma, hpa⟩
        have : min (ta + ((n + 1 : ℕ) : ℝ) * ε) tb = s := by
          rw [hs, hmin]; apply min_eq_right; push_cast; nlinarith
        rw [this]; exact hJ
  obtain ⟨n, hn⟩ := exists_nat_ge ((tb - ta) / ε)
  obtain ⟨um, up, hJ, hma, hpa⟩ := key n
  have : min (ta + n * ε) tb = tb := min_eq_right (by rw [div_le_iff₀ hε] at hn; linarith)
  rw [this] at hJ
  exact ⟨um, up, hJ, hma, hpa⟩

end CWFlow.Hairclip.Chart
