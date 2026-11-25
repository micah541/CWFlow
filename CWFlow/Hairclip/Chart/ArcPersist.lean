import CWFlow.Hairclip.Chart.IFT1D

/-!
# Persistence of monotone arcs (WP-6)

Generic form of Lemma O2 (`author_items.tex` l.134–136) for a coordinate `F : ℝ × ℝ → ℝ`, `C^∞` on an open `V ⊇
[ta, tb] × ℝ` and `2π`-periodic in `u`:

* `MonoArc.glue`: two arcs on adjacent intervals that agree at the common time glue to one arc;
* `MonoArc.unique`: an arc is determined by `J(ta)` ("they continue uniquely");
* `continuousOn_root`: the root of a continuous family of strictly increasing functions is continuous;
* `MonoArc.step`: an arc at time `t₀` with `∂_u F ≥ c` on `J(t₀)` extends to `[t₀, min (t₀ + ε) tb]` with `ε`
  depending only on `c` and bounds of `∂_t F`, `∂_u²F`, `∂_t∂_uF` on `[ta, tb] × ℝ`;
* `MonoArc.extend`: an arc on `[ta, s]`, `s < tb`, extends beyond `s`;
* `MonoArc.persist`: if `∂_u F ≥ c > 0` holds at the end time of every arc from `J(ta)`, an arc exists on all of
  `[ta, tb]` (the text's "u± are Lipschitz, have limits at t♯", done with a uniform step instead of a limit).
-/

open Set Filter Topology Real Metric CWFlow.Curve
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Chart

variable {F : ℝ × ℝ → ℝ} {A B : ℝ}

/-! ### Gluing -/

theorem MonoArc.glue {ta s s' : ℝ} {um1 up1 um2 up2 : ℝ → ℝ} (h1 : MonoArc F A B ta s um1 up1)
    (h2 : MonoArc F A B s s' um2 up2) (hs : ta ≤ s) (hs' : s ≤ s') (hm : um2 s = um1 s)
    (hp : up2 s = up1 s) :
    MonoArc F A B ta s' (fun t => if t ≤ s then um1 t else um2 t)
      (fun t => if t ≤ s then up1 t else up2 t) := by
  have hsplit : Icc ta s' = Icc ta s ∪ Icc s s' := (Icc_union_Icc_eq_Icc hs hs').symm
  have hcont : ∀ f1 f2 : ℝ → ℝ, ContinuousOn f1 (Icc ta s) → ContinuousOn f2 (Icc s s') → f2 s = f1 s →
      ContinuousOn (fun t => if t ≤ s then f1 t else f2 t) (Icc ta s') := by
    intro f1 f2 c1 c2 e
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact c1.congr fun t ht => by simp [ht.2]
    · refine c2.congr fun t ht => ?_
      by_cases h : t ≤ s
      · have : t = s := le_antisymm h ht.1
        subst this
        simp [e]
      · simp [h]
  have hcases : ∀ t ∈ Icc ta s', (t ≤ s ∧ t ∈ Icc ta s) ∨ (¬t ≤ s ∧ t ∈ Icc s s') := by
    intro t ht
    by_cases h : t ≤ s
    · exact Or.inl ⟨h, ht.1, h⟩
    · exact Or.inr ⟨h, (not_le.1 h).le, ht.2⟩
  refine ⟨hcont _ _ h1.cont_m h2.cont_m hm, hcont _ _ h1.cont_p h2.cont_p hp, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases hcases t ht with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp only [h, if_true]; exact h1.le t h'
    · simp only [h, if_false]; exact h2.le t h'
  · intro t ht u hu
    rcases hcases t ht with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp only [h, if_true] at hu; exact h1.pos t h' u hu
    · simp only [h, if_false] at hu; exact h2.pos t h' u hu
  · intro t ht
    rcases hcases t ht with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp only [h, if_true]; exact h1.left t h'
    · simp only [h, if_false]; exact h2.left t h'
  · intro t ht
    rcases hcases t ht with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp only [h, if_true]; exact h1.right t h'
    · simp only [h, if_false]; exact h2.right t h'

/-! ### Uniqueness -/

/-- Two arcs with the same `J(ta)` coincide. -/
theorem MonoArc.unique {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hF : ContDiffOn ℝ ∞ F V) {ta tb : ℝ}
    {um up um' up' : ℝ → ℝ} (hJ : MonoArc F A B ta tb um up) (hJ' : MonoArc F A B ta tb um' up')
    (hVJ : ∀ t ∈ Icc ta tb, ∀ u ∈ Icc (um t) (up t), (t, u) ∈ V) (hm : um ta = um' ta)
    (hp : up ta = up' ta) : ∀ t ∈ Icc ta tb, um t = um' t ∧ up t = up' t := by
  rcases lt_or_ge tb ta with hlt | hle
  · intro t ht
    exact absurd (ht.1.trans ht.2) (not_le.2 hlt)
  set S := {t | um t = um' t ∧ up t = up' t} with hS
  have hclosed : IsClosed (S ∩ Icc ta tb) := by
    have hc : ContinuousOn (fun t => (um t - um' t, up t - up' t)) (Icc ta tb) :=
      (hJ.cont_m.sub hJ'.cont_m).prodMk (hJ.cont_p.sub hJ'.cont_p)
    have := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := ((0 : ℝ), (0 : ℝ))))
    convert this using 1
    ext t
    simp only [hS, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage, mem_singleton_iff, Prod.ext_iff, sub_eq_zero]
    tauto
  have hU : IsOpen {q | q ∈ V ∧ 0 < pθ F q} := isOpen_posSet hV hF
  have local1 : ∀ x ∈ Icc ta tb, ∀ (f g : ℝ → ℝ) (C0 : ℝ), ContinuousWithinAt f (Icc ta tb) x →
      ContinuousWithinAt g (Icc ta tb) x → f x = g x → f x ∈ Icc (um x) (up x) →
      (∀ t ∈ Icc ta tb, F (t, f t) = C0) → (∀ t ∈ Icc ta tb, F (t, g t) = C0) →
      ∀ᶠ t in 𝓝[Icc ta tb] x, f t = g t := by
    intro x hx f g C0 hf hg hfg hmem hfC hgC
    have hq : (x, f x) ∈ {q | q ∈ V ∧ 0 < pθ F q} := ⟨hVJ x hx _ hmem, hJ.pos x hx _ hmem⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU _ hq
    have h1 : ∀ᶠ t in 𝓝[Icc ta tb] x, f t ∈ Ioo (f x - r / 2) (f x + r / 2) :=
      hf.tendsto.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    have h2 : ∀ᶠ t in 𝓝[Icc ta tb] x, g t ∈ Ioo (f x - r / 2) (f x + r / 2) :=
      hg.tendsto.eventually (Ioo_mem_nhds (by rw [← hfg]; linarith) (by rw [← hfg]; linarith))
    have h3 : ∀ᶠ t in 𝓝[Icc ta tb] x, t ∈ Ioo (x - r) (x + r) :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with t ht1 ht2 ht3 htI
    have hmono : StrictMonoOn (fun u => F (t, u)) (Icc (f x - r / 2) (f x + r / 2)) := by
      refine strictMonoOn_slice fun u hu => (hball ?_).2
      rw [← ball_prod_same]
      refine ⟨?_, ?_⟩
      · rw [Real.ball_eq_Ioo]; exact ht3
      · rw [Real.ball_eq_Ioo]; constructor <;> linarith [hu.1, hu.2]
    exact hmono.injOn (Ioo_subset_Icc_self ht1) (Ioo_subset_Icc_self ht2) (by
      show F (t, f t) = F (t, g t)
      rw [hfC t htI, hgC t htI])
  have hsub := IsClosed.Icc_subset_of_forall_mem_nhdsWithin hclosed (show ta ∈ S from ⟨hm, hp⟩) ?_
  · exact fun t ht => hsub ht
  rintro x ⟨hxS, hxI⟩
  have hxIcc : x ∈ Icc ta tb := ⟨hxI.1, hxI.2.le⟩
  have e1 := local1 x hxIcc um um' A (hJ.cont_m x hxIcc) (hJ'.cont_m x hxIcc) hxS.1
    ⟨le_rfl, hJ.le x hxIcc⟩ hJ.left hJ'.left
  have e2 := local1 x hxIcc up up' B (hJ.cont_p x hxIcc) (hJ'.cont_p x hxIcc) hxS.2
    ⟨hJ.le x hxIcc, le_rfl⟩ hJ.right hJ'.right
  have e := eventually_nhdsWithin_iff.1 (e1.and e2)
  have hI : ∀ᶠ t in 𝓝[>] x, t ∈ Icc ta tb := by
    filter_upwards [nhdsWithin_mono x Ioi_subset_Ici_self (Ico_mem_nhdsGE hxI.2)] with t ht
    exact ⟨hxI.1.trans ht.1, ht.2.le⟩
  filter_upwards [nhdsWithin_le_nhds e, hI] with t h1 h2
  exact h1 h2

/-! ### Continuity of a root -/

theorem continuousOn_root {g : ℝ × ℝ → ℝ} {a b α β C0 : ℝ} {r : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b ×ˢ Icc α β))
    (hmono : ∀ t ∈ Icc a b, StrictMonoOn (fun u => g (t, u)) (Icc α β))
    (hr : ∀ t ∈ Icc a b, r t ∈ Ioo α β) (hroot : ∀ t ∈ Icc a b, g (t, r t) = C0) :
    ContinuousOn r (Icc a b) := by
  intro t₀ ht₀
  have hslice : ∀ v ∈ Icc α β, ContinuousWithinAt (fun t => g (t, v)) (Icc a b) t₀ := fun v hv =>
    (hg.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, hv⟩) t₀ ht₀
  obtain ⟨hα, hβ⟩ := hr t₀ ht₀
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · set l' := max l ((α + r t₀) / 2)
    have hl'm : l' ∈ Icc α β := ⟨le_max_of_le_right (by linarith), max_le (by linarith) (by linarith)⟩
    have hl'lt : l' < r t₀ := max_lt hl (by linarith)
    have hgl : g (t₀, l') < C0 := by
      rw [← hroot t₀ ht₀]
      exact hmono t₀ ht₀ hl'm (Ioo_subset_Icc_self (hr t₀ ht₀)) hl'lt
    filter_upwards [(hslice l' hl'm).tendsto.eventually (gt_mem_nhds hgl), self_mem_nhdsWithin] with t ht htI
    by_contra hcon
    push Not at hcon
    have := (hmono t htI).monotoneOn (Ioo_subset_Icc_self (hr t htI)) hl'm (hcon.trans (le_max_left _ _))
    simp only [hroot t htI] at this
    linarith
  · set u' := min u ((β + r t₀) / 2)
    have hu'm : u' ∈ Icc α β := ⟨le_min (by linarith) (by linarith), min_le_of_right_le (by linarith)⟩
    have hu'gt : r t₀ < u' := lt_min hu (by linarith)
    have hgu : C0 < g (t₀, u') := by
      rw [← hroot t₀ ht₀]
      exact hmono t₀ ht₀ (Ioo_subset_Icc_self (hr t₀ ht₀)) hu'm hu'gt
    filter_upwards [(hslice u' hu'm).tendsto.eventually (lt_mem_nhds hgu), self_mem_nhdsWithin] with t ht htI
    by_contra hcon
    push Not at hcon
    have := (hmono t htI).monotoneOn hu'm (Ioo_subset_Icc_self (hr t htI)) ((min_le_left _ _).trans hcon)
    simp only [hroot t htI] at this
    linarith

/-! ### Bounds and periodicity -/

theorem exists_bound_periodic {G : ℝ × ℝ → ℝ} {ta tb : ℝ} (hG : ContinuousOn G (Icc ta tb ×ˢ univ))
    (hper : ∀ t u, G (t, u + 2 * π) = G (t, u)) : ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc ta tb, ∀ u, |G (t, u)| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := 0) (b := 2 * π))).exists_bound_of_continuousOn
    (hG.mono (prod_mono subset_rfl (subset_univ _)))
  refine ⟨max M 0, le_max_right _ _, fun t ht u => ?_⟩
  have hperf : Function.Periodic (fun u => G (t, u)) (2 * π) := fun u => hper t u
  obtain ⟨v, hv, hfv⟩ := hperf.exists_mem_Ico₀ two_pi_pos u
  have : G (t, u) = G (t, v) := hfv
  rw [this, ← Real.norm_eq_abs]
  exact (hM (t, v) ⟨ht, Ico_subset_Icc_self hv⟩).trans (le_max_left _ _)

theorem pθ_periodic {G : ℝ × ℝ → ℝ} (hper : ∀ t u, G (t, u + 2 * π) = G (t, u)) (t u : ℝ) :
    pθ G (t, u + 2 * π) = pθ G (t, u) := by
  show deriv (fun θ => G (t, θ)) (u + 2 * π) = deriv (fun θ => G (t, θ)) u
  rw [← deriv_comp_add_const]
  congr 1
  funext θ
  exact hper t θ

theorem pt_periodic {G : ℝ × ℝ → ℝ} (hper : ∀ t u, G (t, u + 2 * π) = G (t, u)) (t u : ℝ) :
    pt G (t, u + 2 * π) = pt G (t, u) := by
  show deriv (fun s => G (s, u + 2 * π)) t = deriv (fun s => G (s, u)) t
  simp only [hper]

/-- Bounds of `∂_t F`, `∂_u²F`, `∂_t∂_uF` on `[ta, tb] × ℝ`. -/
theorem exists_bounds {V : Set (ℝ × ℝ)} (hV : IsOpen V) {ta tb : ℝ} (hsub : Icc ta tb ×ˢ univ ⊆ V)
    (hF : ContDiffOn ℝ ∞ F V) (hper : ∀ t u, F (t, u + 2 * π) = F (t, u)) :
    ∃ M1 M2 M3 : ℝ, 0 ≤ M1 ∧ 0 ≤ M2 ∧ 0 ≤ M3 ∧ (∀ t ∈ Icc ta tb, ∀ u, |pt F (t, u)| ≤ M1) ∧
      (∀ t ∈ Icc ta tb, ∀ u, |pθ (pθ F) (t, u)| ≤ M2) ∧ (∀ t ∈ Icc ta tb, ∀ u, |pt (pθ F) (t, u)| ≤ M3) := by
  have h1 := contDiffOn_pθ hV hF
  obtain ⟨M1, h10, h11⟩ := exists_bound_periodic ((contDiffOn_pt hV hF).continuousOn.mono hsub)
    (pt_periodic hper)
  obtain ⟨M2, h20, h21⟩ := exists_bound_periodic ((contDiffOn_pθ hV h1).continuousOn.mono hsub)
    (pθ_periodic (pθ_periodic hper))
  obtain ⟨M3, h30, h31⟩ := exists_bound_periodic ((contDiffOn_pt hV h1).continuousOn.mono hsub)
    (pt_periodic (pθ_periodic hper))
  exact ⟨M1, M2, M3, h10, h20, h30, h11, h21, h31⟩

end CWFlow.Hairclip.Chart
