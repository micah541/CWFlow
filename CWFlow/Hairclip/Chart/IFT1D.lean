import CWFlow.Hairclip.Prelude

/-!
# Smooth inverse of a monotone coordinate, joint in time (WP-6, reused by WP-15)

`writeup/lean_plan/PLAN.md` WP-6; source `writeup/author_items/author_items.tex` l.127–135 (Def. `arc`, proof of
Lemma O1: "∂_u(ξ∘F) > 0 on the compact J(t), hence on a neighbourhood, so by the implicit function theorem the
inverse is smooth in (t, ξ) up to the ends").

Setting: a real function `F : ℝ × ℝ → ℝ`, `(t, u) ↦ F(t, u)` (a coordinate along a moving curve), and a continuous
family of parameter intervals `J(t) = [u₋(t), u₊(t)]`, `t ∈ [ta, tb]`, on which `∂_u F > 0` and `F(t, ·)` runs from
`A` to `B` (`MonoArc`). The inverse `invCoord F u₋ u₊ t y` is the unique `u ∈ J(t)` with `F(t, u) = y`.

* `invCoord_mem`, `invCoord_eq`, `eq_invCoord`: it is well defined on `[ta, tb] × [A, B]`;
* `exists_implicit`: the implicit function theorem for `F(t, u) = y`, jointly in `(t, y)`;
* `invCoord_local` (**headline**): near every point of the closed rectangle `[ta, tb] × [A, B]`, including its
  edges and corners, `invCoord` agrees (within the rectangle) with a function that is `C^∞` at that point and
  inverts `F` on a full neighbourhood;
* `invCoord_contDiffOn`: `invCoord` is `C^∞` on the closed rectangle.

No continuity of `u₋, u₊` beyond `ContinuousOn` on `[ta, tb]` is used, and no continuity of the inverse is assumed.
-/

open Set Filter Topology Real Metric CWFlow.Curve
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Chart

/-- `J(t) = [um t, up t]`, `t ∈ [ta, tb]`: a continuous family of closed parameter intervals on which
`∂_u F(t, ·) > 0` and `F(t, ·)` runs from `A` (at `um t`) to `B` (at `up t`). -/
structure MonoArc (F : ℝ × ℝ → ℝ) (A B ta tb : ℝ) (um up : ℝ → ℝ) : Prop where
  cont_m : ContinuousOn um (Icc ta tb)
  cont_p : ContinuousOn up (Icc ta tb)
  le : ∀ t ∈ Icc ta tb, um t ≤ up t
  pos : ∀ t ∈ Icc ta tb, ∀ u ∈ Icc (um t) (up t), 0 < pθ F (t, u)
  left : ∀ t ∈ Icc ta tb, F (t, um t) = A
  right : ∀ t ∈ Icc ta tb, F (t, up t) = B

open scoped Classical in
/-- The inverse of `F(t, ·)` on `J(t)`: the `u ∈ [um t, up t]` with `F(t, u) = y` (junk `um t` if there is none). -/
def invCoord (F : ℝ × ℝ → ℝ) (um up : ℝ → ℝ) (t y : ℝ) : ℝ :=
  if h : ∃ u ∈ Icc (um t) (up t), F (t, u) = y then h.choose else um t

variable {F : ℝ × ℝ → ℝ}

/-! ### One time slice -/

theorem differentiableAt_slice_of_pos {t u : ℝ} (h : 0 < pθ F (t, u)) :
    DifferentiableAt ℝ (fun v => F (t, v)) u :=
  differentiableAt_of_deriv_ne_zero (ne_of_gt h)

/-- `∂_u F > 0` on `{t} × [a, b]` makes `F(t, ·)` strictly increasing there. -/
theorem strictMonoOn_slice {t a b : ℝ} (hpos : ∀ u ∈ Icc a b, 0 < pθ F (t, u)) :
    StrictMonoOn (fun u => F (t, u)) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · exact fun u hu => (differentiableAt_slice_of_pos (hpos u hu)).continuousAt.continuousWithinAt
  · intro u hu
    exact hpos u (interior_subset hu)

theorem continuousOn_slice {t a b : ℝ} (hpos : ∀ u ∈ Icc a b, 0 < pθ F (t, u)) :
    ContinuousOn (fun u => F (t, u)) (Icc a b) :=
  fun u hu => (differentiableAt_slice_of_pos (hpos u hu)).continuousAt.continuousWithinAt

namespace MonoArc

variable {A B ta tb : ℝ} {um up : ℝ → ℝ} (hJ : MonoArc F A B ta tb um up)
include hJ

theorem strictMonoOn {t : ℝ} (ht : t ∈ Icc ta tb) :
    StrictMonoOn (fun u => F (t, u)) (Icc (um t) (up t)) :=
  strictMonoOn_slice (hJ.pos t ht)

/-- Existence of a root on `J(t)` (intermediate value theorem). -/
theorem exists_root {t y : ℝ} (ht : t ∈ Icc ta tb) (hy : y ∈ Icc A B) :
    ∃ u ∈ Icc (um t) (up t), F (t, u) = y := by
  have h := intermediate_value_Icc (hJ.le t ht) (continuousOn_slice (hJ.pos t ht))
  rw [hJ.left t ht, hJ.right t ht] at h
  exact h hy

theorem invCoord_spec {t y : ℝ} (ht : t ∈ Icc ta tb) (hy : y ∈ Icc A B) :
    invCoord F um up t y ∈ Icc (um t) (up t) ∧ F (t, invCoord F um up t y) = y := by
  have h := hJ.exists_root ht hy
  unfold invCoord
  rw [dif_pos h]
  exact h.choose_spec

theorem invCoord_mem {t y : ℝ} (ht : t ∈ Icc ta tb) (hy : y ∈ Icc A B) :
    invCoord F um up t y ∈ Icc (um t) (up t) := (hJ.invCoord_spec ht hy).1

theorem invCoord_eq {t y : ℝ} (ht : t ∈ Icc ta tb) (hy : y ∈ Icc A B) :
    F (t, invCoord F um up t y) = y := (hJ.invCoord_spec ht hy).2

/-- Uniqueness: every root on `J(t)` is `invCoord`. -/
theorem eq_invCoord {t y u : ℝ} (ht : t ∈ Icc ta tb) (hy : y ∈ Icc A B) (hu : u ∈ Icc (um t) (up t))
    (hFu : F (t, u) = y) : u = invCoord F um up t y :=
  (hJ.strictMonoOn ht).injOn hu (hJ.invCoord_mem ht hy) (by rw [hFu, hJ.invCoord_eq ht hy])

/-- `F(t, ·)` maps `J(t)` onto `[A, B]`. -/
theorem image_eq {t : ℝ} (ht : t ∈ Icc ta tb) :
    (fun u => F (t, u)) '' Icc (um t) (up t) = Icc A B := by
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    have h1 := (hJ.strictMonoOn ht).monotoneOn ⟨le_rfl, hJ.le t ht⟩ hu hu.1
    have h2 := (hJ.strictMonoOn ht).monotoneOn hu ⟨hJ.le t ht, le_rfl⟩ hu.2
    simp only [hJ.left t ht, hJ.right t ht] at h1 h2
    exact ⟨h1, h2⟩
  · intro y hy
    obtain ⟨u, hu, h⟩ := hJ.exists_root ht hy
    exact ⟨u, hu, h⟩

end MonoArc

/-! ### The implicit function theorem for `F(t, u) = y`, jointly in `(t, y)` -/

/-- If `F` is `C^∞` near `(t₀, u₀)` and `∂_u F(t₀, u₀) ≠ 0`, there is `Ψ`, `C^∞` at `(t₀, F(t₀, u₀))`, with
`Ψ(t₀, F(t₀, u₀)) = u₀` and `F(t, Ψ(t, y)) = y` near `(t₀, F(t₀, u₀))`. -/
theorem exists_implicit {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {t₀ u₀ : ℝ}
    (h0 : (t₀, u₀) ∈ U) (hne : pθ F (t₀, u₀) ≠ 0) :
    ∃ Ψ : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ Ψ (t₀, F (t₀, u₀)) ∧ Ψ (t₀, F (t₀, u₀)) = u₀ ∧
      ∀ᶠ q in 𝓝 (t₀, F (t₀, u₀)), F (q.1, Ψ q) = q.2 := by
  have hFd : ContDiffAt ℝ ∞ F (t₀, u₀) := hF.contDiffAt (hU.mem_nhds h0)
  let ι : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
  let π2 : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let f : (ℝ × ℝ) × ℝ → ℝ := fun v => F (ι v) - π2 v
  let w : (ℝ × ℝ) × ℝ := ((t₀, F (t₀, u₀)), u₀)
  have hιw : ι w = (t₀, u₀) := rfl
  have hFd' : ContDiffAt ℝ ∞ F (ι w) := by rw [hιw]; exact hFd
  have cdf : ContDiffAt ℝ ∞ f w := (hFd'.comp w ι.contDiff.contDiffAt).sub π2.contDiff.contDiffAt
  have hdiff : DifferentiableAt ℝ F (t₀, u₀) := hFd.differentiableAt (by simp)
  have hdiff' : DifferentiableAt ℝ F (ι w) := by rw [hιw]; exact hdiff
  have hfd : HasFDerivAt f ((fderiv ℝ F (ι w)).comp ι - π2) w :=
    (hdiff'.hasFDerivAt.comp w ι.hasFDerivAt).sub π2.hasFDerivAt
  have if₂ : (fderiv ℝ f w ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    rw [hfd.fderiv]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne), ?_⟩
    apply ContinuousLinearMap.ext_ring
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0,
      one_mul]
    rw [pθ_eq_fderiv hdiff, ← hιw]
    simp [ι, π2]
  refine ⟨cdf.implicitFunction (by simp) if₂, cdf.contDiffAt_implicitFunction (by simp) if₂,
    cdf.implicitFunction_apply_self (by simp) if₂, ?_⟩
  filter_upwards [cdf.eventually_apply_implicitFunction (by simp) if₂] with q hq
  have : F (q.1, cdf.implicitFunction (by simp) if₂ q) - q.2 = F (t₀, u₀) - F (t₀, u₀) := hq
  linarith

/-! ### The inverse near the closed rectangle -/

/-- The set where `F` is smooth (on the open `V`) and `∂_u F > 0` is open. -/
theorem isOpen_posSet {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hF : ContDiffOn ℝ ∞ F V) :
    IsOpen {q | q ∈ V ∧ 0 < pθ F q} :=
  ((contDiffOn_pθ hV hF).continuousOn).isOpen_inter_preimage hV isOpen_Ioi

variable {A B ta tb : ℝ} {um up : ℝ → ℝ}

/-- Local agreement of a local inverse with `invCoord`, within the closed rectangle. -/
theorem eventuallyEq_invCoord {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hFU : ∀ q ∈ U, 0 < pθ F q)
    (hJ : MonoArc F A B ta tb um up) {p : ℝ × ℝ} (hp : p ∈ Icc ta tb ×ˢ Icc A B)
    {Ψ : ℝ × ℝ → ℝ} (hΨc : ContinuousAt Ψ p) (hΨp : Ψ p = invCoord F um up p.1 p.2)
    (hΨU : (p.1, Ψ p) ∈ U) (hΨ : ∀ᶠ q in 𝓝 p, F (q.1, Ψ q) = q.2) :
    Ψ =ᶠ[𝓝[Icc ta tb ×ˢ Icc A B] p] fun q => invCoord F um up q.1 q.2 := by
  obtain ⟨t₀, y₀⟩ := p
  obtain ⟨ht₀, hy₀⟩ := hp
  simp only at hΨp hΨU ht₀ hy₀
  set u₀ := Ψ (t₀, y₀)
  have hu₀ : u₀ ∈ Icc (um t₀) (up t₀) := hΨp ▸ hJ.invCoord_mem ht₀ hy₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU _ hΨU
  have hr2 : 0 < r / 2 := half_pos hr
  -- the time coordinate tends to `t₀` within `[ta, tb]`
  have hfst : Tendsto Prod.fst (𝓝[Icc ta tb ×ˢ Icc A B] (t₀, y₀)) (𝓝[Icc ta tb] t₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_fst.continuousWithinAt.tendsto)
      (eventually_nhdsWithin_of_forall fun q hq => hq.1)
  have hm : ∀ᶠ q in 𝓝[Icc ta tb ×ˢ Icc A B] (t₀, y₀), um q.1 ∈ Ioo (um t₀ - r / 2) (um t₀ + r / 2) :=
    hfst.eventually ((hJ.cont_m t₀ ht₀).tendsto.eventually (Ioo_mem_nhds (by linarith) (by linarith)))
  have hp' : ∀ᶠ q in 𝓝[Icc ta tb ×ˢ Icc A B] (t₀, y₀), up q.1 ∈ Ioo (up t₀ - r / 2) (up t₀ + r / 2) :=
    hfst.eventually ((hJ.cont_p t₀ ht₀).tendsto.eventually (Ioo_mem_nhds (by linarith) (by linarith)))
  have hΨn : ∀ᶠ q in 𝓝 (t₀, y₀), Ψ q ∈ Ioo (u₀ - r / 2) (u₀ + r / 2) :=
    hΨc.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have htn : ∀ᶠ q in 𝓝 ((t₀, y₀) : ℝ × ℝ), q.1 ∈ Ioo (t₀ - r) (t₀ + r) :=
    continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by simp; linarith) (by simp; linarith))
  filter_upwards [hm, hp', nhdsWithin_le_nhds hΨn, nhdsWithin_le_nhds htn, nhdsWithin_le_nhds hΨ,
    self_mem_nhdsWithin] with q hqm hqp hqΨ hqt hqF hqR
  obtain ⟨t, y⟩ := q
  simp only at hqm hqp hqΨ hqt hqF
  obtain ⟨ht, hy⟩ := hqR
  simp only at ht hy
  -- points `(t, w)` with `|w − u₀| < r` lie in `U`
  have inU : ∀ w, w ∈ Ioo (u₀ - r) (u₀ + r) → (t, w) ∈ U := by
    intro w hw
    apply hball
    rw [← ball_prod_same]
    refine ⟨?_, ?_⟩
    · rw [Real.ball_eq_Ioo]; exact hqt
    · rw [Real.ball_eq_Ioo]; exact hw
  have hv : Ψ (t, y) ∈ Icc (um t) (up t) := by
    by_contra hcon
    rcases not_and_or.1 (show ¬(um t ≤ Ψ (t, y) ∧ Ψ (t, y) ≤ up t) from hcon) with h | h
    · push Not at h
      have hmono := strictMonoOn_slice (F := F) (t := t) (a := Ψ (t, y)) (b := um t) fun w hw =>
        hFU _ (inU w ⟨by linarith [hqΨ.1, hw.1], by linarith [hw.2, hqm.2, hu₀.1]⟩)
      have := hmono ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h
      simp only at this
      rw [hqF, hJ.left t ht] at this
      linarith [hy.1]
    · push Not at h
      have hmono := strictMonoOn_slice (F := F) (t := t) (a := up t) (b := Ψ (t, y)) fun w hw =>
        hFU _ (inU w ⟨by linarith [hw.1, hqp.1, hu₀.2], by linarith [hqΨ.2, hw.2]⟩)
      have := hmono ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h
      simp only at this
      rw [hqF, hJ.right t ht] at this
      linarith [hy.2]
  exact hJ.eq_invCoord ht hy hv hqF

/-- **Smooth inverse of a monotone coordinate, joint in time.** Let `F` be `C^∞` on an open `U` with `∂_u F > 0` on
`U`, and let `J(t) = [um t, up t]` be a `MonoArc` from `A` to `B` on `[ta, tb]` with `{(t, u) : u ∈ J(t)} ⊆ U`.
Near every point `p` of the closed rectangle `[ta, tb] × [A, B]` there is `Ψ`, `C^∞` at `p`, with
`F(t, Ψ(t, y)) = y` and `(t, Ψ(t, y)) ∈ U` on a neighbourhood of `p`, which agrees with `invCoord` within the
rectangle near `p`. -/
theorem invCoord_local {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hFU : ∀ q ∈ U, 0 < pθ F q) (hJ : MonoArc F A B ta tb um up)
    (hJU : ∀ t ∈ Icc ta tb, ∀ u ∈ Icc (um t) (up t), (t, u) ∈ U)
    {p : ℝ × ℝ} (hp : p ∈ Icc ta tb ×ˢ Icc A B) :
    ∃ Ψ : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ Ψ p ∧ (∀ᶠ q in 𝓝 p, F (q.1, Ψ q) = q.2 ∧ (q.1, Ψ q) ∈ U) ∧
      Ψ =ᶠ[𝓝[Icc ta tb ×ˢ Icc A B] p] fun q => invCoord F um up q.1 q.2 := by
  obtain ⟨t₀, y₀⟩ := p
  obtain ⟨ht₀, hy₀⟩ := hp
  simp only at ht₀ hy₀
  set u₀ := invCoord F um up t₀ y₀
  have hu₀ := hJ.invCoord_mem ht₀ hy₀
  have hFu₀ : F (t₀, u₀) = y₀ := hJ.invCoord_eq ht₀ hy₀
  have hU₀ : (t₀, u₀) ∈ U := hJU t₀ ht₀ u₀ hu₀
  obtain ⟨Ψ, h1, h2, h3⟩ := exists_implicit hU hF hU₀ (hFU _ hU₀).ne'
  rw [hFu₀] at h1 h2 h3
  have hcont : ContinuousAt (fun q : ℝ × ℝ => (q.1, Ψ q)) (t₀, y₀) :=
    continuous_fst.continuousAt.prodMk h1.continuousAt
  have hUev : ∀ᶠ q in 𝓝 ((t₀, y₀) : ℝ × ℝ), (q.1, Ψ q) ∈ U :=
    hcont.eventually (hU.mem_nhds (by simpa [h2] using hU₀))
  refine ⟨Ψ, h1, h3.and hUev, ?_⟩
  exact eventuallyEq_invCoord hU hFU hJ ⟨ht₀, hy₀⟩ h1.continuousAt h2 (by simpa [h2] using hU₀) h3

/-- `invCoord` is `C^∞` on the closed rectangle `[ta, tb] × [A, B]`. -/
theorem invCoord_contDiffOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hFU : ∀ q ∈ U, 0 < pθ F q) (hJ : MonoArc F A B ta tb um up)
    (hJU : ∀ t ∈ Icc ta tb, ∀ u ∈ Icc (um t) (up t), (t, u) ∈ U) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => invCoord F um up q.1 q.2) (Icc ta tb ×ˢ Icc A B) := by
  intro p hp
  obtain ⟨Ψ, h1, -, h3⟩ := invCoord_local hU hF hFU hJ hJU hp
  exact h1.contDiffWithinAt.congr_of_eventuallyEq h3.symm (h3.self_of_nhdsWithin hp).symm

end CWFlow.Hairclip.Chart
