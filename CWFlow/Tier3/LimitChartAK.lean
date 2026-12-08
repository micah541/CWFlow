import CWFlow.Tier3.PieceSupAK
import CWFlow.Tier3.PieceJet3AK
import CWFlow.Tier3.PieceVelAK
import CWFlow.Tier3.LimitChartRadAK
import CWFlow.Interp.ClosureExt

/-!
# The limit chart at `T` for a flow into a compact almost Kähler manifold (tier 3, P14l-c1)

Almost Kähler analogue of `Extension/LimitChart.lean` (`exists_limit_chart`).  Let `Φ` be a flow (`IsFlowAKM`) with
`|A| ≤ K`, energies `≤ B`, a graph chart `(k, y₀, σ, φ₀)` of `Φ t₀` in the Darboux net, and assume that the chart
persists on `(t₀, T)` (`hgood`, `hpers`: the conclusion of `exists_persistAK`).  Then there are `t₁ ∈ (t₀, T)` and a smooth
`Ybar` on `[t₁, T] × B̄_{7/4}` with `Ybar = Gmap (Φ t) (D.p k) (D.Υ k) ∘ σ` on `(t₁, T) × B_{7/4}`
(`exists_limit_chartAK`); the values stay in the closed ball `B̄₃ ⊆ ball 0 10` and the horizontal map stays `C¹`-close
to the identity (the hypotheses `hYK`, `hq`, `hgood` of `lmA_chart_T`, with `Yfam = Gmap ∘ σ` by `rfl`).

Proof: `exists_piece_flowAK` writes `Y_t` as the graph of `φ_t` over `ball 0 5`; after the shift `w = x + h`
(`h = hpartS y₀`) and the time change `s = κ t` (`κ = ((r²)⁻¹)²`), `exists_const_piece_supAK` (energies) and
`pcA_piece_jet3` (`|A| ≤ K`) bound the jets of `Ψ(s, w) = φ(s/κ, w − h)` on `ball 0 2`; `lxA_shift_bounds`,
`graph_iteratedFDeriv_boundedH` and `lxA_ode_comp` (ODE `∂ₛχ = vSymH ∘ χ`, through `pcA_vel_graphH`) bound all
derivatives of `Y` on `(t₁, T) × B_{7/4}`, and `exists_contDiffOn_closure_of_bounded` extends it to the closure.
-/

open Set Function Metric Filter
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Main

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)
local notation "κK" => ((r ^ 2)⁻¹) ^ 2

/-- Low jets of a shifted graph piece lie in the compact set `KcetH n`. -/
theorem lxA_lowH_mem {φ : 𝔼 → ℝ} {h : 𝔼} (hh : ‖h‖ ≤ 1 / 8)
    (hg : ∀ x ∈ ball (0 : 𝔼) 5, ‖gradE φ x‖ ≤ 1 / 2)
    (hj2 : ∀ x ∈ ball (0 : 𝔼) 5, ‖jet 2 φ x‖ ≤ 1) (hj3 : ∀ x ∈ ball (0 : 𝔼) 5, ‖jet 3 φ x‖ ≤ 1)
    {w : 𝔼} (hw : w ∈ ball (0 : 𝔼) (9 / 2)) :
    lowH (jp 4 (fun w' => φ (w' - h)) w) ∈ KcetH n := by
  have hw9 : ‖w‖ < 9 / 2 := by simpa using hw
  have hz : w - h ∈ ball (0 : 𝔼) 5 := by
    rw [mem_ball_zero_iff]
    calc ‖w - h‖ ≤ ‖w‖ + ‖h‖ := norm_sub_le _ _
      _ < 5 := by linarith
  have hj : ∀ m', jet m' (fun w' => φ (w' - h)) w = jet m' φ (w - h) := fun m' => by
    have := cet_jet_shift_sub φ h m' (w - h)
    rwa [sub_add_cancel] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lowH_jp_fst]; linarith
  · show ‖(lowH (jp 4 (fun w' => φ (w' - h)) w) : QH n).2.1‖ ≤ 1
    rw [lowH_jp_one (by norm_num), hj, cb_norm_jet_one]; linarith [hg _ hz]
  · show ‖(lowH (jp 4 (fun w' => φ (w' - h)) w) : QH n).2.2.1‖ ≤ 1
    rw [lowH_jp_two (by norm_num), hj]; exact hj2 _ hz
  · show ‖(lowH (jp 4 (fun w' => φ (w' - h)) w) : QH n).2.2.2‖ ≤ 1
    rw [lowH_jp_three (by norm_num), hj]; exact hj3 _ hz

/-- **The limit chart at `T`** (almost Kähler `exists_limit_chart`). -/
theorem exists_limit_chartAK [T2Space M] [CompactSpace M] [T2Space N]
    (atlas : IntAtlas (E := 𝔼) M) (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hr : 0 < r)
    (D : DarbouxNet n A r) {ε δ K c₀ : ℝ} (hD : IsDarbouxNet D ε δ) (hε : 0 ≤ ε)
    (hsm : ((n : ℝ) + n) * ε ≤ 1 / 4) (hK0 : 0 ≤ K) (hδ8 : δ ≤ 1 / 8) (hc₀1 : c₀ ≤ 1 / 100)
    (hcF : (1 + (2 * c₀) ^ 2) ^ ((3 : ℝ) / 2) * cFlat n r K ε ≤ 1) (B : ℕ → ℝ)
    {a T : ℝ} {Φ : ℝ → M → N} (hΦ : IsFlowAKM (n := n) A (Ioo a T) Φ)
    (hKΦ : ∀ t ∈ Ioo a T, ∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α q,
      aNormSqH (A.d q) (chartMap (n := n) (Φ t) α q) y ≤ K ^ 2)
    (hE : ∀ t ∈ Ioo a T, ∀ l, energyAK atlas A l (Φ t) (fun _ => 1) ≤ B l)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a T) {k : Fin D.K} {p : M} {y₀ : 𝕎} {σ : 𝔼 → M} {φ₀ : 𝔼 → ℝ}
    (hch : IsGraphChartAK D k (Φ t₀) c₀ δ p y₀ σ φ₀)
    (hgood : ∀ t ∈ Ioo t₀ T, ∀ y ∈ ball (0 : 𝔼) 6,
      (t, y) ∈ GoodSet (Ioo a T) (ball (0 : 𝔼) 6) Φ σ (D.p k) (D.Υ k))
    (hpers : ∀ t ∈ Ioo t₀ T, ∀ y ∈ ball (0 : 𝔼) (11 / 2),
      ‖fderiv ℝ (fun y' => horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y'))) y -
        ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8 ∧
      ‖horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y)) - y‖ ≤ 1 / 8 ∧
      ‖verC J0 U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y))‖ ≤ 1 / 2 ∧
      ‖slopeZ J0 U0 (fderiv ℝ (fun y' => Gmap (Φ t) (D.p k) (D.Υ k) (σ y')) y)‖ ≤ 2 * c₀) :
    ∃ t₁ ∈ Ioo t₀ T, ∃ Ybar : ℝ × 𝔼 → 𝕎,
      ContDiffOn ℝ ∞ Ybar (Icc t₁ T ×ˢ closedBall (0 : 𝔼) (7 / 4)) ∧
      EqOn Ybar (fun q => Gmap (Φ q.1) (D.p k) (D.Υ k) (σ q.2))
        (Ioo t₁ T ×ˢ ball (0 : 𝔼) (7 / 4)) ∧
      (∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) (7 / 4),
        Gmap (Φ t) (D.p k) (D.Υ k) (σ y) ∈ closedBall (0 : 𝕎) 3) ∧
      (∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) (7 / 4),
        ‖fderiv ℝ (fun y' => horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y'))) y -
          ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8) := by
  classical
  have hOK := netChartOKS_of_isDarbouxNet D hD k
  have hdar : IsDarboux (D.data k) (ball (0 : 𝕎) 10) := hD.darboux k
  have hT : t₀ < T := ht₀.2
  have hI : Ioo t₀ T ⊆ Ioo a T := Ioo_subset_Ioo_left ht₀.1.le
  have hh8 : ‖hpartS y₀‖ ≤ 1 / 8 := (norm_hpartS_le y₀).trans (hch.norm_lt.le.trans hδ8)
  have hκ : 0 < κK := pow_pos (inv_pos.2 (pow_pos hr 2)) 2
  have hY6 : ContDiffOn ℝ ∞ (Yfam Φ σ (D.p k) (D.Υ k)) (Ioo t₀ T ×ˢ ball (0 : 𝔼) 6) :=
    (cgf_contDiffOn_Y hΦ hch.param hOK).mono fun q hq => hgood q.1 hq.1 q.2 hq.2
  have hX : ∀ t ∈ Ioo t₀ T, IsLagH (D.data k) (fun y => Yfam Φ σ (D.p k) (D.Υ k) (t, y))
      (ball (0 : 𝔼) 6) := fun t ht =>
    ia_isLagH_mono (cgf_isLagH_Y hA hΦ hch.param hOK (hI ht)) isOpen_ball
      (fun y hy => hgood t ht y hy)
  have hYO : ∀ t ∈ Ioo t₀ T, ∀ y ∈ ball (0 : 𝔼) 6,
      Yfam Φ σ (D.p k) (D.Υ k) (t, y) ∈ ball (0 : 𝕎) 10 :=
    fun t ht y hy => (psA_Y_spec (hgood t ht y hy)).2.1
  have hvel : ∀ t ∈ Ioo t₀ T, ∀ y ∈ ball (0 : 𝔼) 6,
      HasDerivAt (fun s => Yfam Φ σ (D.p k) (D.Υ k) (s, y))
        (κK • velH (D.data k) (fun y' => Yfam Φ σ (D.p k) (D.Υ k) (t, y')) y) t :=
    fun t ht y hy => cgf_hasDerivAt_Y hdim hA hΦ hch.param hr hOK (hI ht) (hgood t ht y hy)
  obtain ⟨ξ', φ', hξ', -, hper'⟩ := exists_time_graph_unifH hdar κK y₀ hT hY6 hX hYO hvel
    (fun t ht y hy => ⟨(hpers t ht y hy).1, (hpers t ht y hy).2.1⟩)
  obtain ⟨ξ, φ, hφ, hmain⟩ := exists_piece_flowAK hdim hA hr D hD hΦ ht₀ hch hgood hpers
  have hsl : ∀ t ∈ Ioo t₀ T, ContDiffOn ℝ ∞ (fun x => φ (t, x)) (ball (0 : 𝔼) 5) :=
    fun t ht => tg_slice hφ ht
  have hξt : ∀ t ∈ Ioo t₀ T, ContDiffOn ℝ ∞ (fun x => ξ' (t, x)) (ball (0 : 𝔼) 5) :=
    fun t ht => tg_slice hξ' ht
  -- the two reparametrizations agree
  have hξeq : ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) 5, ξ (t, x) = ξ' (t, x) := by
    intro t ht x hx
    obtain ⟨hb', hh', -⟩ := (hper' t ht).2.1 x hx
    have := ((hmain t ht).2.2 (ξ' (t, x)) (ball_subset_ball (by norm_num) hb')
      (by rw [show horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ (ξ' (t, x)))) = x from hh']; exact hx)).1
    rw [show horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ (ξ' (t, x)))) = x from hh'] at this
    exact this
  -- the jet-3 bound of the pieces
  have hj3 : ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) 5, ‖jet 3 (fun x' => φ (t, x')) x‖ ≤ 1 := by
    intro t ht x hx
    have hW : ∀ x ∈ ball (0 : 𝔼) 5, σ (ξ (t, x)) ∈ Wset (Φ t) (D.p k) (D.Υ k) := by
      intro x hx
      have hξ6 : ξ (t, x) ∈ ball (0 : 𝔼) 6 :=
        ball_subset_ball (by norm_num) ((hmain t ht).2.1 x hx).1
      have hg := hgood t ht _ hξ6
      exact ⟨hg.1.2, hg.2⟩
    have := pcA_piece_jet3 hdim hA (hΦ.imm t (hI ht)) hr D hD hε hsm hK0 (hKΦ t (hI ht))
      (c₀' := 2 * c₀) (k := k) (y₀ := y₀) (σ := fun x => σ (ξ (t, x))) (φ := fun x' => φ (t, x'))
      (hmain t ht).1 hW (hsl t ht) (fun x hx => ((hmain t ht).2.1 x hx).2.2.1)
      (fun x hx => ((hmain t ht).2.1 x hx).2.2.2.2.2) x hx
    exact this.trans hcF
  have hgrad : ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) 5, ‖gradE (fun x' => φ (t, x')) x‖ ≤ 1 / 2 :=
    fun t ht x hx => ((hmain t ht).2.1 x hx).2.2.2.2.1
  have hj2 : ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) 5, ‖jet 2 (fun x' => φ (t, x')) x‖ ≤ 1 :=
    fun t ht x hx => (((hmain t ht).2.1 x hx).2.2.2.2.2).trans (by linarith)
  have hgraphP : ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) 5,
      (Φ t) (σ (ξ (t, x))) ∈ (chart (EuclideanSpace ℝ ι) (D.p k)).source ∧
      chart (EuclideanSpace ℝ ι) (D.p k) ((Φ t) (σ (ξ (t, x)))) =
        D.Υ k (y₀ + graphH (fun x' => φ (t, x')) x) ∧
      y₀ + graphH (fun x' => φ (t, x')) x ∈ ball (0 : 𝕎) 10 := by
    intro t ht x hx
    obtain ⟨hξb, -, hG, -⟩ := (hmain t ht).2.1 x hx
    have hs := psA_Y_spec (hgood t ht _ (ball_subset_ball (by norm_num) hξb))
    refine ⟨hs.1, ?_, ?_⟩
    · rw [← hG]; exact hs.2.2.1.symm
    · rw [← hG]; exact hs.2.1
  -- uniform jet bounds
  have hjet : ∀ m : ℕ, ∃ C : ℝ, 1 ≤ m → ∀ t ∈ Ioo t₀ T, ∀ w ∈ ball (0 : 𝔼) 2,
      ‖jet m (fun w' => φ (t, w' - hpartS y₀)) w‖ ≤ C := by
    intro m
    by_cases hm : 1 ≤ m
    · obtain ⟨C, hC⟩ := exists_const_piece_supAK atlas hdim hA hr D hD hδ8 k B hm
      refine ⟨C, fun _ t ht w hw => ?_⟩
      exact hC (hΦ.imm t (hI ht)) (fun l _ => hE t (hI ht) l) hch.norm_lt hch.hor (hmain t ht).1
        (hsl t ht) (hgraphP t ht) (hgrad t ht) (hj2 t ht) (hj3 t ht) w hw
    · exact ⟨0, fun h1 => absurd h1 hm⟩
  -- the time change `s = κ t`
  have htime : ∀ s ∈ Ioo (κK * t₀) (κK * T), s / κK ∈ Ioo t₀ T := by
    intro s hs
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hκ, mul_comm]; exact hs.1
    · rw [div_lt_iff₀ hκ, mul_comm]; exact hs.2
  have hκT : κK * t₀ < κK * T := mul_lt_mul_of_pos_left hT hκ
  set F₀ : ℝ × 𝔼 → ℝ := fun q => φ (q.1 / κK, q.2 - hpartS y₀) with hF₀
  have hdom : ∀ q ∈ Ioo (κK * t₀) (κK * T) ×ˢ ball (0 : 𝔼) (9 / 2),
      (q.1 / κK, q.2 - hpartS y₀) ∈ Ioo t₀ T ×ˢ ball (0 : 𝔼) 5 := by
    intro q hq
    refine ⟨htime q.1 hq.1, ?_⟩
    have h1 : ‖q.2‖ < 9 / 2 := by simpa using hq.2
    rw [mem_ball_zero_iff]
    calc ‖q.2 - hpartS y₀‖ ≤ ‖q.2‖ + ‖hpartS y₀‖ := norm_sub_le _ _
      _ < 5 := by linarith
  have hF₀s : ContDiffOn ℝ ∞ F₀ (Ioo (κK * t₀) (κK * T) ×ˢ ball (0 : 𝔼) (9 / 2)) :=
    hφ.comp (((contDiff_fst.div_const κK).prodMk (contDiff_snd.sub contDiff_const)).contDiffOn) hdom
  have hder0 : ∀ s ∈ Ioo (κK * t₀) (κK * T), ∀ w ∈ ball (0 : 𝔼) (9 / 2),
      HasDerivAt (fun s' => F₀ (s', w))
        (potSymH (D.data k) (jp 4 (fun y => F₀ (s, y)) w)) s := by
    intro s hs w hw
    have ht := htime s hs
    have hw5 : w - hpartS y₀ ∈ ball (0 : 𝔼) 5 := (hdom (s, w) ⟨hs, hw⟩).2
    have h1 := ((hmain (s / κK) ht).2.1 (w - hpartS y₀) hw5).2.2.2.1
    rw [sub_add_cancel] at h1
    have h2 := h1.comp s ((hasDerivAt_id s).div_const κK)
    have h3 : HasDerivAt (fun s' => F₀ (s', w))
        (κK * potSymH (D.data k) (jp 4 (fun w' => φ (s / κK, w' - hpartS y₀)) w) * (1 / κK)) s := h2
    refine h3.congr_deriv ?_
    show κK * potSymH (D.data k) (jp 4 (fun w' => φ (s / κK, w' - hpartS y₀)) w) * (1 / κK) =
      potSymH (D.data k) (jp 4 (fun w' => φ (s / κK, w' - hpartS y₀)) w)
    field_simp
  have hK5 : ∀ s ∈ Ioo (κK * t₀) (κK * T), ∀ w ∈ ball (0 : 𝔼) (9 / 2),
      lowH (jp 4 (fun y => F₀ (s, y)) w) ∈ KcetH n := by
    intro s hs w hw
    have ht := htime s hs
    exact lxA_lowH_mem hh8 (hgrad _ ht) (hj2 _ ht) (hj3 _ ht) hw
  have hCm : ∀ m : ℕ, ∃ C : ℝ, 1 ≤ m → ∀ s ∈ Ioo (κK * t₀) (κK * T), ∀ w ∈ ball (0 : 𝔼) 2,
      ‖jet m (fun y => F₀ (s, y)) w‖ ≤ C := by
    intro m
    obtain ⟨C, hC⟩ := hjet m
    exact ⟨C, fun hm s hs w hw => hC hm _ (htime s hs) w hw⟩
  obtain ⟨t₂, ht₂, c₂, hlow, hGb, hVb⟩ := lxA_shift_bounds (R₃ := 2) (R₅ := 9 / 2) hdar (by norm_num)
    (by norm_num) isCompact_KcetH KcetH_subset_UH hκT hF₀s hder0 hK5 hCm
  set t₁' : ℝ := (t₂ + κK * T) / 2 with ht₁'
  have h21 : t₂ < t₁' := by rw [ht₁']; linarith [ht₂.2]
  have h1T : t₁' < κK * T := by rw [ht₁']; linarith [ht₂.2]
  have hsubO : ∀ s ∈ Ioo t₂ (κK * T), s ∈ Ioo (κK * t₀) (κK * T) :=
    fun s hs => ⟨by linarith [hs.1, ht₂.1], hs.2⟩
  -- the horizontal coordinate in the shifted frame
  set χ : ℝ × 𝔼 → 𝔼 := fun q =>
    horC U0 y₀ (Gmap (Φ (q.1 / κK)) (D.p k) (D.Υ k) (σ q.2)) + hpartS y₀ with hχdef
  have hY6' : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => Gmap (Φ q.1) (D.p k) (D.Υ k) (σ q.2))
      (Ioo t₀ T ×ˢ ball (0 : 𝔼) 6) := hY6
  have hχ6 : ContDiffOn ℝ ∞ χ (Ioo (κK * t₀) (κK * T) ×ˢ ball (0 : 𝔼) 6) := by
    have hm : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => Gmap (Φ (q.1 / κK)) (D.p k) (D.Υ k) (σ q.2))
        (Ioo (κK * t₀) (κK * T) ×ˢ ball (0 : 𝔼) 6) :=
      hY6'.comp (((contDiff_fst.div_const κK).prodMk contDiff_snd).contDiffOn)
        (fun q hq => ⟨htime q.1 hq.1, hq.2⟩)
    exact ((cd_contDiff_horC U0 y₀).comp_contDiffOn hm).add contDiffOn_const
  have hy112 : ∀ y ∈ ball (0 : 𝔼) (7 / 4), y ∈ ball (0 : 𝔼) (11 / 2) :=
    fun y hy => ball_subset_ball (by norm_num) hy
  have hχn : ∀ t ∈ Ioo t₀ T, ∀ y ∈ ball (0 : 𝔼) (7 / 4),
      ‖horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y))‖ < 15 / 8 := by
    intro t ht y hy
    have h1 := (hpers t ht y (hy112 y hy)).2.1
    have h2 : ‖y‖ < 7 / 4 := by simpa using hy
    calc ‖horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y))‖
        = ‖(horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y)) - y) + y‖ := by simp
      _ ≤ ‖horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y)) - y‖ + ‖y‖ := norm_add_le _ _
      _ < 15 / 8 := by linarith
  have hmaps : ∀ q ∈ Ioo t₂ (κK * T) ×ˢ ball (0 : 𝔼) (7 / 4),
      (q.1, χ q) ∈ Ioo t₂ (κK * T) ×ˢ ball (0 : 𝔼) 2 := by
    intro q hq
    refine ⟨hq.1, ?_⟩
    have h1 := hχn _ (htime q.1 (hsubO q.1 hq.1)) q.2 hq.2
    rw [mem_ball_zero_iff]
    calc ‖χ q‖ ≤ ‖horC U0 y₀ (Gmap (Φ (q.1 / κK)) (D.p k) (D.Υ k) (σ q.2))‖ + ‖hpartS y₀‖ :=
          norm_add_le _ _
      _ < 2 := by linarith
  -- the determinant of `ξ'_t`
  have hdet : ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) 5, (fderiv ℝ (fun x' => ξ' (t, x')) x).det ≠ 0 := by
    intro t ht x hx
    obtain ⟨hb', hh', -⟩ := (hper' t ht).2.1 x hx
    have hsm6 : ContDiffOn ℝ ∞ (fun y => horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, y)))
        (ball (0 : 𝔼) 6) := (cd_contDiff_horC U0 y₀).comp_contDiffOn (tg_slice hY6 ht)
    have hgd : DifferentiableAt ℝ (fun y => horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, y)))
        (ξ' (t, x)) :=
      (hsm6.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hb'))).differentiableAt
        (by simp)
    have hξd : DifferentiableAt ℝ (fun x' => ξ' (t, x'))
        ((fun y => horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, y))) (ξ' (t, x))) := by
      rw [show (fun y => horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, y))) (ξ' (t, x)) = x from hh']
      exact ((hξt t ht).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    have hopen : IsOpen (ball (0 : 𝔼) (11 / 2) ∩
        (fun y => horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, y))) ⁻¹' ball (0 : 𝔼) 5) :=
      (hsm6.continuousOn.mono (ball_subset_ball (by norm_num))).isOpen_inter_preimage
        isOpen_ball isOpen_ball
    have hev : ∀ᶠ y' in nhds (ξ' (t, x)),
        ξ' (t, (fun y => horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, y))) y') = y' := by
      filter_upwards [hopen.mem_nhds ⟨hb', by
        show horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, ξ' (t, x))) ∈ ball (0 : 𝔼) 5
        rw [hh']; exact hx⟩] with y' hy'
      exact (hper' t ht).2.2 y' hy'.1 hy'.2
    have := pcA_det_ne_of_left hgd hξd hev
    rw [show horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, ξ' (t, x))) = x from hh'] at this
    exact this
  -- the ODE for the horizontal coordinate
  have hodeA : ∀ t ∈ Ioo t₀ T, ∀ y ∈ ball (0 : 𝔼) (7 / 4), ∀ c : Fin n,
      HasDerivAt (fun s => horC U0 y₀ (Gmap (Φ s) (D.p k) (D.Υ k) (σ y)) c)
        (κK * vSymH (D.data k) (jp 5 (fun w => φ (t, w - hpartS y₀))
          (horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y)) + hpartS y₀)) c) t := by
    intro t ht y hy c
    set x : 𝔼 := horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y)) with hx
    have hx5 : x ∈ ball (0 : 𝔼) 5 := by
      rw [mem_ball_zero_iff]; have := hχn t ht y hy; linarith
    obtain ⟨hleft, hder⟩ := (hmain t ht).2.2 y (hy112 y hy) hx5
    have hyξ : ξ' (t, x) = y := by rw [← hξeq t ht x hx5]; exact hleft
    have hv := pcA_vel_graphH hdar (hX t ht) (hYO t ht) (isOpen_ball (x := (0 : 𝔼)) (ε := 5))
      (hξt t ht) (fun x' hx' => ball_subset_ball (by norm_num) ((hper' t ht).2.1 x' hx').1)
      (hdet t ht) hch.hor (hsl t ht)
      (fun x' hx' => by
        rw [← hξeq t ht x' hx']
        exact ((hmain t ht).2.1 x' hx').2.2.1) hx5 c
    rw [hyξ] at hv
    refine (hder c).congr_deriv ?_
    simp only [horCL_U0, PiLp.smul_apply, smul_eq_mul]
    exact congrArg (fun z => κK * z) hv
  have hode : ∀ q ∈ Ioo t₂ (κK * T) ×ˢ ball (0 : 𝔼) (7 / 4), ∀ c : Fin n,
      HasDerivAt (fun s => χ (s, q.2) c)
        (vSymH (D.data k) (jp 5 (fun y => (fun q' : ℝ × 𝔼 => F₀ q' - c₂) (q.1, y)) (χ q)) c) q.1 := by
    intro q hq c
    have hqs := hsubO q.1 hq.1
    have ht := htime q.1 hqs
    have h1 := hodeA _ ht q.2 hq.2 c
    have h2 := h1.comp q.1 ((hasDerivAt_id q.1).div_const κK)
    have h3 : HasDerivAt (fun s => χ (s, q.2) c)
        (κK * vSymH (D.data k) (jp 5 (fun w => φ (q.1 / κK, w - hpartS y₀)) (χ q)) c * (1 / κK)) q.1 := by
      have := h2.add_const (hpartS y₀ c)
      exact this
    refine h3.congr_deriv ?_
    have hw : χ q ∈ ball (0 : 𝔼) 2 := (hmaps q hq).2
    have hsmc : ContDiffOn ℝ ∞ (fun w => φ (q.1 / κK, w - hpartS y₀)) (ball (0 : 𝔼) (9 / 2)) := by
      have := (hsl _ ht).comp (contDiff_id.sub contDiff_const).contDiffOn
        (fun w hw' => (hdom (q.1, w) ⟨hqs, hw'⟩).2)
      exact this
    have hgO : graphH (fun w => φ (q.1 / κK, w - hpartS y₀)) (χ q) ∈ ball (0 : 𝕎) 10 := by
      have := hK5 q.1 hqs (χ q) (ball_subset_ball (by norm_num) hw)
      exact ((lcA_graphH_mem (O := ball (0 : 𝕎) 10) (N := 4) (by norm_num) _ _).2
        (KcetH_subset_UH this))
    have hc := lcA_vSymH_sub_const hdar isOpen_ball hsmc (ball_subset_ball (by norm_num) hw) c₂
      (N := 5) (le_refl 5) hgO c
    show κK * vSymH (D.data k) (jp 5 (fun w => φ (q.1 / κK, w - hpartS y₀)) (χ q)) c * (1 / κK) =
      vSymH (D.data k) (jp 5 (fun y => F₀ (q.1, y) - c₂) (χ q)) c
    rw [show (fun y => F₀ (q.1, y) - c₂) = fun y => φ (q.1 / κK, y - hpartS y₀) - c₂ from rfl, hc]
    field_simp
  -- initial data
  have hinit : ∀ j : ℕ, ∃ C : ℝ, ∀ y ∈ ball (0 : 𝔼) (7 / 4),
      ‖jet j (fun y' => χ (t₁', y')) y‖ ≤ C := by
    intro j
    have hf : ContDiffOn ℝ ∞ (fun y' => χ (t₁', y')) (ball (0 : 𝔼) 6) :=
      tg_slice hχ6 (hsubO t₁' ⟨h21, h1T⟩)
    obtain ⟨C, hC⟩ := lc_exists_bound_jet (W := 𝔼) isOpen_ball (R := 7 / 4) (by norm_num)
      (closedBall_subset_ball (by norm_num)) hf j
    exact ⟨C, fun y hy => hC y (ball_subset_closedBall hy)⟩
  have hsb := lxA_ode_comp (R₂ := 7 / 4) (R₃ := 2) hdar isCompact_KcetH KcetH_subset_UH (y₀ := 0)
    h21 h1T (F := fun q : ℝ × 𝔼 => F₀ q - c₂) (hF₀s.sub contDiffOn_const |>.mono
      (prod_mono (Ioo_subset_Ioo_left ht₂.1.le) (ball_subset_ball (by norm_num))))
    hlow hGb hVb (χ := χ) (hχ6.mono (prod_mono (Ioo_subset_Ioo_left ht₂.1.le |>.trans subset_rfl)
      (ball_subset_ball (by norm_num)))) hmaps hode hinit
  obtain ⟨Yb, hYb, hYeq⟩ := exists_contDiffOn_closure_of_bounded (isOpen_Ioo.prod isOpen_ball)
    ((convex_Ioo t₁' (κK * T)).prod (convex_ball _ _)) hsb.1 hsb.2
  have hcl : closure (Ioo t₁' (κK * T) ×ˢ ball (0 : 𝔼) (7 / 4)) =
      Icc t₁' (κK * T) ×ˢ closedBall (0 : 𝔼) (7 / 4) := by
    rw [closure_prod_eq, closure_Ioo (ne_of_lt h1T), closure_ball _ (by norm_num)]
  have hYb' : ContDiffOn ℝ ∞ Yb (Icc t₁' (κK * T) ×ˢ closedBall (0 : 𝔼) (7 / 4)) := by
    rw [← hcl]; exact hYb
  set t₁ : ℝ := t₁' / κK with ht₁
  have hκt : κK * t₁ = t₁' := by rw [ht₁]; field_simp
  have ht₁O : t₁ ∈ Ioo t₀ T := by
    refine ⟨?_, ?_⟩
    · rw [ht₁, lt_div_iff₀ hκ, mul_comm]; linarith [ht₂.1]
    · rw [ht₁, div_lt_iff₀ hκ, mul_comm]; exact h1T
  have hsO : ∀ s ∈ Ioo t₁ T, s ∈ Ioo t₀ T := fun s hs => ⟨by linarith [ht₁O.1, hs.1], hs.2⟩
  refine ⟨t₁, ht₁O, fun q => Yb (κK * q.1, q.2), ?_, ?_, ?_, ?_⟩
  · have hm : ContDiff ℝ ∞ (fun q : ℝ × 𝔼 => (κK * q.1, q.2)) :=
      (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
    refine hYb'.comp hm.contDiffOn ?_
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    refine ⟨⟨?_, ?_⟩, hy⟩
    · rw [← hκt]; exact mul_le_mul_of_nonneg_left hs.1 hκ.le
    · exact mul_le_mul_of_nonneg_left hs.2 hκ.le
  · rintro ⟨s, y⟩ ⟨hs, hy⟩
    have hs' : κK * s ∈ Ioo t₁' (κK * T) :=
      ⟨by rw [← hκt]; exact mul_lt_mul_of_pos_left hs.1 hκ, mul_lt_mul_of_pos_left hs.2 hκ⟩
    have hsO' := hsO s hs
    show Yb (κK * s, y) = Gmap (Φ s) (D.p k) (D.Υ k) (σ y)
    rw [hYeq (show ((κK * s, y) : ℝ × 𝔼) ∈ _ from ⟨hs', hy⟩)]
    set x : 𝔼 := horC U0 y₀ (Gmap (Φ s) (D.p k) (D.Υ k) (σ y)) with hx
    have hx5 : x ∈ ball (0 : 𝔼) 5 := by
      rw [mem_ball_zero_iff]; have := hχn s hsO' y hy; linarith
    have hxi : ξ (s, x) = y := ((hmain s hsO').2.2 y (hy112 y hy) hx5).1
    have hG := ((hmain s hsO').2.1 x hx5).2.2.1
    rw [hxi] at hG
    have e1 : κK * s / κK = s := mul_div_cancel_left₀ s hκ.ne'
    have hχe : χ (κK * s, y) = x + hpartS y₀ := by
      show horC U0 y₀ (Gmap (Φ (κK * s / κK)) (D.p k) (D.Υ k) (σ y)) + hpartS y₀ = _
      rw [e1]
    have hF : (fun y' => F₀ (κK * s, y') - c₂) = fun y' => φ (s, y' - hpartS y₀) - c₂ := by
      funext y'
      show φ (κK * s / κK, y' - hpartS y₀) - c₂ = _
      rw [e1]
    have e2 : graphH (fun y' => φ (s, y' - hpartS y₀) - c₂) (x + hpartS y₀) =
        graphH (fun w => φ (s, w - hpartS y₀)) (x + hpartS y₀) :=
      congrFun (lcA_graphH_sub_const (fun w => φ (s, w - hpartS y₀)) c₂) _
    show 0 + graphH (fun y' => F₀ (κK * s, y') - c₂) (χ (κK * s, y)) = _
    rw [zero_add, hF, hχe, e2]
    exact (graphH_shift hch.hor (fun x' => φ (s, x')) x).symm.trans hG.symm
  · intro t ht y hy
    have htO := hsO t ht
    obtain ⟨-, h2, h3, -⟩ := hpers t htO y (hy112 y hy)
    have h4 := hχn t htO y hy
    have hsq := norm_sq_hor_ver y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y))
    have ha : ‖horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y))‖ ^ 2 ≤ (15 / 8) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h4.le 2
    have hb : ‖verC J0 U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y))‖ ^ 2 ≤ (1 / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h3 2
    have hnorm : ‖Gmap (Φ t) (D.p k) (D.Υ k) (σ y) - y₀‖ ≤ 2 := by
      nlinarith [norm_nonneg (Gmap (Φ t) (D.p k) (D.Υ k) (σ y) - y₀)]
    rw [mem_closedBall_zero_iff]
    calc ‖Gmap (Φ t) (D.p k) (D.Υ k) (σ y)‖
        = ‖(Gmap (Φ t) (D.p k) (D.Υ k) (σ y) - y₀) + y₀‖ := by simp
      _ ≤ ‖Gmap (Φ t) (D.p k) (D.Υ k) (σ y) - y₀‖ + ‖y₀‖ := norm_add_le _ _
      _ ≤ 3 := by linarith [hch.norm_lt]
  · intro t ht y hy
    exact (hpers t (hsO t ht) y (hy112 y hy)).1

end Main

end CWFlow.AK

/-- info: 'CWFlow.AK.exists_limit_chartAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.exists_limit_chartAK
