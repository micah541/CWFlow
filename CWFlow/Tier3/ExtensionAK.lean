import CWFlow.Tier3.FlowClosedAK
import CWFlow.Tier3.RestartAK
import CWFlow.AK.ExistenceAK
import CWFlow.AK.FlowUniqueAK

/-!
# The extension theorem and the maximal flow in a compact almost Kähler manifold (P14n)

Chen–Warren, Thm. 3.4 / 4.1 and the maximal-flow corollary, for a compact `M` and a compact almost Kähler `N`
(given in charts, `IsAKMfd`):

* `flowAK_extends_of_bounded_A`: a flow on `[0, T)` (an `IsFlowAK` on every `[0, T']`, `T' < T`) whose second
  fundamental form is bounded extends to a flow on `[0, T + ε]`. It combines the closure step
  (`isFlowAK_closed_of_bound`: the flow extends smoothly to `[0, T]`) with the restart
  (`isFlowAK_restart`).
* `exists_maximal_flowAK`: for a Lagrangian immersion `F₀` there is a maximal time `Tmax ∈ (0, ∞]` and a family
  `Φ` that is a flow on `[0, T]` for every `T < Tmax`, every flow from `F₀` lives inside it, and if `Tmax < ∞` the
  second fundamental form is unbounded on `[0, Tmax)`. Proof as in tier 1 (`Flow/MaximalFlow.lean`), from
  existence (`exists_flowAK_of_compact`), uniqueness (`flow_uniqueAK_of_compact`), the restart and the extension
  theorem.
-/

open Set
open scoped ContDiff Manifold Topology ENNReal

set_option linter.unusedSectionVars false

namespace CWFlow.AK

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
variable {A : AKMfd ι N}

/-- Being a flow on `[0, T]` depends only on the values on `[0, T]`. -/
theorem IsFlowAK.congr_Icc {T : ℝ} {Φ Ψ : ℝ → M → N} (h : IsFlowAK (n := n) A T Ψ)
    (heq : ∀ t ∈ Icc (0 : ℝ) T, Φ t = Ψ t) : IsFlowAK (n := n) A T Φ where
  continuousOn := h.continuousOn.congr fun q hq => by simp only [heq q.1 hq.1]
  smooth α p := by
    have hdom : flowDomAK (n := n) (ι := ι) T Φ α p = flowDomAK (n := n) (ι := ι) T Ψ α p := by
      ext q
      simp only [flowDomAK, mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rwa [← heq q.1 h1]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rwa [heq q.1 h1]⟩
    rw [hdom]
    exact (h.smooth α p).congr fun q hq => by simp only [flowRepAK, heq q.1 hq.1]
  lag t ht := by rw [heq t ht]; exact h.lag t ht
  vel t ht α p y hy := by
    rw [heq t ht] at hy ⊢
    exact (h.vel t ht α p y hy).congr (fun s hs => by simp only [flowRepAK, heq s hs])
      (by simp only [flowRepAK, heq t ht])

section compact

variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))] [CompactSpace N] [T2Space N]

/-- **The extension theorem** (Chen–Warren, Thm. 3.4, in a compact almost Kähler manifold): a flow on `[0, T)`
whose second fundamental form is bounded extends to a flow on `[0, T + ε]`. -/
theorem flowAK_extends_of_bounded_A (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    {T : ℝ} (hT : 0 < T) {Φ : ℝ → M → N} (hΦ : ∀ T' ∈ Ioo 0 T, IsFlowAK (n := n) A T' Φ) {K : ℝ}
    (hK : ∀ t ∈ Ico 0 T, ∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α q,
      aNormSqH (A.d q) (chartMap (n := n) (Φ t) α q) y ≤ K ^ 2) :
    ∃ ε > 0, ∃ Ψ : ℝ → M → N, IsFlowAK (n := n) A (T + ε) Ψ ∧ ∀ t ∈ Ico 0 T, Ψ t = Φ t := by
  obtain ⟨Φbar, hΦbar, hagree⟩ := isFlowAK_closed_of_bound hdim hA hT hΦ hK
  obtain ⟨ε, hε, Ψ, hΨ, hΨeq⟩ := isFlowAK_restart hdim hA hT hΦbar
  exact ⟨ε, hε, Ψ, hΨ, fun t ht => by rw [hΨeq t (Ico_subset_Icc_self ht), hagree t ht]⟩

/-- **The maximal flow** (Chen–Warren, Cor. "maximal flow", in a compact almost Kähler manifold). -/
theorem exists_maximal_flowAK (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) {F₀ : M → N}
    (hF₀ : IsLagImmAK (n := n) A F₀) :
    ∃ Tmax : ℝ≥0∞, 0 < Tmax ∧ ∃ Φ : ℝ → M → N, Φ 0 = F₀ ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax → IsFlowAK (n := n) A T Φ) ∧
      (∀ (T : ℝ) (Ψ : ℝ → M → N), 0 < T → IsFlowAK (n := n) A T Ψ → Ψ 0 = F₀ →
        ENNReal.ofReal T < Tmax ∧ ∀ t ∈ Icc (0 : ℝ) T, Ψ t = Φ t) ∧
      (Tmax ≠ ⊤ → ∀ K : ℝ, ¬ ∀ t ∈ Ico (0 : ℝ) Tmax.toReal, ∀ α : M, ∀ q : N,
        ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α q,
          aNormSqH (A.d q) (chartMap (n := n) (Φ t) α q) y ≤ K ^ 2) := by
  classical
  obtain ⟨T₀, hT₀, Φ₀, h00, hΦ₀⟩ := exists_flowAK_of_compact hdim hA hF₀
  set S : Set ℝ := {T | 0 < T ∧ ∃ Ψ : ℝ → M → N, IsFlowAK (n := n) A T Ψ ∧ Ψ 0 = F₀} with hSdef
  have hS0 : T₀ ∈ S := ⟨hT₀, Φ₀, hΦ₀, h00⟩
  have hext : ∀ T ∈ S, ∃ T' ∈ S, T < T' := by
    rintro T ⟨hT, Ψ, hΨ, h0⟩
    obtain ⟨ε, hε, Ψ', hΨ', hagree⟩ := isFlowAK_restart hdim hA hT hΨ
    exact ⟨T + ε, ⟨by linarith, Ψ', hΨ', by rw [hagree 0 ⟨le_rfl, hT.le⟩, h0]⟩, by linarith⟩
  have hch : ∀ T : ℝ, T ∈ S → ∃ Ψ : ℝ → M → N, IsFlowAK (n := n) A T Ψ ∧ Ψ 0 = F₀ :=
    fun T hT => hT.2
  haveI : Nonempty (ℝ → M → N) := ⟨fun _ => F₀⟩
  choose! fl hfl using hch
  have uniq : ∀ T ∈ S, ∀ T' ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ T → t ≤ T' → fl T t = fl T' t := by
    intro T hT T' hT' t ht0 htT htT'
    exact flow_uniqueAK_of_compact hdim hA ((hfl T hT).1.mono (min_le_left T T'))
      ((hfl T' hT').1.mono (min_le_right T T')) (by rw [(hfl T hT).2, (hfl T' hT').2]) t
      ⟨ht0, le_min htT htT'⟩
  obtain ⟨Φ, hΦ0, hΦeq⟩ : ∃ Φ : ℝ → M → N, Φ 0 = F₀ ∧
      ∀ T ∈ S, ∀ t ∈ Icc (0 : ℝ) T, Φ t = fl T t := by
    refine ⟨fun t => if h : ∃ T, T ∈ S ∧ t ≤ T then fl h.choose t else F₀, ?_, ?_⟩
    · have h : ∃ T, T ∈ S ∧ (0 : ℝ) ≤ T := ⟨T₀, hS0, hT₀.le⟩
      dsimp only
      rw [dif_pos h]
      exact (hfl _ (Classical.choose_spec h).1).2
    · intro T hT t ht
      have h : ∃ T, T ∈ S ∧ t ≤ T := ⟨T, hT, ht.2⟩
      dsimp only
      rw [dif_pos h]
      exact uniq _ (Classical.choose_spec h).1 T hT t ht.1 (Classical.choose_spec h).2 ht.2
  set Tmax : ℝ≥0∞ := sSup (ENNReal.ofReal '' S) with hTm
  have hpos : 0 < Tmax :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 hT₀) (le_sSup ⟨T₀, hS0, rfl⟩)
  have hlt : ∀ T ∈ S, ENNReal.ofReal T < Tmax := by
    intro T hT
    obtain ⟨T', hT', hTT'⟩ := hext T hT
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hT'.1).2 hTT') (le_sSup ⟨T', hT', rfl⟩)
  have hfl1 : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax → IsFlowAK (n := n) A T Φ := by
    intro T hT hTlt
    obtain ⟨_, ⟨T', hT', rfl⟩, hlt'⟩ := lt_sSup_iff.1 hTlt
    have hTT' : T < T' := (ENNReal.ofReal_lt_ofReal_iff hT'.1).1 hlt'
    exact ((hfl T' hT').1.mono hTT'.le).congr_Icc
      (fun t ht => hΦeq T' hT' t ⟨ht.1, ht.2.trans hTT'.le⟩)
  refine ⟨Tmax, hpos, Φ, hΦ0, hfl1, ?_, ?_⟩
  · intro T Ψ hT hΨ h0
    have hTS : T ∈ S := ⟨hT, Ψ, hΨ, h0⟩
    refine ⟨hlt T hTS, fun t ht => ?_⟩
    exact (flow_uniqueAK_of_compact hdim hA hΨ (hfl T hTS).1 (h0.trans (hfl T hTS).2.symm) t ht).trans
      (hΦeq T hTS t ht).symm
  · intro hfin K hK
    have heq : Tmax = ENNReal.ofReal Tmax.toReal := (ENNReal.ofReal_toReal hfin).symm
    have hTpos : 0 < Tmax.toReal := ENNReal.toReal_pos hpos.ne' hfin
    obtain ⟨ε, hε, Ψ, hΨ, hagree⟩ := flowAK_extends_of_bounded_A hdim hA hTpos (Φ := Φ)
      (fun T' hT' => hfl1 T' hT'.1 (by
        rw [heq]; exact (ENNReal.ofReal_lt_ofReal_iff hTpos).2 hT'.2)) hK
    have hmem : Tmax.toReal + ε ∈ S :=
      ⟨by linarith, Ψ, hΨ, by rw [hagree 0 ⟨le_rfl, hTpos⟩, hΦ0]⟩
    have h1 := hlt _ hmem
    have h2 : Tmax ≤ ENNReal.ofReal (Tmax.toReal + ε) :=
      heq.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
    exact absurd h1 (not_lt.2 h2)

end compact

/-- info: 'CWFlow.AK.flowAK_extends_of_bounded_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flowAK_extends_of_bounded_A

/-- info: 'CWFlow.AK.exists_maximal_flowAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_maximal_flowAK

end CWFlow.AK
