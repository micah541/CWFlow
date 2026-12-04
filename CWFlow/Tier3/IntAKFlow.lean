import CWFlow.Tier3.IntAK

/-!
# Volume, energy and flows on `M` read in charts of the almost Kähler target (P14b, part 3)

* `volH_nonneg`, `eDensH_nonneg`, `volAK_nonneg`, `energyAK_nonneg`;
* `IsFlowAKM A I Φ`: the open-time-set flow predicate (the `IsFlowM` analogue): joint continuity, joint smoothness
  of `flowRepAK` in every pair of charts, every `Φ t` an `IsLagImmAK`, and the velocity `velH` of the chart
  expression, with `HasDerivAt`. Since the model of `M` is `ℝⁿ`, `chartInv (ide n) α = (chart α).symm` and
  `flowRepAK Φ α p (t, y) = chart p (Φ t (chartInv (ide n) α y))` hold by `rfl` (`flowRepAK_eq`);
* `IsFlowAK.isFlowAKM`: a flow on `[0, T]` is a flow on `(0, T)`.
-/

open Set Filter
open scoped ContDiff Matrix Topology Manifold

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

section nonneg

variable {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)}
  {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {x : EuclideanSpace ℝ (Fin n)}

theorem volH_nonneg : 0 ≤ volH d X x := Real.sqrt_nonneg _

theorem eDensH_nonneg (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ y ∈ Ω, X y ∈ O) (hx : x ∈ Ω) (k : ℕ) :
    0 ≤ eDensH d X k x := by
  have hP := (iv_gH_posdef hd hX hXO hx).inv
  unfold eDensH
  refine mul_nonneg (gNormSq_nonneg ?_ ?_ _) volH_nonneg
  · intro a b
    simp only [ginvZH_eq, toZ2_apply]
    simpa using (hP.isHermitian.apply a b).symm
  · intro v
    simp only [ginvZH_eq, toZ2_apply]
    have h := hP.posSemidef.dotProduct_mulVec_nonneg v
    simp only [dotProduct, Matrix.mulVec, star_trivial, Pi.star_apply, Finset.mul_sum] at h
    exact h.trans_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)

end nonneg

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
variable {A : AKMfd ι N} {F : M → N}

theorem volAK_nonneg [T2Space M] [CompactSpace M] (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) {h : M → ℝ} (hh : ∀ p, 0 ≤ h p) : 0 ≤ volAK atlas A F h :=
  intAK_nonneg atlas hA hF hh fun _ _ _ _ _ _ _ _ _ => volH_nonneg

theorem energyAK_nonneg [T2Space M] [CompactSpace M] (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) (l : ℕ) {h : M → ℝ} (hh : ∀ p, 0 ≤ h p) :
    0 ≤ energyAK atlas A l F h :=
  intAK_nonneg atlas hA hF hh fun _ _ _ _ _ hd hX hXO hx => eDensH_nonneg hd hX hXO hx l

/-! ### Flows -/

/-- The domain of `flowRepAK Φ α p` over the time set `I`. -/
def flowDomI (I : Set ℝ) (Φ : ℝ → M → N) (α : M) (p : N) : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  {q | q.1 ∈ I ∧ q.2 ∈ chartDomF (n := n) (ι := ι) (Φ q.1) α p}

theorem flowRepAK_eq (Φ : ℝ → M → N) (α : M) (p : N) (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    flowRepAK (n := n) (ι := ι) Φ α p q =
      chart (EuclideanSpace ℝ ι) p (Φ q.1 (chartInv (ide n) α q.2)) := rfl

/-- **A flow on the open time set `I`, read in charts** (the `IsFlowM` analogue). -/
structure IsFlowAKM (A : AKMfd ι N) (I : Set ℝ) (Φ : ℝ → M → N) : Prop where
  isOpen : IsOpen I
  continuousOn : ContinuousOn (fun q : ℝ × M => Φ q.1 q.2) (I ×ˢ univ)
  smooth : ∀ α p, ContDiffOn ℝ ∞ (flowRepAK (n := n) (ι := ι) Φ α p) (flowDomI (n := n) (ι := ι) I Φ α p)
  imm : ∀ t ∈ I, IsLagImmAK (n := n) A (Φ t)
  vel : ∀ t ∈ I, ∀ α p, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α p,
    HasDerivAt (fun s => flowRepAK (n := n) (ι := ι) Φ α p (s, y))
      (velH (A.d p) (chartMap (n := n) (Φ t) α p) y) t

/-- A flow on `[0, T]` is a flow on `(0, T)`. -/
theorem IsFlowAK.isFlowAKM {T : ℝ} {Φ : ℝ → M → N} (h : IsFlowAK (n := n) A T Φ) :
    IsFlowAKM (n := n) A (Ioo 0 T) Φ where
  isOpen := isOpen_Ioo
  continuousOn := h.continuousOn.mono (Set.prod_mono Ioo_subset_Icc_self le_rfl)
  smooth α p := (h.smooth α p).mono fun q hq => ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
  imm t ht := h.lag t (Ioo_subset_Icc_self ht)
  vel t ht α p y hy :=
    (h.vel t (Ioo_subset_Icc_self ht) α p y hy).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- info: 'CWFlow.AK.eDensH_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eDensH_nonneg

/-- info: 'CWFlow.AK.energyAK_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energyAK_nonneg

/-- info: 'CWFlow.AK.volAK_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms volAK_nonneg

/-- info: 'CWFlow.AK.IsFlowAK.isFlowAKM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IsFlowAK.isFlowAKM

end CWFlow.AK
