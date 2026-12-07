import CWFlow.Tier3.GlobalIneqAK
import CWFlow.Tier3.VolAK
import CWFlow.Interp.EnergyGronwall

/-!
# Boundedness of the energies up to the final time on an almost Kähler target (P14k)

Almost Kähler analogue of `Extension/EnergyBound.lean`.  Along a flow `Φ` (`IsFlowAKM` on `Ioo a T`) with
`|A|² ≤ K²` all energies `E_k = energyAK k (Φ t) 1` stay bounded on `[t₁, T)`:
`E_0 ≤ K² Vol` (`energyAK_zero_le`), the volume is nonincreasing (`volAK_antitoneOn`), and the global differential
inequality `E_k' ≤ C_k (1 + Σ_{l ≤ k} E_l)` (`exists_const_energy_ineqAK`) gives the bounds by the Gronwall induction
`bounded_of_deriv_le_sum`.  The hypotheses are those of `exists_global_setupAK'`.
-/

open Set Function Metric MeasureTheory Filter
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Bound

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ} {F : M → N}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- Integrability of the chart integrands of `intAK` with `h = 1`. -/
theorem eb_integrable [T2Space M] [CompactSpace M]
    {dens : AKData ι → (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hdens : IsNatDensAK dens) (atlas : IntAtlas (E := 𝔼) M) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) {z : M} (hz : z ∈ atlas.pts) :
    Integrable (fun y => atlas.θ z (chartInv (ide n) z y) *
      ((fun _ : M => (1 : ℝ)) (chartInv (ide n) z y) * densAtAK A dens F (chartInv (ide n) z) y))
      (volume.restrict (chartDomE (ide n) z)) := by
  have hdc : ContinuousOn (densAtAK A dens F (chartInv (ide n) z)) (chartDomE (ide n) z) :=
    continuousOn_densAtAK hdens hA hF (isParam_chart (ide n) z)
  have hKc : IsCompact ((chartFwd (ide n) z) '' tsupport (atlas.θ z)) :=
    ((isClosed_tsupport _).isCompact).image_of_continuousOn
      ((im_continuousOn_chartFwd (ide n) z).mono (atlas.supp z hz))
  have hKB : (chartFwd (ide n) z) '' tsupport (atlas.θ z) ⊆ chartDomE (ide n) z := by
    rintro _ ⟨p, hp, rfl⟩; exact im_chartFwd_mem (ide n) (atlas.supp z hz hp)
  refine im_integrableOn_of_vanish (im_isOpen_chartDomE (ide n) z) ?_ hKc hKB ?_
  · exact ((atlas.smooth z hz).continuous.comp_continuousOn (im_continuousOn_chartInv (ide n) z)).mul
      (continuousOn_const.mul hdc)
  · intro y hy hyK
    have : atlas.θ z (chartInv (ide n) z y) = 0 := by
      by_contra hne
      exact hyK ⟨chartInv (ide n) z y, subset_tsupport _ (Function.mem_support.2 hne),
        im_chartFwd_chartInv (ide n) hy⟩
    rw [this, zero_mul]

/-- `E_0 = ∫ |A|² dV ≤ K² Vol`. -/
theorem energyAK_zero_le [T2Space M] [CompactSpace M]
    (atlas : IntAtlas (E := 𝔼) M) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) {K : ℝ}
    (hK : ∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) F α q,
      aNormSqH (A.d q) (chartMap (n := n) F α q) y ≤ K ^ 2) :
    energyAK atlas A 0 F (fun _ => 1) ≤ K ^ 2 * volAK atlas A F (fun _ => 1) := by
  unfold energyAK volAK intAK
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have hI1 := eb_integrable (isNatDensAK_eDensH (n := n) (ι := ι) 0) atlas hA hF hz
  have hI2 := eb_integrable (isNatDensAK_volH (n := n) (ι := ι)) atlas hA hF hz
  rw [← integral_const_mul]
  refine setIntegral_mono_on hI1 (hI2.const_mul (K ^ 2)) (im_isOpen_chartDomE (ide n) z).measurableSet
    fun y hy => ?_
  set q : N := F (chartInv (ide n) z y) with hq
  have hyΩ : y ∈ chartDomF (n := n) (ι := ι) F z q := ⟨hy, mem_extChartAt_source q⟩
  have ha := hK z q y hyΩ
  have hθ := atlas.nonneg z (chartInv (ide n) z y)
  have hv : 0 ≤ volH (A.d q) (chartMap (n := n) F z q) y := volH_nonneg
  have hE : densAtAK A (fun d X => eDensH d X 0) F (chartInv (ide n) z) y =
      aNormSqH (A.d q) (chartMap (n := n) F z q) y * volH (A.d q) (chartMap (n := n) F z q) y := rfl
  have hV : densAtAK A (fun d X => volH d X) F (chartInv (ide n) z) y =
      volH (A.d q) (chartMap (n := n) F z q) y := rfl
  dsimp only
  rw [hE, hV]
  calc atlas.θ z (chartInv (ide n) z y) * (1 * (aNormSqH (A.d q) (chartMap (n := n) F z q) y *
        volH (A.d q) (chartMap (n := n) F z q) y))
      = atlas.θ z (chartInv (ide n) z y) * (aNormSqH (A.d q) (chartMap (n := n) F z q) y *
        volH (A.d q) (chartMap (n := n) F z q) y) := by ring
    _ ≤ atlas.θ z (chartInv (ide n) z y) * (K ^ 2 * volH (A.d q) (chartMap (n := n) F z q) y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hv) hθ
    _ = K ^ 2 * (atlas.θ z (chartInv (ide n) z y) * (1 * volH (A.d q) (chartMap (n := n) F z q) y)) := by
        ring

/-- **All energies stay bounded up to the final time.** -/
theorem energyAK_bounded [T2Space M] [CompactSpace M] [T2Space N]
    (atlas : IntAtlas (E := 𝔼) M) (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hr : 0 < r)
    (D : DarbouxNet n A r) {ε δ K c₀ : ℝ} (hD : IsDarbouxNet D ε δ) (hε : 0 ≤ ε)
    (hsm : ((n : ℝ) + n) * ε ≤ 1 / 4) (hK0 : 0 ≤ K) (hc₀ : 0 < c₀) (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hδ8 : δ ≤ 1 / 8) (hc₀1 : c₀ ≤ 1 / 100)
    (hcF : (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2) * cFlat n r K ε ≤ 1) (hb : δ + 6 * c₀ < 1)
    (hsmall : (n : ℝ) * δ + 6 * (cFlat n r K ε * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) < c₀)
    {a T : ℝ} {Φ : ℝ → M → N} (hΦ : IsFlowAKM (n := n) A (Ioo a T) Φ)
    (hbd : ∀ t ∈ Ioo a T, ∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α q,
      aNormSqH (A.d q) (chartMap (n := n) (Φ t) α q) y ≤ K ^ 2)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a T) :
    ∀ k : ℕ, ∃ B : ℝ, ∀ t ∈ Ico t₁ T, energyAK atlas A k (Φ t) (fun _ => 1) ≤ B := by
  classical
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : ℝ, V₀ = volAK atlas A (Φ t₁) (fun _ => 1) := ⟨_, rfl⟩
  have hmem : ∀ t ∈ Ico t₁ T, t ∈ Ioo a T := fun t ht => ⟨by linarith [ht₁.1, ht.1], ht.2⟩
  have hvol : ∀ t ∈ Ico t₁ T, volAK atlas A (Φ t) (fun _ => 1) ≤ V₀ := fun t ht => by
    rw [hV₀]; exact volAK_antitoneOn atlas hA hΦ ht₁ (hmem t ht) ht.1
  have hex : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (1 ≤ k → ∀ t ∈ Ioo a T, volAK atlas A (Φ t) (fun _ => 1) ≤ V₀ →
      ∃ D' : ℝ, HasDerivAt (fun s => energyAK atlas A k (Φ s) (fun _ => 1)) D' t ∧
        D' ≤ C * (1 + ∑ l ∈ Finset.range (k + 1), energyAK atlas A l (Φ t) (fun _ => 1))) := by
    intro k
    by_cases hk : 1 ≤ k
    · obtain ⟨C, hC0, hC⟩ := exists_const_energy_ineqAK atlas hdim hA hr D hD hε hsm hK0 hc₀ hδ hδ4 hδ8
        hc₀1 hcF hb hsmall k hk V₀
      exact ⟨C, hC0, fun _ t ht hv => hC hΦ hbd ht hv⟩
    · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  choose C hC0 hC using hex
  have hE0 : ∀ t ∈ Ico t₁ T, energyAK atlas A 0 (Φ t) (fun _ => 1) ≤ K ^ 2 * V₀ := fun t ht =>
    (energyAK_zero_le atlas hA (hΦ.imm t (hmem t ht)) (fun α q y hy => hbd t (hmem t ht) α q y hy)).trans
      (mul_le_mul_of_nonneg_left (hvol t ht) (sq_nonneg _))
  have hV₀nn : 0 ≤ V₀ := by
    rw [hV₀]; exact volAK_nonneg atlas hA (hΦ.imm t₁ ht₁) fun _ => zero_le_one
  let E' : ℕ → ℝ → ℝ := fun k t => if k = 0 then K ^ 2 * V₀ else energyAK atlas A k (Φ t) (fun _ => 1)
  have hE'pos : ∀ k, k ≠ 0 → E' k = fun t => energyAK atlas A k (Φ t) (fun _ => 1) := fun k hk => by
    funext t; simp [E', hk]
  have hmain := bounded_of_deriv_le_sum (a := t₁) (T := T) ht₁.2 E' (fun k t => deriv (E' k) t) C hC0
    ⟨K ^ 2 * V₀, fun t _ => by simp [E']⟩
    (fun k t ht => by
      by_cases hk : k = 0
      · simp only [E', hk, if_true]; exact mul_nonneg (sq_nonneg _) hV₀nn
      · simp only [E', hk, if_false]
        exact energyAK_nonneg atlas hA (hΦ.imm t (hmem t ht)) k fun _ => zero_le_one)
    (fun k => by
      by_cases hk : k = 0
      · subst hk; simp only [E', if_true]; exact continuousOn_const
      · intro t ht
        obtain ⟨D', hD', -⟩ := hC k (Nat.one_le_iff_ne_zero.2 hk) t (hmem t ht) (hvol t ht)
        rw [hE'pos k hk]
        exact hD'.continuousAt.continuousWithinAt)
    (fun k hk t ht => by
      have hk0 : k ≠ 0 := by omega
      have ht' : t ∈ Ioo a T := ⟨by linarith [ht₁.1, ht.1], ht.2⟩
      obtain ⟨D', hD', -⟩ := hC k hk t ht' (hvol t ⟨ht.1.le, ht.2⟩)
      rw [hE'pos k hk0]
      rw [← hD'.deriv] at hD'
      exact hD')
    (fun k hk t ht => by
      have hk0 : k ≠ 0 := by omega
      have ht' : t ∈ Ioo a T := ⟨by linarith [ht₁.1, ht.1], ht.2⟩
      obtain ⟨D', hD', hle⟩ := hC k hk t ht' (hvol t ⟨ht.1.le, ht.2⟩)
      have hdd : deriv (E' k) t = D' := by rw [hE'pos k hk0]; exact hD'.deriv
      rw [hdd]
      refine hle.trans (mul_le_mul_of_nonneg_left ?_ (hC0 k))
      have hsum : ∑ l ∈ Finset.range (k + 1), energyAK atlas A l (Φ t) (fun _ => 1) ≤
          ∑ l ∈ Finset.range (k + 1), E' l t := by
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases hl : l = 0
        · subst hl; simpa [E'] using hE0 t ⟨ht.1.le, ht.2⟩
        · simp [E', hl]
      linarith)
  intro k
  by_cases hk : k = 0
  · subst hk
    exact ⟨K ^ 2 * V₀, hE0⟩
  · obtain ⟨B, hB⟩ := hmain k
    exact ⟨B, fun t ht => by simpa [E', hk] using hB t ht⟩

end Bound

end CWFlow.AK

/-- info: 'CWFlow.AK.energyAK_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.energyAK_zero_le

/-- info: 'CWFlow.AK.energyAK_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.energyAK_bounded
