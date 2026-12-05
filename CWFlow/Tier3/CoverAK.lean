import CWFlow.Tier3.CoverAKVol
import CWFlow.Tier3.IntAK
import CWFlow.Tier3.IntAKFlow
import CWFlow.Extension.Cover

/-!
# An adapted cover by graph charts of a Lagrangian immersion into an almost Kähler manifold (P14h, part 3)

* `cvA_*`: the cut-off `η ∘ horC U0 y₀ ∘ Gmap` of a graph chart (`cvChi` with the flat lift `Gmap`), smooth
  on `M`, supported in `σ '' closedBall 0 (1/8)`; its `intAK` of `volH` is at least `c · vol B_{1/16}`;
* `nestAK`: two graph charts in the *same* net chart whose `1/8`-pieces meet are nested
  (`σq '' B_{1/8} ⊆ σp '' B_1`), by the connected component description and `‖y₀‖ < δ ≤ 1/4`;
* `exists_cover_comb`: the combinatorial counting argument, per class `k : Fin K` (maximal family with
  disjoint pieces), giving at most `K * L` centres;
* **`exists_coverAK`**: finitely many graph charts (at most `D.K * ⌊C · V₀⌋` of them, `C` independent of `F`)
  whose `σ '' ball 0 1` cover `M`, for an immersion with `volAK ≤ V₀`.
-/

open Set Function Metric Filter MeasureTheory TopologicalSpace
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

/-! ### Combinatorial counting -/

section Comb

variable {M : Type*}

theorem exists_cover_comb {K : ℕ} (kk : M → Fin K) (B : M → Set M) (Cov : M → M → Prop) (L : ℕ)
    (hB : ∀ q, q ∈ B q)
    (hnest : ∀ q p, kk q = kk p → (B q ∩ B p).Nonempty → Cov q p)
    (hcount : ∀ (k : Fin K) (S : Finset M), (∀ a ∈ S, kk a = k) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (B a) (B b)) → S.card ≤ L) :
    ∃ S : Finset M, S.card ≤ K * L ∧ ∀ q, ∃ p ∈ S, Cov q p := by
  classical
  have hk : ∀ k : Fin K, ∃ S : Finset M, (∀ a ∈ S, kk a = k) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (B a) (B b)) ∧ S.card ≤ L ∧
      ∀ q, kk q = k → ∃ p ∈ S, (B q ∩ B p).Nonempty := by
    intro k
    let adm : Finset M → Prop := fun S => (∀ a ∈ S, kk a = k) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (B a) (B b)
    let T : Set ℕ := {m | ∃ S : Finset M, adm S ∧ S.card = m}
    have hne : T.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    have hbdd : BddAbove T := ⟨L, fun m ⟨S, hS, hm⟩ => hm ▸ hcount k S hS.1 hS.2⟩
    obtain ⟨S, hS, hSc⟩ := Nat.sSup_mem hne hbdd
    refine ⟨S, hS.1, hS.2, hcount k S hS.1 hS.2, fun q hq => ?_⟩
    by_contra hcon
    have hdis : ∀ p ∈ S, Disjoint (B q) (B p) := fun p hp =>
      Set.disjoint_left.2 fun m hm1 hm2 => hcon ⟨p, hp, ⟨m, hm1, hm2⟩⟩
    have hqS : q ∉ S := fun h => Set.disjoint_left.1 (hdis q h) (hB q) (hB q)
    have hadm : adm (insert q S) := by
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha'
        · exact hq
        · exact hS.1 a ha'
      · intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with rfl | ha'
        · rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact absurd rfl hab
          · exact hdis b hb'
        · rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact (hdis a ha').symm
          · exact hS.2 a ha' b hb' hab
    have hle : (insert q S).card ≤ sSup T := le_csSup hbdd ⟨insert q S, hadm, rfl⟩
    rw [Finset.card_insert_of_notMem hqS, ← hSc] at hle
    omega
  choose S hS1 hS2 hS3 hS4 using hk
  refine ⟨Finset.univ.biUnion S, ?_, fun q => ?_⟩
  · calc (Finset.univ.biUnion S).card ≤ ∑ k, (S k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin K, L := Finset.sum_le_sum fun k _ => hS3 k
      _ = K * L := by simp
  · obtain ⟨p, hp, hne⟩ := hS4 (kk q) q rfl
    exact ⟨p, Finset.mem_biUnion.2 ⟨kk q, Finset.mem_univ _, hp⟩, hnest q p (hS1 _ p hp).symm hne⟩

end Comb


/-! ### The cut-off of a graph chart -/

section Cutoff

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ}

/-- `Gmap` is smooth on `Wset`. -/
theorem gmap_contMDiffAt (D : DarbouxNet n A r) {ε δ : ℝ} (hD : IsDarbouxNet D ε δ) (k : Fin D.K)
    {F : M → N} (hF : IsLagImmAK (n := n) A F) {q : M} (hq : q ∈ Wset F (D.p k) (D.Υ k)) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n ⊕ Fin n)) ∞
      (Gmap F (D.p k) (D.Υ k)) q := by
  let W : Opens M := ⟨Wset F (D.p k) (D.Υ k), isOpen_Wset hF.continuous (NetProps.chartOK hD k)⟩
  have hsm := cv_contMDiff (ide n)
    (isLagImm_G hF (NetProps.chartOK hD k) (hD.darboux k) (W := W) rfl)
  exact contMDiffAt_subtype_iff.mp (hsm ⟨q, hq⟩)

/-- A point of a graph chart lies in `Wset`. -/
theorem IsGraphChartAK.mem_Wset {D : DarbouxNet n A r} {k : Fin D.K} {F : M → N} {c₀ δ : ℝ} {p : M}
    {y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {σ : EuclideanSpace ℝ (Fin n) → M}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsGraphChartAK D k F c₀ δ p y₀ σ φ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6) :
    σ x ∈ Wset F (D.p k) (D.Υ k) := by
  obtain ⟨hsrc, hch, hb, -⟩ := h.graph x hx
  exact ⟨hsrc, by rw [hch]; exact ⟨_, hb, rfl⟩⟩

theorem cvA_contMDiff [T2Space M] {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη0 : ∀ x, 1 / 8 ≤ ‖x‖ → η x = 0) {y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → M} {G : M → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hGat : ∀ q ∈ σ '' ball (0 : EuclideanSpace ℝ (Fin n)) 6,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n ⊕ Fin n)) ∞ G q)
    (hσ : IsParam (ide n) (ball (0 : EuclideanSpace ℝ (Fin n)) 6) σ)
    (hhor : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, horC U0 y₀ (G (σ x)) = x) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (cvChi η U0 y₀ σ G) := by
  have hK : IsCompact (σ '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (hσ.cont.mono (closedBall_subset_ball (by norm_num)))
  have hvan := cv_chi_vanish (η := η) hη0 (U := U0) (y₀ := y₀) (F := G) hhor
  intro p
  by_cases hp : p ∈ σ '' ball (0 : EuclideanSpace ℝ (Fin n)) 6
  · have hg : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (fun p => η (horC U0 y₀ (G p))) p :=
      ((hη.comp (cv_contDiff_horC U0 y₀)).contMDiff.contMDiffAt).comp p (hGat p hp)
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [hσ.isOpen_image.mem_nhds hp] with q hq
    simp [cvChi, hq]
  · have : cvChi η U0 y₀ σ G =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun hm => hp
        (image_mono (closedBall_subset_ball (by norm_num : (1 / 8 : ℝ) < 6)) hm))]
        with q hq using hvan q (fun h => hq (image_mono ball_subset_closedBall h))
    exact (contMDiffAt_const).congr_of_eventuallyEq this

/-- The `volAK`-mass of the cut-off of a graph chart is at least `c · vol B_{1/16}`. -/
theorem cvA_vol_lower [T2Space M] [CompactSpace M]
    (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (hA : IsAKMfd A) {F : M → N}
    (hF : IsLagImmAK (n := n) A F) {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, ‖x‖ ≤ 1 / 16 → η x = 1) (hη2 : ∀ x, 1 / 8 ≤ ‖x‖ → η x = 0)
    {y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {σ : EuclideanSpace ℝ (Fin n) → M}
    {G : M → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hGat : ∀ q ∈ σ '' ball (0 : EuclideanSpace ℝ (Fin n)) 6,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n ⊕ Fin n)) ∞ G q)
    (hσ : IsParam (ide n) (ball (0 : EuclideanSpace ℝ (Fin n)) 6) σ)
    (hhor : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, horC U0 y₀ (G (σ x)) = x)
    {c : ℝ} (hc : 0 ≤ c)
    (hlow : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, c ≤ densAtAK A (fun d X => volH d X) F σ x) :
    c * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 16))).toReal ≤
      volAK atlas A F (cvChi η U0 y₀ σ G) := by
  have hχ := cvA_contMDiff hη (fun x hx => hη2 x hx) hGat hσ hhor
  have hsupp : tsupport (cvChi η U0 y₀ σ G) ⊆ σ '' ball (0 : EuclideanSpace ℝ (Fin n)) 6 :=
    (cv_chi_tsupport (ide n) hη2 hσ hhor).trans (image_mono (closedBall_subset_ball (by norm_num)))
  unfold volAK
  rw [intAK_eq_param atlas isNatDensAK_volH hA hF hχ hσ hsupp]
  have hint := ia_integrableOn_param isNatDensAK_volH hA hF hχ hσ hsupp
  have hfun : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
      cvChi η U0 y₀ σ G (σ y) = η y := by
    intro y hy
    simp only [cvChi, if_pos (mem_image_of_mem σ hy), hhor y hy]
  have hB : ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 16) ⊆ ball 0 6 := ball_subset_ball (by norm_num)
  calc c * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 16))).toReal
      = ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 16), c := by
        simp [Measure.real, mul_comm]
    _ ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 16),
        cvChi η U0 y₀ σ G (σ y) * densAtAK A (fun d X => volH d X) F σ y := by
        refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (hint.mono_set hB)
          measurableSet_ball fun y hy => ?_
        rw [hfun y (hB hy), hη1 y (by simpa using (mem_ball_zero_iff.1 hy).le), one_mul]
        exact hlow y (hB hy)
    _ ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 6,
        cvChi η U0 y₀ σ G (σ y) * densAtAK A (fun d X => volH d X) F σ y := by
        refine setIntegral_mono_set hint ?_ hB.eventuallyLE
        refine (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun y hy => ?_)
        show 0 ≤ cvChi η U0 y₀ σ G (σ y) * densAtAK A (fun d X => volH d X) F σ y
        rw [hfun y hy]
        exact mul_nonneg (hη0 y) (hc.trans (hlow y hy))

/-! ### Counting -/

variable [T2Space M] [CompactSpace M] in
theorem cvA_count (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (hA : IsAKMfd A) {F : M → N}
    (hF : IsLagImmAK (n := n) A F) (χ : M → M → ℝ)
    (hχ : ∀ q, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (χ q)) {v : ℝ}
    (S : Finset M) (hlow : ∀ q ∈ S, v ≤ volAK atlas A F (χ q))
    (hS : ∀ p, ∑ q ∈ S, χ q p ≤ 1) :
    (S.card : ℝ) * v ≤ volAK atlas A F (fun _ => 1) := by
  have h1 : volAK atlas A F (fun p => ∑ q ∈ S, χ q p) = ∑ q ∈ S, volAK atlas A F (χ q) :=
    intAK_densOf_sum atlas isNatDensAK_volH hA hF S χ (fun q _ => hχ q)
  have hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (fun p => ∑ q ∈ S, χ q p) :=
    cv_contMDiff_sum S χ fun q _ => hχ q
  have h2 : volAK atlas A F (fun p => ∑ q ∈ S, χ q p) ≤ volAK atlas A F (fun _ => 1) := by
    have hsum := intAK_densOf_sum atlas isNatDensAK_volH hA hF (Finset.univ : Finset (Fin 2))
      ![fun p => ∑ q ∈ S, χ q p, fun p => 1 - ∑ q ∈ S, χ q p]
      (by
        intro a _
        fin_cases a
        · exact hsm
        · exact contMDiff_const.sub hsm)
    have heq : (fun p => ∑ a ∈ (Finset.univ : Finset (Fin 2)),
        (![fun p => ∑ q ∈ S, χ q p, fun p => 1 - ∑ q ∈ S, χ q p] : Fin 2 → M → ℝ) a p) =
        fun _ => 1 := by
      funext p
      simp [Fin.sum_univ_two]
    rw [heq, Fin.sum_univ_two] at hsum
    have hnn : 0 ≤ intAK atlas A (fun d X => volH d X) F (fun p => 1 - ∑ q ∈ S, χ q p) :=
      volAK_nonneg atlas hA hF fun p => sub_nonneg.2 (hS p)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    unfold volAK
    linarith
  calc (S.card : ℝ) * v = ∑ _q ∈ S, v := by simp
    _ ≤ ∑ q ∈ S, volAK atlas A F (χ q) := Finset.sum_le_sum fun q hq => hlow q hq
    _ = _ := h1.symm
    _ ≤ _ := h2

/-! ### Nested graph charts in the same net chart -/

theorem horC_U0_eq (y₀ v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : horC U0 y₀ v = hpart (v - y₀) := by
  ext a; simp [horC_U0, hpart]

theorem verC_J0_graph (y₀ y₁ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (h₀ : ∀ a, y₀ (Sum.inr a) = 0)
    (h₁ : ∀ a, y₁ (Sum.inr a) = 0) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    verC J0 U0 y₀ (y₁ + graphH φ x) = gradE φ x := by
  ext a
  simp [verC_J0, graphH, gradE, h₀ a, h₁ a, ebn, eb]

theorem nestAK {D : DarbouxNet n A r} {k : Fin D.K} {F : M → N} {c₀ δ : ℝ} (hδ4 : δ ≤ 1 / 4)
    (hb : δ + 6 * c₀ < 1) {p q : M} {yp yq : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {σp σq : EuclideanSpace ℝ (Fin n) → M} {φp φq : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsGraphChartAK D k F c₀ δ p yp σp φp) (hq : IsGraphChartAK D k F c₀ δ q yq σq φq)
    (hc₀ : 0 < c₀) {m : M} (hm₁ : m ∈ σq '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))
    (hm₂ : m ∈ σp '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)) :
    σq '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) ⊆ σp '' ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  have h6 : ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) ⊆ ball 0 6 := ball_subset_ball (by norm_num)
  have hsub : σq '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) ⊆
      {q' | q' ∈ Wset F (D.p k) (D.Υ k) ∧
        ‖horC U0 yp (Gmap F (D.p k) (D.Υ k) q')‖ < 1 ∧
        ‖verC J0 U0 yp (Gmap F (D.p k) (D.Υ k) q')‖ < 1} := by
    rintro _ ⟨x, hx, rfl⟩
    have hxn : ‖x‖ < 1 / 8 := by simpa using hx
    obtain ⟨-, -, -, hG, -, -, hgrad⟩ := hq.graph x (h6 hx)
    refine ⟨hq.mem_Wset (h6 hx), ?_, ?_⟩
    · rw [hG, horC_U0_eq]
      have : hpart (yq + graphH φq x - yp) = hpart (yq - yp) + x := by
        ext a; simp [hpart, graphH]; ring
      rw [this]
      calc ‖hpart (yq - yp) + x‖ ≤ ‖hpart (yq - yp)‖ + ‖x‖ := norm_add_le _ _
        _ ≤ ‖yq - yp‖ + ‖x‖ := by gcongr; exact norm_hpart_le _
        _ ≤ (‖yq‖ + ‖yp‖) + ‖x‖ := by gcongr; exact norm_sub_le _ _
        _ < 1 := by linarith [hq.norm_lt, hp.norm_lt]
    · rw [hG, verC_J0_graph yp yq hp.hor hq.hor]
      linarith
  have hpre : IsPreconnected (σq '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)) :=
    ((convex_ball _ _).isPreconnected).image _ (hq.param.cont.mono h6)
  have hcomp := hp.comp 1 one_pos (by norm_num)
  have hmS : m ∈ connectedComponentIn
      {q' | q' ∈ Wset F (D.p k) (D.Υ k) ∧
        ‖horC U0 yp (Gmap F (D.p k) (D.Υ k) q')‖ < 1 ∧
        ‖verC J0 U0 yp (Gmap F (D.p k) (D.Υ k) q')‖ < 1} p := by
    rw [← hcomp]
    exact image_mono (ball_subset_ball (by norm_num)) hm₂
  have := hpre.subset_connectedComponentIn hm₁ hsub
  rw [hcomp, connectedComponentIn_eq hmS]
  exact this

end Cutoff

/-! ### The cover -/

section Cover

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ}

/-- **An adapted cover by graph charts, with a bounded number of charts.**  There is `C > 0` (depending only on
the net, the slopes and `n`) such that every Lagrangian immersion `F` with `|A| ≤ K` and
`volAK F ≤ V₀` is covered by at most `D.K * ⌊C V₀⌋` graph charts `σ_j '' ball 0 1`, each a graph chart
in some net chart `k j`. -/
theorem exists_coverAK [CompactSpace M] [T2Space M] [T2Space N]
    (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M)
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hr : 0 < r) (D : DarbouxNet n A r)
    {ε δ K c₀ : ℝ} (hD : IsDarbouxNet D ε δ) (hε : 0 ≤ ε) (hsm : ((n : ℝ) + n) * ε ≤ 1 / 4)
    (hK0 : 0 ≤ K) (hc₀ : 0 < c₀) (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4) (hb : δ + 6 * c₀ < 1)
    (hsmall : (n : ℝ) * δ + 6 * (cFlat n r K ε * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : M → N}, IsLagImmAK (n := n) A F →
      (∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) F α q,
        aNormSqH (A.d q) (chartMap (n := n) F α q) y ≤ K ^ 2) →
      ∀ V₀ : ℝ, volAK atlas A F (fun _ => 1) ≤ V₀ →
      ∃ (N' : ℕ) (k : Fin N' → Fin D.K) (p : Fin N' → M)
        (y₀ : Fin N' → EuclideanSpace ℝ (Fin n ⊕ Fin n))
        (σ : Fin N' → EuclideanSpace ℝ (Fin n) → M) (φ : Fin N' → EuclideanSpace ℝ (Fin n) → ℝ),
        N' ≤ D.K * ⌊C * V₀⌋₊ ∧
        (∀ j, IsGraphChartAK D (k j) F c₀ δ (p j) (y₀ j) (σ j) (φ j)) ∧
        ∀ q : M, ∃ j, q ∈ σ j '' ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  classical
  have hvol : ∀ k : Fin D.K, ∃ c : ℝ, 0 < c ∧ ∀ {F : M → N}, IsLagImmAK (n := n) A F →
      ∀ {p : M} {y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {σ : EuclideanSpace ℝ (Fin n) → M}
        {φ : EuclideanSpace ℝ (Fin n) → ℝ}, IsGraphChartAK D k F c₀ δ p y₀ σ φ →
        ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
          c ≤ densAtAK A (fun d X => volH d X) F σ x :=
    fun k => exists_vol_lowerAK hdim hA D hD k hc₀ hδ hb
  choose c hcpos hc using hvol
  set c0 : ℝ := (1 + ∑ k, (c k)⁻¹)⁻¹ with hc0
  have hsumpos : 0 ≤ ∑ k, (c k)⁻¹ := Finset.sum_nonneg fun k _ => (inv_pos.2 (hcpos k)).le
  have hc0pos : 0 < c0 := inv_pos.2 (by linarith)
  have hc0le : ∀ k, c0 ≤ c k := by
    intro k
    rw [hc0, inv_le_comm₀ (by linarith) (hcpos k)]
    have : (c k)⁻¹ ≤ ∑ k, (c k)⁻¹ :=
      Finset.single_le_sum (f := fun k => (c k)⁻¹) (fun k _ => (inv_pos.2 (hcpos k)).le)
        (Finset.mem_univ k)
    linarith
  set v : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 16))).toReal with hv
  have hvpos : 0 < v := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  obtain ⟨η, hη, hη0, hηle, hη1, hη2⟩ := cv_cutoff (n := n)
  refine ⟨(c0 * v)⁻¹, inv_pos.2 (mul_pos hc0pos hvpos), ?_⟩
  intro F hF hK V₀ hV
  have hg := fun p => graph_chart_at hdim hA hF hr D hD hε hsm hK0 hK hc₀ hδ hb hsmall p
  choose kk yy σ φ hch using hg
  let χ : M → M → ℝ := fun a => cvChi η U0 (yy a) (σ a) (Gmap F (D.p (kk a)) (D.Υ (kk a)))
  have hhor : ∀ a, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
      horC U0 (yy a) (Gmap F (D.p (kk a)) (D.Υ (kk a)) (σ a x)) = x :=
    fun a x hx => (hch a).graph x hx |>.2.2.2.2.1
  have hGat : ∀ a, ∀ q ∈ σ a '' ball (0 : EuclideanSpace ℝ (Fin n)) 6,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n ⊕ Fin n)) ∞
        (Gmap F (D.p (kk a)) (D.Υ (kk a))) q := by
    rintro a _ ⟨x, hx, rfl⟩
    exact gmap_contMDiffAt D hD (kk a) hF ((hch a).mem_Wset hx)
  have hχ : ∀ a, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (χ a) := fun a =>
    cvA_contMDiff hη hη2 (hGat a) (hch a).param (hhor a)
  have hlow : ∀ a, c0 * v ≤ volAK atlas A F (χ a) := fun a =>
    le_trans (mul_le_mul_of_nonneg_right (hc0le (kk a)) hvpos.le)
      (cvA_vol_lower atlas hA hF hη hη0 hη1 hη2 (hGat a) (hch a).param (hhor a) (hcpos (kk a)).le
        (hc (kk a) hF (hch a)))
  have hq0 : ∀ q, q ∈ σ q '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) := fun q =>
    ⟨0, mem_ball_self (by norm_num), (hch q).center⟩
  have hcount : ∀ (k : Fin D.K) (S : Finset M), (∀ a ∈ S, kk a = k) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (σ a '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))
        (σ b '' ball 0 (1 / 8))) → S.card ≤ ⌊(c0 * v)⁻¹ * V₀⌋₊ := by
    intro k S hSk hSd
    have hsum : ∀ p, ∑ a ∈ S, χ a p ≤ 1 := by
      intro p
      by_cases h : ∃ q₀ ∈ S, p ∈ σ q₀ '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)
      · obtain ⟨q₀, hq₀, hp⟩ := h
        rw [Finset.sum_eq_single_of_mem q₀ hq₀ (fun q hq hne =>
          cv_chi_vanish (F := Gmap F (D.p (kk q)) (D.Υ (kk q))) (η := η) hη2 (hhor q) p
            (fun hpq => Set.disjoint_left.1 (hSd q hq q₀ hq₀ hne) hpq hp))]
        exact (cv_chi_bounds (F := Gmap F (D.p (kk q₀)) (D.Υ (kk q₀))) hη0 hηle U0 (yy q₀) (σ q₀) p).2
      · rw [Finset.sum_eq_zero (fun q hq =>
          cv_chi_vanish (F := Gmap F (D.p (kk q)) (D.Υ (kk q))) (η := η) hη2 (hhor q) p
            (fun hpq => h ⟨q, hq, hpq⟩))]
        exact zero_le_one
    have hcard := cvA_count atlas hA hF χ hχ S (fun q _ => hlow q) hsum
    refine Nat.le_floor ?_
    rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos hc0pos hvpos)]
    exact hcard.trans hV
  obtain ⟨S, hSc, hScov⟩ := exists_cover_comb (K := D.K) kk
    (fun q => σ q '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))
    (fun q p => q ∈ σ p '' ball (0 : EuclideanSpace ℝ (Fin n)) 1) ⌊(c0 * v)⁻¹ * V₀⌋₊ hq0
    (fun q p hk hne => by
      obtain ⟨m, hm1, hm2⟩ := hne
      have hq' : IsGraphChartAK D (kk p) F c₀ δ q (yy q) (σ q) (φ q) := hk ▸ hch q
      exact nestAK hδ4 hb (hch p) hq' hc₀ hm1 hm2 (hq0 q))
    hcount
  refine ⟨S.card, fun j => kk ((S.equivFin.symm j : S) : M), fun j => ((S.equivFin.symm j : S) : M),
    fun j => yy ((S.equivFin.symm j : S) : M), fun j => σ ((S.equivFin.symm j : S) : M),
    fun j => φ ((S.equivFin.symm j : S) : M), ?_, fun j => hch _, fun q => ?_⟩
  · exact hSc
  · obtain ⟨p, hp, hq⟩ := hScov q
    refine ⟨S.equivFin ⟨p, hp⟩, ?_⟩
    simpa using hq

end Cover

/-- info: 'CWFlow.AK.exists_coverAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_coverAK

end CWFlow.AK
