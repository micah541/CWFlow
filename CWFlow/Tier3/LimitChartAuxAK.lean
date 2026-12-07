import CWFlow.Tier3.GraphTowerAK
import CWFlow.Tier3.TimeGraphH
import CWFlow.Extension.LimitChartAux

/-!
# Auxiliary lemmas for the limit chart, in Darboux data (tier 3, P14l-b)

Variable-`h` version of `Extension/LimitChartAux.lean`.  Everything which does not involve the target geometry
(`lc_isParam_mono`, `lc_jet_sub_const`, `lc_smoothBdd_*`, `lc_exists_bound_jet`, `lc_smoothBdd_graph`, ...) is
imported from tier 1.  New here (`lcA_` prefix):

* constants do not change the potential and the horizontal velocity of a graph (`lcA_potSymH_sub_const`,
  `lcA_vSymH_sub_const`), nor the low jets (`lcA_lowH_jp_sub_const`);
* `lcA_contDiffOn_vSymH`, `lcA_smoothBdd_V`;
* `lcA_ode_comp`: bounded derivatives of the horizontal coordinate (ODE `∂ₜχ = vSymH ∘ χ`) give a `SmoothBdd` graph map;
* `lcA_shift_bounds`: after subtracting a constant from the graph function, all joint derivatives of the graph function
  and of `vSymH` are bounded (`graph_iteratedFDeriv_boundedH`).

All hypotheses on the jets are of the form `lowH (jp 4 φ_t x) ∈ K` with `K` a compact subset of `UH n O`.  Time is
normalized so that `∂ₜφ = potSymH d (jp 4 φ_t)` (no speed factor `κ`; a speed `κ` is absorbed by an affine time change,
cf. `exists_chart_graphEvolAK`).
-/

open Set Metric
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Topology RealInnerProductSpace

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

section Const


theorem lcA_graphH_sub_const (φ : 𝔼 → ℝ) (c : ℝ) : graphH (fun y => φ y - c) = graphH φ := by
  funext x
  unfold graphH
  simp only [fderiv_sub_const]

theorem lcA_graphH_mem {O : Set 𝕎} {N : ℕ} (hN : 3 ≤ N) (φ : 𝔼 → ℝ) (x : 𝔼) :
    graphH φ x ∈ O ↔ lowH (jp N φ x) ∈ UH n O := by
  rw [← wPt_lowH_jp hN φ x]
  rfl

theorem lcA_lowH_jp_sub_const_global {N : ℕ} (hN : 3 ≤ N) {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : ℝ)
    (x : 𝔼) : (lowH (jp N (fun y => ψ y - c) x) : QH n) = lowH (jp N ψ x) :=
  Prod.ext (by rw [lowH_jp_fst, lowH_jp_fst])
    (Prod.ext (by rw [lowH_jp_one hN, lowH_jp_one hN]; exact lc_jet_sub_const_global hψ c le_rfl x)
      (Prod.ext (by rw [lowH_jp_two hN, lowH_jp_two hN]; exact lc_jet_sub_const_global hψ c (by norm_num) x)
        (by rw [lowH_jp_three hN, lowH_jp_three hN]; exact lc_jet_sub_const_global hψ c (by norm_num) x)))

theorem lcA_lowH_jp_sub_const {N : ℕ} (hN : 3 ≤ N) {s : Set 𝔼} (hs : IsOpen s) {φ : 𝔼 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ s) {x : 𝔼} (hx : x ∈ s) (c : ℝ) :
    (lowH (jp N (fun y => φ y - c) x) : QH n) = lowH (jp N φ x) := by
  obtain ⟨ψ, hψ, hev⟩ := cb_exists_global_eventually hs hφ hx
  have hev' : (fun y => φ y - c) =ᶠ[nhds x] fun y => ψ y - c := by
    filter_upwards [hev] with y hy
    simp only [hy]
  rw [lc_jp_congr hev', lc_jp_congr hev]
  exact lcA_lowH_jp_sub_const_global hN hψ c x

theorem lcA_potSymH_sub_const_global {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : ℝ)
    {N : ℕ} (hN : 4 ≤ N) {x : 𝔼} (hx : graphH ψ x ∈ O) :
    potSymH d (jp N (fun y => ψ y - c) x) = potSymH d (jp N ψ x) := by
  have e := lcA_graphH_sub_const ψ c
  rw [← potH_graphH_eq_potSymH hd (hψ.sub contDiff_const) hN (by rw [e]; exact hx),
    ← potH_graphH_eq_potSymH hd hψ hN hx, e]

theorem lcA_potSymH_sub_const {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {s : Set 𝔼} (hs : IsOpen s) {φ : 𝔼 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ s) {x : 𝔼} (hx : x ∈ s) (c : ℝ) {N : ℕ} (hN : 4 ≤ N)
    (hg : graphH φ x ∈ O) :
    potSymH d (jp N (fun y => φ y - c) x) = potSymH d (jp N φ x) := by
  obtain ⟨ψ, hψ, hev⟩ := cb_exists_global_eventually hs hφ hx
  have hev' : (fun y => φ y - c) =ᶠ[nhds x] fun y => ψ y - c := by
    filter_upwards [hev] with y hy
    simp only [hy]
  have hgψ : graphH ψ x ∈ O := by
    rw [lcA_graphH_mem (O := O) (N := 4) (by norm_num)] at hg ⊢
    rwa [lc_jp_congr hev] at hg
  rw [lc_jp_congr hev', lc_jp_congr hev]
  exact lcA_potSymH_sub_const_global hd hψ c hN hgψ

theorem lcA_vSymH_sub_const_global {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : ℝ)
    {N : ℕ} (hN : 5 ≤ N) {x : 𝔼} (hx : graphH ψ x ∈ O) (a : Fin n) :
    vSymH d (jp N (fun y => ψ y - c) x) a = vSymH d (jp N ψ x) a := by
  have hxm : lowH (jp N ψ x) ∈ UH n O := (lcA_graphH_mem (by omega) ψ x).1 hx
  obtain ⟨A, hA, hsubA⟩ := exists_admH_of_compact (N := N) hd.isOpen (isCompact_singleton (x := lowH (jp N ψ x)))
    (by simpa using hxm) (‖(jp N ψ x).2 0‖ + ‖(jp N (fun y => ψ y - c) x).2 0‖)
  have h1 : jp N ψ x ∈ A := hsubA ⟨rfl, by
    have := norm_nonneg ((jp N (fun y => ψ y - c) x).2 0)
    linarith⟩
  have h2 : jp N (fun y => ψ y - c) x ∈ A := hsubA ⟨lcA_lowH_jp_sub_const_global (by omega) hψ c x, by
    have := norm_nonneg ((jp N ψ x).2 0)
    linarith⟩
  have e := lcA_graphH_sub_const ψ c
  rw [← horC_velH_graphH hd hA hψ hN h1 a, ← horC_velH_graphH hd hA (hψ.sub contDiff_const) hN h2 a, e]

theorem lcA_vSymH_sub_const {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {s : Set 𝔼} (hs : IsOpen s) {φ : 𝔼 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ s) {x : 𝔼} (hx : x ∈ s) (c : ℝ) {N : ℕ} (hN : 5 ≤ N)
    (hg : graphH φ x ∈ O) (a : Fin n) :
    vSymH d (jp N (fun y => φ y - c) x) a = vSymH d (jp N φ x) a := by
  obtain ⟨ψ, hψ, hev⟩ := cb_exists_global_eventually hs hφ hx
  have hev' : (fun y => φ y - c) =ᶠ[nhds x] fun y => ψ y - c := by
    filter_upwards [hev] with y hy
    simp only [hy]
  have hgψ : graphH ψ x ∈ O := by
    rw [lcA_graphH_mem (O := O) (N := 4) (by norm_num)] at hg ⊢
    rwa [lc_jp_congr hev] at hg
  rw [lc_jp_congr hev', lc_jp_congr hev]
  exact lcA_vSymH_sub_const_global hd hψ c hN hgψ a

end Const

/-! ### Smoothness and boundedness of `vSymH` along the family -/

section VSym


theorem lcA_contDiffOn_vSymH {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {K : Set (QH n)} (hK : IsCompact K)
    (hKU : K ⊆ UH n O) {a b r : ℝ} {F : ℝ × 𝔼 → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ioo a b ×ˢ ball (0 : 𝔼) r))
    (hlow : ∀ q ∈ Ioo a b ×ˢ ball (0 : 𝔼) r, lowH (jp 4 (fun y => F (q.1, y)) q.2) ∈ K) (c : Fin n) :
    ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => vSymH d (jp 5 (fun y => F (q.1, y)) q.2) c)
      (Ioo a b ×ˢ ball (0 : 𝔼) r) := by
  intro q hq
  obtain ⟨G, ρ, hρ, hsub, hG, hGF⟩ := gtw_loc hF hq.2
  obtain ⟨A, hA, hsubA⟩ := exists_admH_of_compact (N := 5) hd.isOpen hK hKU
    ‖(jp 5 (fun y => F (q.1, y)) q.2).2 0‖
  have hsym := isSymbol_vSymH hd.toIsAK hA (le_refl 5) c
  have hGsm := contDiffOn_symbol_slice hsym isOpen_Ioo hG
  have hopen := isOpen_symbol_slice_dom (N := 5) hA.isOpen isOpen_Ioo hG
  have hjp : ∀ q' ∈ Ioo a b ×ˢ ball q.2 ρ,
      jp 5 (fun y => F (q'.1, y)) q'.2 = jp 5 (fun y => G (q'.1, y)) q'.2 := fun q' hq' =>
    gtw_jp_congr 5 isOpen_ball (fun y hy => (hGF q'.1 hq'.1 y hy).symm) hq'.2
  have hqD : q ∈ {q' : ℝ × 𝔼 | q' ∈ Ioo a b ×ˢ (univ : Set 𝔼) ∧
      jp 5 (fun y => G (q'.1, y)) q'.2 ∈ A} := by
    refine ⟨⟨hq.1, mem_univ _⟩, ?_⟩
    rw [← hjp q ⟨hq.1, mem_ball_self hρ⟩]
    refine hsubA ⟨?_, le_rfl⟩
    rw [gtA_lowH_jp_eq (by norm_num)]
    exact hlow q hq
  have hat : ContDiffAt ℝ ∞ (fun q' : ℝ × 𝔼 => vSymH d (jp 5 (fun y => G (q'.1, y)) q'.2) c) q :=
    hGsm.contDiffAt (hopen.mem_nhds hqD)
  have hev : (fun q' : ℝ × 𝔼 => vSymH d (jp 5 (fun y => F (q'.1, y)) q'.2) c)
      =ᶠ[nhds q] fun q' => vSymH d (jp 5 (fun y => G (q'.1, y)) q'.2) c := by
    filter_upwards [(isOpen_Ioo.prod (isOpen_ball (x := q.2) (ε := ρ))).mem_nhds
      (show q ∈ Ioo a b ×ˢ ball q.2 ρ from ⟨hq.1, mem_ball_self hρ⟩)] with q' hq'
    rw [hjp q' hq']
  exact (hat.congr_of_eventuallyEq hev).contDiffWithinAt

theorem lcA_smoothBdd_V {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {K : Set (QH n)} (hK : IsCompact K) (hKU : K ⊆ UH n O)
    {a b r : ℝ} {F : ℝ × 𝔼 → ℝ} (hF : ContDiffOn ℝ ∞ F (Ioo a b ×ˢ ball (0 : 𝔼) r))
    (hlow : ∀ q ∈ Ioo a b ×ˢ ball (0 : 𝔼) r, lowH (jp 4 (fun y => F (q.1, y)) q.2) ∈ K)
    (hVb : ∀ (k : ℕ) (c : Fin n), ∃ C : ℝ, ∀ q ∈ Ioo a b ×ˢ ball (0 : 𝔼) r,
      ‖iteratedFDeriv ℝ k (fun q : ℝ × 𝔼 => vSymH d (jp 5 (fun y => F (q.1, y)) q.2) c) q‖ ≤ C) :
    SmoothBdd (Ioo a b ×ˢ ball (0 : 𝔼) r)
      (fun q : ℝ × 𝔼 =>
        (WithLp.toLp 2 (fun c : Fin n => vSymH d (jp 5 (fun y => F (q.1, y)) q.2) c) : 𝔼)) :=
  ot_smoothBdd_piLp (isOpen_Ioo.prod isOpen_ball) fun I =>
    ⟨lcA_contDiffOn_vSymH hd hK hKU hF hlow I, fun k => hVb k I⟩

theorem lcA_ode_comp {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {K : Set (QH n)} (hK : IsCompact K) (hKU : K ⊆ UH n O)
    {y₀ : 𝕎} {t₂ t₁ T : ℝ} (h21 : t₂ < t₁) (h1T : t₁ < T) {F : ℝ × 𝔼 → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ioo t₂ T ×ˢ ball (0 : 𝔼) 3))
    (hlow : ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) 3, lowH (jp 4 (fun y => F (q.1, y)) q.2) ∈ K)
    (hGb : ∀ k : ℕ, ∃ C : ℝ, ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) 3, ‖iteratedFDeriv ℝ k F q‖ ≤ C)
    (hVb : ∀ (k : ℕ) (c : Fin n), ∃ C : ℝ, ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) 3,
      ‖iteratedFDeriv ℝ k (fun q : ℝ × 𝔼 => vSymH d (jp 5 (fun y => F (q.1, y)) q.2) c) q‖ ≤ C)
    {χ : ℝ × 𝔼 → 𝔼} (hχ : ContDiffOn ℝ ∞ χ (Ioo t₂ T ×ˢ ball (0 : 𝔼) 2))
    (hmaps : ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) 2, (q.1, χ q) ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) 3)
    (hode : ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) 2, ∀ c : Fin n,
      HasDerivAt (fun s => χ (s, q.2) c) (vSymH d (jp 5 (fun y => F (q.1, y)) (χ q)) c) q.1)
    (hinit : ∀ j : ℕ, ∃ C : ℝ, ∀ y ∈ ball (0 : 𝔼) 2, ‖jet j (fun y' => χ (t₁, y')) y‖ ≤ C) :
    SmoothBdd (Ioo t₁ T ×ˢ ball (0 : 𝔼) 2)
      (fun q : ℝ × 𝔼 => y₀ + graphH (fun y => F (q.1, y)) (χ q)) := by
  have hV := lcA_smoothBdd_V hd hK hKU hF hlow hVb
  have hS3 : IsOpen (Ioo t₂ T ×ˢ ball (0 : 𝔼) 3) := isOpen_Ioo.prod isOpen_ball
  have hχb := ode_iteratedFDeriv_bounded (n := n) (t₁ := t₁) (b := T) h1T
    (B := ball (0 : 𝔼) 2) isOpen_ball hS3 hV h21 hχ hmaps
    (fun q hq => lc_hasDerivAt_euclid (fun c => hode q hq c)) hinit
  have hSc : IsOpen (Ioo t₁ T ×ˢ ball (0 : 𝔼) 2) := isOpen_Ioo.prod isOpen_ball
  have hScb : Bornology.IsBounded (Ioo t₁ T ×ˢ ball (0 : 𝔼) 2) :=
    (Metric.isBounded_Ioo t₁ T).prod Metric.isBounded_ball
  have hχS : SmoothBdd (Ioo t₁ T ×ˢ ball (0 : 𝔼) 2) χ :=
    ⟨hχ.mono (prod_mono (Ioo_subset_Ioo_left h21.le) subset_rfl), hχb⟩
  have hf : SmoothBdd (Ioo t₁ T ×ˢ ball (0 : 𝔼) 2) (fun q : ℝ × 𝔼 => (q.1, χ q)) := by
    have e1 := gtw_smoothBdd_clm hScb
      ((ContinuousLinearMap.inl ℝ ℝ 𝔼).comp (ContinuousLinearMap.fst ℝ ℝ 𝔼))
    have e2 := tw_smoothBdd_clm_left hSc (ContinuousLinearMap.inr ℝ ℝ 𝔼) hχS
    refine lc_smoothBdd_congr hSc (fun q _ => ?_) (tw_smoothBdd_add hSc e1 e2)
    simp
  have hG := lc_smoothBdd_graph hF hGb (J0 (n := n)) U0 y₀
  have hG' : SmoothBdd (Ioo t₂ T ×ˢ ball (0 : 𝔼) 3)
      (fun q : ℝ × 𝔼 => y₀ + graphH (fun y => F (q.1, y)) q.2) := by
    refine lc_smoothBdd_congr hS3 (fun q _ => ?_) hG
    have := graphX_J0_U0 y₀ (fun y => F (q.1, y)) q.2
    simpa [graphX] using this
  exact lc_smoothBdd_comp hSc hS3 hG' hf
    (fun q hq => hmaps q ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2⟩)

end VSym

/-! ### Shift and bound -/

section Shift


theorem lcA_shift_bounds {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {K : Set (QH n)} (hK : IsCompact K) (hKU : K ⊆ UH n O)
    {t₀ T : ℝ} (hT : t₀ < T) {φ : ℝ × 𝔼 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (Ioo t₀ T ×ˢ ball (0 : 𝔼) 5))
    (hder : ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) 5,
      HasDerivAt (fun s => φ (s, x)) (potSymH d (jp 4 (fun y => φ (t, y)) x)) t)
    (hK5 : ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) 5, lowH (jp 4 (fun y => φ (t, y)) x) ∈ K)
    (hCm : ∀ m : ℕ, ∃ C : ℝ, 1 ≤ m → ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) 3,
      ‖jet m (fun y => φ (t, y)) x‖ ≤ C) :
    ∃ t₂ ∈ Ioo t₀ T, ∃ c₂ : ℝ,
      (∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) 3, lowH (jp 4 (fun y => φ (q.1, y) - c₂) q.2) ∈ K) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) 3,
        ‖iteratedFDeriv ℝ k (fun q : ℝ × 𝔼 => φ q - c₂) q‖ ≤ C) ∧
      (∀ (k : ℕ) (c : Fin n), ∃ C : ℝ, ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) 3,
        ‖iteratedFDeriv ℝ k (fun q : ℝ × 𝔼 =>
          vSymH d (jp 5 (fun y => φ (q.1, y) - c₂) q.2) c) q‖ ≤ C) := by
  classical
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open (isOpen_UH hd.isOpen) hKU
  have hB35 : ball (0 : 𝔼) 3 ⊆ ball (0 : 𝔼) 5 := ball_subset_ball (by norm_num)
  have hsl : ∀ t ∈ Ioo t₀ T, ContDiffOn ℝ ∞ (fun y => φ (t, y)) (ball (0 : 𝔼) 5) :=
    fun t ht => tg_slice hφ ht
  choose Cm hCm' using hCm
  set Cj : ℕ → ℝ := fun m => max (Cm m) 0 with hCj
  have hAd := gtA_admH_Sp (O := O) hK hsub 4 (by norm_num) 3 Cj
  have hsb := gtw_smoothBdd_symbol (isSymbol_potSymH hd.toIsAK hAd (le_refl 4)) (fun p hp => hp)
    (gtA_bdd_Sp n 4 3 Cj δ K)
  obtain ⟨Cp, hCp⟩ := hsb.2 0
  have hgraph : ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) 5, graphH (fun y => φ (t, y)) x ∈ O :=
    fun t ht x hx => (lcA_graphH_mem (by norm_num) _ x).2 (hKU (hK5 t ht x hx))
  have hdrift : ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) 3,
      |potSymH d (jp 4 (fun y => φ (t, y)) x)| ≤ Cp := by
    intro t ht x hx
    have hx5 := hB35 hx
    have hmem : jp 4 (fun y => φ (t, y) - φ (t, x)) x ∈ gtASp n 4 3 Cj δ K := by
      refine ⟨fun _ => ?_, mem_ball_zero_iff.1 hx, fun m => ?_⟩
      · show (lowH (jp 4 (fun y => φ (t, y) - φ (t, x)) x) : QH n) ∈ Metric.thickening δ K
        rw [lcA_lowH_jp_sub_const (by norm_num) isOpen_ball (hsl t ht) hx5]
        exact Metric.self_subset_thickening hδ K (hK5 t ht x hx5)
      · show ‖jet (m : ℕ) (fun y => φ (t, y) - φ (t, x)) x‖ < Cj m + 1
        by_cases hm0 : (m : ℕ) = 0
        · rw [hm0, norm_jet_zero]
          have h0 : 0 ≤ Cj 0 := le_max_right _ _
          simp only [sub_self, norm_zero]
          linarith
        · rw [lc_jet_sub_const isOpen_ball (hsl t ht) hx5 _ (by omega)]
          have h1 := hCm' (m : ℕ) (by omega) t ht x hx
          have h2' : Cm m ≤ Cj m := le_max_left _ _
          linarith
    have := hCp _ hmem
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    rw [← lcA_potSymH_sub_const hd isOpen_ball (hsl t ht) hx5 (φ (t, x)) (le_refl 4)
      (hgraph t ht x hx5)]
    exact this
  -- the choice of `t₂`
  set M : ℝ := |Cp| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  set t₂ : ℝ := (t₀ + T) / 2 with ht₂def
  have ht₂ : t₂ ∈ Ioo t₀ T := ⟨by linarith, by linarith⟩
  have hsubI : ∀ t ∈ Ioo t₂ T, t ∈ Ioo t₀ T := fun t ht => ⟨by linarith [ht.1, ht₂.1], ht.2⟩
  have htime : ∀ t ∈ Ioo t₂ T, |φ (t, 0) - φ (t₂, 0)| ≤ M * (T - t₀) := by
    intro t ht
    have h := (convex_Ioo t₀ T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => φ (s, 0)) (f' := fun s => potSymH d (jp 4 (fun y => φ (s, y)) 0)) (C := M)
      (fun s hs => (hder s hs 0 (mem_ball_self (by norm_num))).hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs]
        exact (hdrift s hs 0 (mem_ball_self (by norm_num))).trans (le_abs_self _))
      ht₂ (hsubI t ht)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    calc |φ (t, 0) - φ (t₂, 0)| ≤ M * |t - t₂| := h
      _ ≤ M * (T - t₀) := by
          refine mul_le_mul_of_nonneg_left ?_ hM0
          rw [abs_of_pos (by linarith [ht.1])]
          linarith [ht.2, ht₂.1]
  have hspace : ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) 3, |φ (t, x) - φ (t, 0)| ≤ Cj 1 * 3 := by
    intro t ht x hx
    have h := (convex_ball (0 : 𝔼) 3).norm_image_sub_le_of_norm_fderiv_le
      (f := fun y => φ (t, y)) (C := Cj 1)
      (fun y hy => ((hsl t ht).contDiffAt (isOpen_ball.mem_nhds (hB35 hy))).differentiableAt
        (by simp))
      (fun y hy => by
        refine (cb_norm_fderiv_le _ _).trans ?_
        rw [← cb_norm_jet_one]
        exact (hCm' 1 le_rfl t ht y hy).trans (le_max_left _ _))
      (mem_ball_self (by norm_num)) hx
    simp only [Real.norm_eq_abs, sub_zero] at h
    have hxn : ‖x‖ < 3 := by simpa using hx
    have h0 : 0 ≤ Cj 1 := le_max_right _ _
    nlinarith
  set c₂ : ℝ := φ (t₂, 0) with hc₂
  have hS3 : Ioo t₂ T ×ˢ ball (0 : 𝔼) 3 ⊆ Ioo t₀ T ×ˢ ball (0 : 𝔼) 5 :=
    prod_mono (Ioo_subset_Ioo_left ht₂.1.le) hB35
  have hF : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => φ q - c₂) (Ioo t₂ T ×ˢ ball (0 : 𝔼) 3) :=
    (hφ.sub contDiffOn_const).mono hS3
  have heq : ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) 3,
      HasDerivAt (fun s => φ (s, q.2) - c₂)
        (potSymH d (jp 4 (fun y => φ (q.1, y) - c₂) q.2)) q.1 := by
    intro q hq
    have hqO := hS3 hq
    have := (hder q.1 hqO.1 q.2 hqO.2).sub_const c₂
    exact this.congr_deriv
      (lcA_potSymH_sub_const hd isOpen_ball (hsl q.1 hqO.1) hqO.2 c₂ (le_refl 4)
        (hgraph q.1 hqO.1 q.2 hqO.2)).symm
  have hlowS : ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) 3,
      lowH (jp 4 (fun y => φ (q.1, y) - c₂) q.2) ∈ K := by
    intro q hq
    have hqO := hS3 hq
    rw [lcA_lowH_jp_sub_const (by norm_num) isOpen_ball (hsl q.1 hqO.1) hqO.2]
    exact hK5 q.1 hqO.1 q.2 hqO.2
  have hbd : ∀ m : ℕ, ∃ C : ℝ, ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) 3,
      ‖jet m (fun y => φ (q.1, y) - c₂) q.2‖ ≤ C := by
    intro m
    by_cases hm : 1 ≤ m
    · refine ⟨Cm m, fun q hq => ?_⟩
      rw [lc_jet_sub_const isOpen_ball (hsl q.1 (hS3 hq).1) (hB35 hq.2) c₂ hm]
      exact hCm' m hm q.1 (hS3 hq).1 q.2 hq.2
    · have : m = 0 := by omega
      subst this
      refine ⟨Cj 1 * 3 + M * (T - t₀), fun q hq => ?_⟩
      rw [norm_jet_zero, Real.norm_eq_abs]
      have e1 := hspace q.1 (hS3 hq).1 q.2 hq.2
      have e2 := htime q.1 hq.1
      calc |φ (q.1, q.2) - c₂| = |(φ (q.1, q.2) - φ (q.1, 0)) + (φ (q.1, 0) - φ (t₂, 0))| := by
            congr 1; ring
        _ ≤ |φ (q.1, q.2) - φ (q.1, 0)| + |φ (q.1, 0) - φ (t₂, 0)| := abs_add_le _ _
        _ ≤ Cj 1 * 3 + M * (T - t₀) := add_le_add e1 e2
  obtain ⟨hGb, hVb⟩ := graph_iteratedFDeriv_boundedH hd hK hKU
    (F := fun q : ℝ × 𝔼 => φ q - c₂) hF heq hlowS hbd
  exact ⟨t₂, ht₂, c₂, hlowS, hGb, hVb⟩

end Shift

/-- info: 'CWFlow.AK.lcA_ode_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lcA_ode_comp

/-- info: 'CWFlow.AK.lcA_shift_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lcA_shift_bounds

/-- info: 'CWFlow.AK.lcA_vSymH_sub_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lcA_vSymH_sub_const

end CWFlow.AK
