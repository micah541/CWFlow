import CWFlow.Extension.GraphTower
import CWFlow.Tier3.GaugeTermH
import CWFlow.Tier3.GraphBridgeHPot

/-!
# Bounded derivatives of the graph function in space and time, variable metric (tier 3, P14l-b)

Variable-`h` version of `Extension/GraphTower.lean`.  If `F (t, x)` solves `∂ₜF = potSymH d (jp 4 F_t x)` on
`(a, b) × B_r`, the jets `lowH (jp 4 F_t x)` stay in a compact subset `K` of `UH n O` (`O` Darboux data `d`) and
all spatial jets are bounded, then all joint `(t, x)`-derivatives of `F` and of `vSymH d (jp 5 F_t x) c` are
bounded (`graph_iteratedFDeriv_boundedH`).  Instance of the abstract tower lemma `tower_bounded` with
`Z N q = jp N F_{q.1} q.2`; the metric independent parts (`gtwM`, `gtwT`, `gtwProj`, `gtw_loc`,
`gtw_smoothBdd_symbol`, ...) are imported from tier 1.

* `gtA_lowH_jp_eq`: `lowH (jp N φ x)` does not depend on `N ≥ 3`;
* `gtA_potSymH_jp_eq`: `potSymH d (jp N φ x)` does not depend on `N ≥ 4` (graph `∈ O`).
-/

open Set Metric
open CWFlow.Interp
open scoped ContDiff Topology

namespace CWFlow.AK

open CWFlow.Extension

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### Independence of the order -/

theorem gtA_lowH_jp_eq {N : ℕ} (hN : 3 ≤ N) (φ : 𝔼 → ℝ) (x : 𝔼) :
    (lowH (jp N φ x) : QH n) = lowH (jp 4 φ x) :=
  Prod.ext (by rw [lowH_jp_fst, lowH_jp_fst])
    (Prod.ext (by rw [lowH_jp_one hN, lowH_jp_one (by norm_num)])
      (Prod.ext (by rw [lowH_jp_two hN, lowH_jp_two (by norm_num)])
        (by rw [lowH_jp_three hN, lowH_jp_three (by norm_num)])))

theorem gtA_potSymH_jp_eq {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hd : IsDarboux d O) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ ∞ φ) {N : ℕ} (hN : 4 ≤ N) {x : 𝔼}
    (hx : lowH (jp 4 φ x) ∈ UH n O) : potSymH d (jp N φ x) = potSymH d (jp 4 φ x) := by
  have hg : graphH φ x ∈ O := by
    rw [← wPt_lowH_jp (N := 4) (by norm_num) φ x]
    exact hx
  exact (potH_graphH_eq_potSymH hd hφ hN hg).symm.trans (potH_graphH_eq_potSymH hd hφ le_rfl hg)

theorem gtA_lowH_gtwProj {N : ℕ} (hN : 3 ≤ N) (p : P n (N + 4)) :
    (lowH (gtwProj n N p) : QH n) = lowH p := by
  have h : ∀ m : ℕ, m ≤ 3 → slotOrZero (n := n) N m (gtwProj n N p) = slotOrZero (n := n) (N + 4) m p := by
    intro m hm
    have h1 : m < N + 1 := by omega
    have h2 : m < N + 4 + 1 := by omega
    simp only [slotOrZero, dif_pos h1, dif_pos h2]
    rfl
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  refine Prod.ext rfl (Prod.ext h1 (Prod.ext ?_ ?_))
  · exact h2
  · exact h3

/-! ### The tower operator -/

/-- The operator `Λ N` of the tower: the derivative of `q ↦ jp N F_{q.1} q.2` in terms of the jets of order
`N + 4`. -/
noncomputable def gtAΛ (d : AKData (Fin n ⊕ Fin n)) (N : ℕ) (x : ℝ × P n (N + 4)) :
    ℝ × 𝔼 →L[ℝ] P n N :=
  (ContinuousLinearMap.inl ℝ 𝔼 (J n N)).comp (ContinuousLinearMap.snd ℝ ℝ 𝔼) + gtwM n N x.2 +
    ∑ m : Fin (N + 1), gtwT n N m (jetSym (potSymH d : P n (N + 4) → ℝ) (m : ℕ) x.2)

theorem gtAΛ_apply (d : AKData (Fin n ⊕ Fin n)) (N : ℕ) (t : ℝ) (p : P n (N + 4)) (τ : ℝ) (v : 𝔼) :
    gtAΛ d N (t, p) (τ, v) =
      (v, fun m : Fin (N + 1) => contract v (p.2 ⟨(m : ℕ) + 1, by omega⟩ : Z n ((m : ℕ) + 1)) +
        τ • jetSym (potSymH d : P n (N + 4) → ℝ) (m : ℕ) p) := by
  have h1 : gtwM n N p (τ, v) = (0, fun m : Fin (N + 1) =>
      contract v (p.2 ⟨(m : ℕ) + 1, by omega⟩ : Z n ((m : ℕ) + 1))) := by
    have := gtw_sum_injSlot n N (fun m : Fin (N + 1) =>
      contract v (p.2 ⟨(m : ℕ) + 1, by omega⟩ : Z n ((m : ℕ) + 1)))
    rw [← this]
    simp only [gtwM, sum_apply, ContinuousLinearMap.comp_apply]
    exact Finset.sum_congr rfl fun m _ => rfl
  have h2 : (∑ m : Fin (N + 1), gtwT n N m (jetSym (potSymH d : P n (N + 4) → ℝ) (m : ℕ) p)) (τ, v) =
      τ • ((0 : 𝔼), fun m : Fin (N + 1) => jetSym (potSymH d : P n (N + 4) → ℝ) (m : ℕ) p) := by
    rw [← gtw_sum_injSlot n N (fun m : Fin (N + 1) =>
      jetSym (potSymH d : P n (N + 4) → ℝ) (m : ℕ) p), Finset.smul_sum]
    simp [gtwT]
  simp only [gtAΛ, add_apply, h1, h2]
  refine Prod.ext (by simp) ?_
  funext m
  simp

/-! ### The derivative of the tower map -/

theorem gtA_dt_eq {d : AKData (Fin n ⊕ Fin n)} {a b r : ℝ} {F : ℝ × 𝔼 → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ioo a b ×ˢ ball (0 : 𝔼) r))
    (heq : ∀ q ∈ Ioo a b ×ˢ ball (0 : 𝔼) r,
      HasDerivAt (fun s => F (s, q.2)) (potSymH d (jp 4 (fun y => F (q.1, y)) q.2)) q.1)
    {t : ℝ} {y : 𝔼} (hq : (t, y) ∈ Ioo a b ×ˢ ball (0 : 𝔼) r) :
    dt F (t, y) = potSymH d (jp 4 (fun y' => F (t, y')) y) := by
  have hU : IsOpen (Ioo a b ×ˢ ball (0 : 𝔼) r) := isOpen_Ioo.prod isOpen_ball
  have hd : DifferentiableAt ℝ F (t, y) :=
    (hF.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hc : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : 𝔼)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  exact (hd.hasFDerivAt.comp_hasDerivAt t hc).unique (heq (t, y) hq)

theorem gtA_jet_dt {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hd : IsDarboux d O) {K : Set (QH n)} (hK : IsCompact K) (hKU : K ⊆ UH n O)
    {a b r : ℝ} {F : ℝ × 𝔼 → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ioo a b ×ˢ ball (0 : 𝔼) r))
    (heq : ∀ q ∈ Ioo a b ×ˢ ball (0 : 𝔼) r,
      HasDerivAt (fun s => F (s, q.2)) (potSymH d (jp 4 (fun y => F (q.1, y)) q.2)) q.1)
    (hlow : ∀ q ∈ Ioo a b ×ˢ ball (0 : 𝔼) r, lowH (jp 4 (fun y => F (q.1, y)) q.2) ∈ K)
    {t : ℝ} {x : 𝔼} (hq : (t, x) ∈ Ioo a b ×ˢ ball (0 : 𝔼) r) (N m : ℕ) (hm : m ≤ N) :
    jet m (fun y => dt F (t, y)) x =
      jetSym (potSymH d : P n (N + 4) → ℝ) m (jp (N + 4) (fun y => F (t, y)) x) := by
  obtain ⟨G, ρ, hρ, hsub, hG, hGF⟩ := gtw_loc hF hq.2
  have ht : t ∈ Ioo a b := hq.1
  set φ : 𝔼 → ℝ := fun y => G (t, y) with hφdef
  have hφ : ContDiff ℝ ∞ φ := contDiff_slice isOpen_Ioo hG ht
  have hx : x ∈ ball x ρ := mem_ball_self hρ
  have hjp : ∀ M : ℕ, ∀ y ∈ ball x ρ, jp M (fun y' => F (t, y')) y = jp M φ y := fun M y hy =>
    gtw_jp_congr M isOpen_ball (fun y' hy' => (hGF t ht y' hy').symm) hy
  have hlowφ : ∀ y ∈ ball x ρ, lowH (jp 4 φ y) ∈ K := by
    intro y hy
    have := hlow (t, y) ⟨ht, hsub hy⟩
    simp only at this
    rwa [hjp 4 y hy] at this
  have hev : (fun y => dt F (t, y)) =ᶠ[nhds x] (fun y => potSymH d (jp (N + 4) φ y)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [gtA_dt_eq hF heq ⟨ht, hsub hy⟩, hjp 4 y hy,
      (gtA_potSymH_jp_eq hd hφ (N := N + 4) (by omega) (hKU (hlowφ y hy))).symm]
  rw [jet_congr_of_eventuallyEq hev m, hjp (N + 4) x hx]
  obtain ⟨A, hA, hsubA⟩ := exists_admH_of_compact (N := N + 4) hd.isOpen hK hKU
    ‖(jp (N + 4) φ x).2 0‖
  have hmemA : jp (N + 4) φ x ∈ A := by
    refine hsubA ⟨?_, le_rfl⟩
    rw [gtA_lowH_jp_eq (by omega)]
    exact hlowφ x hx
  exact jet_symbol_jp (isSymbol_potSymH hd.toIsAK hA (by omega)) hA.hlow m (by omega) hφ hmemA

theorem gtA_hasFDerivAt {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hd : IsDarboux d O) {K : Set (QH n)} (hK : IsCompact K) (hKU : K ⊆ UH n O)
    {a b r : ℝ} {F : ℝ × 𝔼 → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ioo a b ×ˢ ball (0 : 𝔼) r))
    (heq : ∀ q ∈ Ioo a b ×ˢ ball (0 : 𝔼) r,
      HasDerivAt (fun s => F (s, q.2)) (potSymH d (jp 4 (fun y => F (q.1, y)) q.2)) q.1)
    (hlow : ∀ q ∈ Ioo a b ×ˢ ball (0 : 𝔼) r, lowH (jp 4 (fun y => F (q.1, y)) q.2) ∈ K)
    {t : ℝ} {x : 𝔼} (hq : (t, x) ∈ Ioo a b ×ˢ ball (0 : 𝔼) r) (N : ℕ) :
    HasFDerivAt (fun q : ℝ × 𝔼 => jp N (fun y => F (q.1, y)) q.2)
      (gtAΛ d N (t, jp (N + 4) (fun y => F (t, y)) x)) (t, x) := by
  have hU : IsOpen (Ioo a b ×ˢ ball (0 : 𝔼) r) := isOpen_Ioo.prod isOpen_ball
  obtain ⟨G, ρ, hρ, hsub, hG, hGF⟩ := gtw_loc hF hq.2
  have ht : t ∈ Ioo a b := hq.1
  set φ : 𝔼 → ℝ := fun y => G (t, y) with hφdef
  have hφ : ContDiff ℝ ∞ φ := contDiff_slice isOpen_Ioo hG ht
  have hx : x ∈ ball x ρ := mem_ball_self hρ
  have hjp : ∀ M : ℕ, ∀ t' ∈ Ioo a b, ∀ y ∈ ball x ρ,
      jp M (fun y' => F (t', y')) y = jp M (fun y' => G (t', y')) y := fun M t' ht' y hy =>
    gtw_jp_congr M isOpen_ball (fun y' hy' => (hGF t' ht' y' hy').symm) hy
  set Zt : ℝ × 𝔼 → P n N := fun q => jp N (fun y => G (q.1, y)) q.2 with hZt
  have hZ : ContDiffOn ℝ ∞ Zt (Ioo a b ×ˢ (univ : Set 𝔼)) := contDiffOn_jp_slice isOpen_Ioo hG
  have hat : ContDiffAt ℝ ∞ Zt (t, x) :=
    hZ.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
  have hD : HasFDerivAt Zt (fderiv ℝ Zt (t, x)) (t, x) :=
    (hat.differentiableAt (by simp)).hasFDerivAt
  have hevZ : (fun q : ℝ × 𝔼 => jp N (fun y => F (q.1, y)) q.2) =ᶠ[𝓝 (t, x)] Zt := by
    filter_upwards [(isOpen_Ioo.prod (isOpen_ball (x := x) (ε := ρ))).mem_nhds
      (show (t, x) ∈ Ioo a b ×ˢ ball x ρ from ⟨ht, hx⟩)] with q hq'
    exact hjp N q.1 hq'.1 q.2 hq'.2
  refine (hD.congr_of_eventuallyEq hevZ).congr_fderiv ?_
  set D := fderiv ℝ Zt (t, x) with hDdef
  set p : P n (N + 4) := jp (N + 4) (fun y => F (t, y)) x with hp
  have hpp : p = jp (N + 4) φ x := hjp (N + 4) t ht x hx
  have hcurve : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : 𝔼)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h1 := hD.comp_hasDerivAt t hcurve
  have h2 : HasDerivAt (fun s : ℝ => jp N (fun y => F (s, y)) x)
      ((0 : 𝔼), fun m : Fin (N + 1) => jet (m : ℕ) (fun y => dt F (t, y)) x) t := by
    refine (hasDerivAt_const t x).prodMk (hasDerivAt_pi.2 fun m => ?_)
    exact hasDerivAt_jet_slice hU hF (m : ℕ) hq
  have h2' := h2.congr_of_eventuallyEq (f₁ := fun s : ℝ => Zt (s, x)) (by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hjp N s hs x hx).symm)
  have hDt : D ((1 : ℝ), (0 : 𝔼)) =
      ((0 : 𝔼), fun m : Fin (N + 1) => jet (m : ℕ) (fun y => dt F (t, y)) x) := h1.unique h2'
  have hcurve2 : HasFDerivAt (fun y : 𝔼 => (t, y)) (ContinuousLinearMap.inr ℝ ℝ 𝔼) x :=
    hasFDerivAt_prodMk_right t x
  have h3 := hD.comp x hcurve2
  have h4 := hasFDerivAt_jp (N := N) hφ x
  have hDx : D.comp (ContinuousLinearMap.inr ℝ ℝ 𝔼) =
      (ContinuousLinearMap.id ℝ 𝔼).prod
        (ContinuousLinearMap.pi fun m : Fin (N + 1) => fderiv ℝ (jet (m : ℕ) φ) x) :=
    h3.unique h4
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨τ, v⟩ := w
  have hsplit : ((τ, v) : ℝ × 𝔼) = τ • ((1 : ℝ), (0 : 𝔼)) + ((0 : ℝ), v) := by
    ext <;> simp
  have hDv : D ((0 : ℝ), v) = (v, fun m : Fin (N + 1) => fderiv ℝ (jet (m : ℕ) φ) x v) := by
    simpa using congrArg (fun L => L v) hDx
  have hθ : ∀ m : Fin (N + 1), jet (m : ℕ) (fun y => dt F (t, y)) x =
      jetSym (potSymH d : P n (N + 4) → ℝ) (m : ℕ) p := fun m =>
    gtA_jet_dt hd hK hKU hF heq hlow hq N m (by omega)
  have hc : ∀ m : Fin (N + 1), fderiv ℝ (jet (m : ℕ) φ) x v =
      contract v (p.2 ⟨(m : ℕ) + 1, by omega⟩ : Z n ((m : ℕ) + 1)) := fun m => by
    rw [fderiv_jet_eq_contract hφ, hpp]
    rfl
  conv_lhs => rw [hsplit]
  rw [map_add, map_smul, hDt, hDv, gtAΛ_apply]
  refine Prod.ext (by simp) ?_
  funext m
  simp [hθ, hc, add_comm]

/-! ### The admissible bounded sets -/

/-- The bounded admissible set in jet space (the condition on `lowH` is only imposed when the jet space
contains the slots `1, 2, 3`). -/
def gtASp (n N : ℕ) (r : ℝ) (C : ℕ → ℝ) (δ : ℝ) (K : Set (QH n)) : Set (P n N) :=
  {p | (3 ≤ N → (lowH p : QH n) ∈ Metric.thickening δ K) ∧ ‖p.1‖ < r ∧
    ∀ m : Fin (N + 1), ‖p.2 m‖ < C m + 1}

theorem gtA_isOpen_Sp (n N : ℕ) (r : ℝ) (C : ℕ → ℝ) (δ : ℝ) (K : Set (QH n)) :
    IsOpen (gtASp n N r C δ K) := by
  have h3 : IsOpen {p : P n N | ∀ m : Fin (N + 1), ‖p.2 m‖ < C m + 1} := by
    have : {p : P n N | ∀ m : Fin (N + 1), ‖p.2 m‖ < C m + 1} =
        ⋂ m : Fin (N + 1), {p : P n N | ‖p.2 m‖ < C m + 1} := by
      ext p; simp
    rw [this]
    exact isOpen_iInter_of_finite fun m =>
      isOpen_lt (continuous_norm.comp ((continuous_apply m).comp continuous_snd)) continuous_const
  have h2 : IsOpen {p : P n N | ‖p.1‖ < r} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h1 : IsOpen {p : P n N | 3 ≤ N → (lowH p : QH n) ∈ Metric.thickening δ K} := by
    by_cases hN : 3 ≤ N
    · have : {p : P n N | 3 ≤ N → (lowH p : QH n) ∈ Metric.thickening δ K} =
          (lowH : P n N →L[ℝ] QH n) ⁻¹' Metric.thickening δ K := by
        ext p; simp [hN]
      rw [this]
      exact Metric.isOpen_thickening.preimage (lowH : P n N →L[ℝ] QH n).continuous
    · have : {p : P n N | 3 ≤ N → (lowH p : QH n) ∈ Metric.thickening δ K} = univ := by
        ext p; simp [hN]
      rw [this]; exact isOpen_univ
  exact h1.inter (h2.inter h3)

theorem gtA_bdd_Sp (n N : ℕ) (r : ℝ) (C : ℕ → ℝ) (δ : ℝ) (K : Set (QH n)) :
    Bornology.IsBounded (gtASp n N r C δ K) := by
  refine isBounded_iff_forall_norm_le.2 ⟨max r (∑ m : Fin (N + 1), (|C m| + 1)), fun p hp => ?_⟩
  obtain ⟨-, h1, h2⟩ := hp
  have hM : 0 ≤ ∑ m : Fin (N + 1), (|C m| + 1) :=
    Finset.sum_nonneg fun m _ => by positivity
  rw [Prod.norm_def]
  refine max_le_max h1.le ((pi_norm_le_iff_of_nonneg hM).2 fun m => ?_)
  have h3 : |C m| + 1 ≤ ∑ m : Fin (N + 1), (|C m| + 1) :=
    Finset.single_le_sum (f := fun m : Fin (N + 1) => |C m| + 1) (fun m _ => by positivity)
      (Finset.mem_univ m)
  have := h2 m
  have h4 : C m + 1 ≤ |C m| + 1 := by linarith [le_abs_self (C m)]
  linarith

theorem gtA_admH_Sp {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} {K : Set (QH n)} (hK : IsCompact K)
    {δ : ℝ} (hsub : Metric.cthickening δ K ⊆ UH n O) (N : ℕ) (hN : 3 ≤ N) (r : ℝ) (C : ℕ → ℝ) :
    AdmH O (gtASp n N r C δ K) := by
  refine ⟨gtA_isOpen_Sp n N r C δ K, ⟨Metric.cthickening δ K, hK.cthickening, hsub, ?_⟩,
    ⟨C 0 + 1, fun p hp => ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact Metric.thickening_subset_cthickening _ _ (hp.1 hN)
  · exact (hp.2.2 0).le

theorem gtA_smoothBdd_Λ {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hd : IsAK d O) {K : Set (QH n)} (hK : IsCompact K) {δ : ℝ}
    (hsub : Metric.cthickening δ K ⊆ UH n O) (N : ℕ) (a b r : ℝ) (C : ℕ → ℝ) :
    SmoothBdd (Ioo a b ×ˢ gtASp n (N + 4) r C δ K) (gtAΛ d N) := by
  have hSp := gtA_isOpen_Sp n (N + 4) r C δ K
  have hbd := gtA_bdd_Sp n (N + 4) r C δ K
  have hAd := gtA_admH_Sp hK hsub (N + 4) (by omega) r C (O := O)
  have hS : IsOpen (Ioo a b ×ˢ gtASp n (N + 4) r C δ K) := isOpen_Ioo.prod hSp
  have hmaps : MapsTo (ContinuousLinearMap.snd ℝ ℝ (P n (N + 4)))
      (Ioo a b ×ˢ gtASp n (N + 4) r C δ K) (gtASp n (N + 4) r C δ K) := fun x hx => hx.2
  have f1 : SmoothBdd (Ioo a b ×ˢ gtASp n (N + 4) r C δ K)
      (fun _ => (ContinuousLinearMap.inl ℝ 𝔼 (J n N)).comp
        (ContinuousLinearMap.snd ℝ ℝ 𝔼)) := tw_smoothBdd_const _ _
  have f2 : SmoothBdd (Ioo a b ×ˢ gtASp n (N + 4) r C δ K) (fun x => gtwM n N x.2) :=
    tw_smoothBdd_comp_clm hSp (ContinuousLinearMap.snd ℝ ℝ (P n (N + 4))) hmaps
      (gtw_smoothBdd_clm hbd (gtwM n N))
  have f3 : SmoothBdd (Ioo a b ×ˢ gtASp n (N + 4) r C δ K) (fun x =>
      ∑ m : Fin (N + 1), gtwT n N m (jetSym (potSymH d : P n (N + 4) → ℝ) (m : ℕ) x.2)) := by
    refine gtw_smoothBdd_sum hS Finset.univ fun m _ => ?_
    have hsym := isSymbol_jetSym (isSymbol_potSymH hd hAd (by omega)) hAd.hlow (m : ℕ)
      (by have := m.2; omega)
    have hf : SmoothBdd (Ioo a b ×ˢ gtASp n (N + 4) r C δ K) (fun x =>
        jetSym (potSymH d : P n (N + 4) → ℝ) (m : ℕ) x.2) :=
      tw_smoothBdd_comp_clm hSp (ContinuousLinearMap.snd ℝ ℝ (P n (N + 4))) hmaps
        (gtw_smoothBdd_symbol hsym (fun p hp => hp) hbd)
    exact tw_smoothBdd_clm_left hS (gtwT n N m) hf
  exact tw_smoothBdd_add hS (tw_smoothBdd_add hS f1 f2) f3

/-! ### The main theorem -/

theorem graph_iteratedFDeriv_boundedH {d : AKData (Fin n ⊕ Fin n)}
    {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hd : IsDarboux d O) {K : Set (QH n)}
    (hK : IsCompact K) (hKU : K ⊆ UH n O) {a b r : ℝ} {F : ℝ × 𝔼 → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ioo a b ×ˢ ball (0 : 𝔼) r))
    (heq : ∀ q ∈ Ioo a b ×ˢ ball (0 : 𝔼) r,
      HasDerivAt (fun s => F (s, q.2)) (potSymH d (jp 4 (fun y => F (q.1, y)) q.2)) q.1)
    (hlow : ∀ q ∈ Ioo a b ×ˢ ball (0 : 𝔼) r, lowH (jp 4 (fun y => F (q.1, y)) q.2) ∈ K)
    (hbd : ∀ m : ℕ, ∃ C : ℝ, ∀ q ∈ Ioo a b ×ˢ ball (0 : 𝔼) r,
      ‖jet m (fun y => F (q.1, y)) q.2‖ ≤ C) :
    (∀ k : ℕ, ∃ C : ℝ, ∀ q ∈ Ioo a b ×ˢ ball (0 : 𝔼) r, ‖iteratedFDeriv ℝ k F q‖ ≤ C) ∧
    (∀ (k : ℕ) (c : Fin n), ∃ C : ℝ, ∀ q ∈ Ioo a b ×ˢ ball (0 : 𝔼) r,
      ‖iteratedFDeriv ℝ k (fun q : ℝ × 𝔼 => vSymH d (jp 5 (fun y => F (q.1, y)) q.2) c) q‖ ≤ C) := by
  have hU : IsOpen (Ioo a b ×ˢ ball (0 : 𝔼) r) := isOpen_Ioo.prod isOpen_ball
  choose C hC using hbd
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open (isOpen_UH hd.isOpen) hKU
  let Zf : ∀ N : ℕ, ℝ × 𝔼 → P n N := fun N q => jp N (fun y => F (q.1, y)) q.2
  let S : ∀ N : ℕ, Set (ℝ × P n N) := fun N => Ioo a b ×ˢ gtASp n N r C δ K
  have hS : ∀ N, IsOpen (S N) := fun N => isOpen_Ioo.prod (gtA_isOpen_Sp n N r C δ K)
  have hSb : ∀ N, Bornology.IsBounded (S N) := fun N =>
    (Metric.isBounded_Ioo a b).prod (gtA_bdd_Sp n N r C δ K)
  have hmem : ∀ N, ∀ q ∈ Ioo a b ×ˢ ball (0 : 𝔼) r, (q.1, Zf N q) ∈ S N := by
    intro N q hq
    refine ⟨hq.1, fun hN => ?_, ?_, fun m => ?_⟩
    · show (lowH (jp N (fun y => F (q.1, y)) q.2) : QH n) ∈ Metric.thickening δ K
      rw [gtA_lowH_jp_eq hN]
      exact Metric.self_subset_thickening hδ K (hlow q hq)
    · have := hq.2
      rwa [mem_ball_zero_iff] at this
    · exact lt_of_le_of_lt (hC (m : ℕ) q hq) (lt_add_one _)
  have hSπ : ∀ N, ∀ p ∈ S (N + 4), (p.1, gtwProj n N p.2) ∈ S N := by
    intro N p hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    refine ⟨h1, fun hN => ?_, h3, fun m => h4 ⟨(m : ℕ), by omega⟩⟩
    show (lowH (gtwProj n N p.2) : QH n) ∈ Metric.thickening δ K
    rw [gtA_lowH_gtwProj hN]
    exact h2 (by omega)
  have hΛ : ∀ N, SmoothBdd (S (N + 4)) (gtAΛ d N) := fun N =>
    gtA_smoothBdd_Λ hd.toIsAK hK hsub N a b r C
  have hZ : ∀ N, ∀ q ∈ Ioo a b ×ˢ ball (0 : 𝔼) r,
      HasFDerivAt (Zf N) (gtAΛ d N (q.1, Zf (N + 4) q)) q := fun N q hq =>
    gtA_hasFDerivAt hd hK hKU hF heq hlow (t := q.1) (x := q.2) hq N
  have key : ∀ (N : ℕ) (G : ℝ × P n N → ℝ), SmoothBdd (S N) G → ∀ k : ℕ, ∃ C : ℝ,
      ∀ q ∈ Ioo a b ×ˢ ball (0 : 𝔼) r, ‖iteratedFDeriv ℝ k (fun q => G (q.1, Zf N q)) q‖ ≤ C :=
    fun N G hG =>
    tower_bounded (𝕁 := fun N => P n N) hU Zf 4 (fun N => gtwProj n N)
      (fun N q _ => (gtwProj_jp N _ _).symm) (gtAΛ d) S hS hmem hSπ hΛ hZ N G hG
  refine ⟨?_, ?_⟩
  · let L0 : ℝ × P n 0 →L[ℝ] ℝ :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 0 → Fin n => ℝ) (fun i => i.elim0)).comp
        (slotN (n := n) (N := 0) 0)).comp (ContinuousLinearMap.snd ℝ ℝ (P n 0))
    have hG : SmoothBdd (S 0) (fun p => L0 p) := gtw_smoothBdd_clm (hSb 0) L0
    have hE : (fun q : ℝ × 𝔼 => L0 (q.1, Zf 0 q)) = F := by
      funext q
      show (slotN (n := n) (N := 0) 0 (jp 0 (fun y => F (q.1, y)) q.2)) (fun i => i.elim0) = F q
      rw [slotN_jp 0 le_rfl, jet_apply, iteratedFDeriv_zero_apply]
    intro k
    simpa [hE] using key 0 _ hG k
  · intro k c
    have hAd5 := gtA_admH_Sp (O := O) hK hsub 5 (by norm_num) r C
    have hsym := isSymbol_vSymH hd.toIsAK hAd5 (le_refl 5) c
    have hmaps : MapsTo (ContinuousLinearMap.snd ℝ ℝ (P n 5)) (S 5) (gtASp n 5 r C δ K) :=
      fun x hx => hx.2
    have hG : SmoothBdd (S 5) (fun p => vSymH d p.2 c) :=
      tw_smoothBdd_comp_clm (gtA_isOpen_Sp n 5 r C δ K) (ContinuousLinearMap.snd ℝ ℝ (P n 5)) hmaps
        (gtw_smoothBdd_symbol hsym (fun p hp => hp) (gtA_bdd_Sp n 5 r C δ K))
    exact key 5 _ hG k

/-- info: 'CWFlow.AK.graph_iteratedFDeriv_boundedH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms graph_iteratedFDeriv_boundedH

end CWFlow.AK
