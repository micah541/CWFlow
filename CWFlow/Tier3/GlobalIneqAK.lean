import CWFlow.Tier3.GlobalIneqAKAux
import CWFlow.Tier3.ChartDerivAKU
import CWFlow.Interp.EnergyGronwall

/-!
# The global differential inequality for the energies on an almost Kähler target (P14k)

**Chen–Warren Prop. 4.2, tier 3.**  Along a flow `Φ` (`IsFlowAKM`) of Lagrangian immersions of a compact manifold `M`
into a compact almost Kähler manifold with `|A|² ≤ K²` and the volume bounded by `V₀` at time `t₀`,
`E_k' ≤ C (1 + Σ_{l ≤ k} E_l)` at `t₀` (`exists_const_energy_ineqAK`), for `k ≥ 1`.  The proof is that of
`Extension/GlobalIneq.lean`: the setup `exists_global_setupAK'` (graph charts, partition of unity), the chart inequalities
(G1) `exists_const_net_energy_derivAK`, (G2) `exists_const_chart_topAK`, (G3) `exists_const_chart_nextAK`,
Lemma 4.13 `exists_const_energy3_le_energyAK`, and `absorb_le`.  The hypotheses are those of `exists_global_setupAK'`.
-/

open Set Function Metric MeasureTheory Filter
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

/-! ### Real-number lemmas (copies of `gi_*` of `Extension/GlobalIneq.lean`) -/

theorem gkr_sum_le {N N₀ : ℕ} (hN : N ≤ N₀) (f : Fin N → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j, f j ≤ b) : ∑ j, f j ≤ N₀ * b := by
  calc ∑ j, f j ≤ ∑ _j : Fin N, b := Finset.sum_le_sum fun j _ => h j
    _ = N * b := by simp
    _ ≤ N₀ * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hb

theorem gkr_sum_lin {N N₀ : ℕ} (hN : N ≤ N₀) (D 𝔇 : Fin N → ℝ) (l : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j, D j ≤ l * 𝔇 j + b) : ∑ j, D j ≤ l * ∑ j, 𝔇 j + N₀ * b := by
  have := gkr_sum_le hN (fun j => D j - l * 𝔇 j) hb (fun j => by linarith [h j])
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
  linarith

theorem gkr_alg1 {lam 𝔇 Ds ε ε' cD Cc N₀ C2 S Y X : ℝ} (hε : 0 < ε)
    (hε' : ε' * (2 * N₀ * C2 + 1) = ε) (hε'0 : 0 ≤ ε') (hS : 0 ≤ S) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : Ds ≤ -lam * 𝔇 + N₀ * (2 * ε' * C2 * (1 + S + Y + X) + cD * (Cc * (1 + S + Y)))) :
    Ds ≤ -lam * 𝔇 + ε * (X + Y) + (ε + cD * N₀ * Cc) * (1 + S + Y) := by
  have hk : 2 * ε' * N₀ * C2 ≤ ε := by nlinarith
  have hW : 0 ≤ 1 + S + Y + X := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hk hW, mul_nonneg hε.le hY]

theorem gkr_alg2 {A₂ N₀ Cc 𝔇 Xs S Y : ℝ} (hA₂ : 0 ≤ A₂) (hN₀ : 0 ≤ N₀) (hCc : 0 ≤ Cc)
    (h𝔇 : 0 ≤ 𝔇) (hS : 0 ≤ S) (hY : 0 ≤ Y)
    (h : Xs ≤ A₂ * 𝔇 + N₀ * (A₂ * (Cc * (1 + S + Y)))) :
    Xs ≤ (A₂ * N₀ * Cc + A₂ + 1) * 𝔇 + (A₂ * N₀ * Cc + A₂ + 1) * (1 + Y + S) := by
  have h0 : 0 ≤ A₂ * N₀ * Cc := by positivity
  nlinarith [mul_nonneg (by linarith : 0 ≤ A₂ * N₀ * Cc + 1) h𝔇,
    mul_nonneg (by linarith : 0 ≤ A₂ + 1) (by linarith : 0 ≤ 1 + Y + S)]

theorem gkr_alg3 {δ ε c S X Y : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε / 2) (hδ2 : δ ≤ 1 / 2) (hc : 0 ≤ c)
    (hS : 0 ≤ S) (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : Y ≤ δ * (1 + S + Y + X) + c * (1 + S)) :
    Y ≤ ε * X + 2 * (1 + c) * (1 + S) := by
  have hS1 : 0 ≤ 1 + S := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hδ hX, mul_le_mul_of_nonneg_right hδ2 hY,
    mul_le_mul_of_nonneg_right hδ2 hS1, mul_nonneg hc hS1]

theorem gkr_per1 {Dj dj B2 e1 e2 lam ε' cD C1 C2 S Y X : ℝ}
    (h1 : Dj ≤ -lam * dj + ε' * B2 + ε' * e2 + cD * (1 + e1)) (hB : B2 ≤ e2)
    (he1 : e1 ≤ C1 * (1 + (S + Y))) (he2 : e2 ≤ C2 * (1 + (S + Y + X)))
    (hε' : 0 ≤ ε') (hcD : 0 ≤ cD) (hC1 : 0 ≤ C1) (hS : 0 ≤ S) (hY : 0 ≤ Y) :
    Dj ≤ -lam * dj + (2 * ε' * C2 * (1 + S + Y + X) + cD * ((1 + C1) * (1 + S + Y))) := by
  have h5 := mul_le_mul_of_nonneg_left (hB.trans he2) hε'
  have h7 := mul_le_mul_of_nonneg_left he2 hε'
  have h3 : C1 * (1 + (S + Y)) ≤ (1 + C1) * (1 + S + Y) := by nlinarith
  have h8 := mul_le_mul_of_nonneg_left (by linarith : 1 + e1 ≤ (1 + C1) * (1 + S + Y)) hcD
  nlinarith

theorem gkr_per2 {Xj dj e1 A₂ C1 S Y : ℝ} (h1 : Xj ≤ A₂ * dj + A₂ * (1 + e1))
    (he1 : e1 ≤ C1 * (1 + (S + Y))) (hA₂ : 0 ≤ A₂) (hC1 : 0 ≤ C1) (hS : 0 ≤ S) (hY : 0 ≤ Y) :
    Xj ≤ A₂ * dj + A₂ * ((1 + C1) * (1 + S + Y)) := by
  have h3 : 1 + e1 ≤ (1 + C1) * (1 + S + Y) := by nlinarith
  have := mul_le_mul_of_nonneg_left h3 hA₂
  linarith

theorem gkr_per3 {Yj B3 e0 e2 e c C0 C2 S Y X : ℝ}
    (h1 : Yj ≤ e * B3 + c * (1 + e0)) (hB : B3 ≤ e2) (he2 : e2 ≤ C2 * (1 + (S + Y + X)))
    (he0 : e0 ≤ C0 * (1 + S)) (he : 0 ≤ e) (hc : 0 ≤ c) (hC0 : 0 ≤ C0) (hS : 0 ≤ S) :
    Yj ≤ e * (C2 * (1 + S + Y + X)) + c * ((1 + C0) * (1 + S)) := by
  have h3 := mul_le_mul_of_nonneg_left (hB.trans he2) he
  have h6 : 1 + e0 ≤ (1 + C0) * (1 + S) := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 hc
  nlinarith

theorem gkr_alg3' {ε e N₀ C2 c Cc S X Y : ℝ} (hε : 0 < ε) (he : 0 ≤ e)
    (heq : e * (N₀ * C2 + 1) = min (ε / 2) (1 / 2)) (hN₀ : 0 ≤ N₀) (hC2 : 0 ≤ C2) (hc : 0 ≤ c)
    (hCc : 0 ≤ Cc) (hS : 0 ≤ S) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hs : Y ≤ N₀ * (e * (C2 * (1 + S + Y + X)) + c * (Cc * (1 + S)))) :
    Y ≤ ε * X + 2 * (1 + c * N₀ * Cc) * (1 + S) := by
  have hδ : e * N₀ * C2 ≤ min (ε / 2) (1 / 2) := by nlinarith
  exact gkr_alg3 (δ := e * N₀ * C2) (c := c * N₀ * Cc) (by positivity)
    (hδ.trans (min_le_left _ _)) (hδ.trans (min_le_right _ _)) (by positivity) hS hX hY
    (by nlinarith [hs])


section Main

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- **The global differential inequality `E_k' ≤ C (1 + Σ_{l ≤ k} E_l)`** (Chen–Warren Prop. 4.2) for flows of
Lagrangian immersions into a compact almost Kähler manifold. -/
theorem exists_const_energy_ineqAK [T2Space M] [CompactSpace M] [T2Space N]
    (atlas : IntAtlas (E := 𝔼) M) (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hr : 0 < r)
    (D : DarbouxNet n A r) {ε δ K c₀ : ℝ} (hD : IsDarbouxNet D ε δ) (hε : 0 ≤ ε)
    (hsm : ((n : ℝ) + n) * ε ≤ 1 / 4) (hK0 : 0 ≤ K) (hc₀ : 0 < c₀) (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hδ8 : δ ≤ 1 / 8) (hc₀1 : c₀ ≤ 1 / 100)
    (hcF : (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2) * cFlat n r K ε ≤ 1) (hb : δ + 6 * c₀ < 1)
    (hsmall : (n : ℝ) * δ + 6 * (cFlat n r K ε * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) < c₀)
    (k : ℕ) (hk : 1 ≤ k) (V₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Set ℝ} {Φ : ℝ → M → N}, IsFlowAKM (n := n) A I Φ →
      (∀ t ∈ I, ∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α q,
        aNormSqH (A.d q) (chartMap (n := n) (Φ t) α q) y ≤ K ^ 2) →
      ∀ {t₀ : ℝ}, t₀ ∈ I → volAK atlas A (Φ t₀) (fun _ => 1) ≤ V₀ →
      ∃ D' : ℝ, HasDerivAt (fun s => energyAK atlas A k (Φ s) (fun _ => 1)) D' t₀ ∧
        D' ≤ C * (1 + ∑ l ∈ Finset.range (k + 1), energyAK atlas A l (Φ t₀) (fun _ => 1)) := by
  classical
  obtain ⟨N₀, Λ, hsetup⟩ := exists_global_setupAK' atlas hdim hA hr D hD hε hsm hK0 hc₀ hδ hδ4 hδ8 hc₀1
    hcF hb hsmall V₀
  choose C4 hC4nn hC4 using fun m : ℕ =>
    exists_const_energy3_le_energyAK atlas hdim hA hr D hD hc₀1 hδ8 m
  obtain ⟨lam, hlam, hlamC⟩ := exists_const_net_energy_derivAK (M := M) hdim hA hr D hD k hk
    (K₃ := 1) hc₀1 hδ8 le_rfl
  choose! cD hcD0 hcD using fun (ε' : ℝ) (hε' : 0 < ε') => hlamC Λ ε' hε'
  obtain ⟨A₂, hA₂0, hA₂⟩ := exists_const_chart_topAK atlas hdim hA hr D hD hc₀1 hδ8 k Λ
  choose! c3 hc30 hc3 using fun (ε' : ℝ) (hε' : 0 < ε') =>
    exists_const_chart_nextAK atlas hdim hA hr D hD hc₀1 hδ8 k Λ hε'
  have hN₀ : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have hCc1 : 0 ≤ 1 + C4 (k + 1) := by linarith [hC4nn (k + 1)]
  have hCc0 : 0 ≤ 1 + C4 k := by linarith [hC4nn k]
  obtain ⟨Aa, hAa⟩ : ∃ Aa : ℝ, Aa = A₂ * N₀ * (1 + C4 (k + 1)) + A₂ + 1 := ⟨_, rfl⟩
  have hApos : 0 < Aa := by rw [hAa]; positivity
  obtain ⟨c1f, hc1f⟩ : ∃ c1f : ℝ → ℝ, ∀ e, c1f e =
      e + cD (e / (2 * N₀ * C4 (k + 2) + 1)) * N₀ * (1 + C4 (k + 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨ε2, hε2⟩ : ∃ ε2 : ℝ → ℝ, ∀ e, ε2 e = min (e / 2) (1 / 2) / (N₀ * C4 (k + 2) + 1) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨c3f, hc3f⟩ : ∃ c3f : ℝ → ℝ, ∀ e,
      c3f e = 2 * (1 + c3 (ε2 e) * N₀ * (1 + C4 k)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Cabs, hCabs0, hCabs⟩ := absorb_le (lam := lam) (A := Aa) hlam hApos c1f c3f
  refine ⟨Cabs, hCabs0, ?_⟩
  intro I Φ hΦ hbd t₀ ht₀ hV
  obtain ⟨N', kk, p, y₀, σ, φ, ρ, hN, hch, -, hcut, -, hrep, hjet, hsupp, -, -, -⟩ :=
    hsetup hΦ hbd ht₀ hV
  have himm := hΦ.imm t₀ ht₀
  obtain ⟨ρh, hρh⟩ : ∃ ρh : Fin N' → 𝔼 → ℝ, ∀ j x,
      ρh j x = if x ∈ ball (0 : 𝔼) 6 then ρ j (σ j x) else 0 :=
    ⟨fun j x => if x ∈ ball (0 : 𝔼) 6 then ρ j (σ j x) else 0, fun _ _ => rfl⟩
  have hρh' : ∀ j, ρh j = fun x => if x ∈ ball (0 : 𝔼) 6 then ρ j (σ j x) else 0 :=
    fun j => funext (hρh j)
  have hcut' : ∀ j, IsCutoff (ρh j) Λ := fun j => by rw [hρh' j]; exact hcut j
  have hsupp' : ∀ j, tsupport (ρh j) ⊆ ball (0 : 𝔼) (7 / 4) := fun j => by rw [hρh' j]; exact hsupp j
  have hrep' : ∀ s ∈ I, ∀ l : ℕ, energyAK atlas A l (Φ s) (fun _ => 1) =
      ∑ j, ∫ x in ball (0 : 𝔼) 6, ρh j x ^ 2 * densAtAK A (fun d X => eDensH d X l) (Φ s) (σ j) x := by
    intro s hs l
    rw [hrep s hs l]
    refine Finset.sum_congr rfl fun j _ => setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    simp only [hρh]
  have hE0 : ∀ l : ℕ, 0 ≤ energyAK atlas A l (Φ t₀) (fun _ => 1) := fun l =>
    energyAK_nonneg atlas hA himm l (fun _ => zero_le_one)
  have hB2 : ∀ j, ∫ x in ball (0 : 𝔼) (9 / 4), ‖jet (k + 5) (φ j) x‖ ^ 2 ≤
      energy3 (k + 2) (7 / 2) (φ j) := fun j => by
    obtain ⟨-, -, -, -, -, -, hball, -, -⟩ :=
      gk_chart_all atlas hdim hA himm hr D hD (hch j) (hjet j) hc₀1 hδ8
    exact hball (k + 2) (k + 5) (9 / 4) (by omega) (by omega) (by norm_num)
  -- derivatives
  have hder : ∀ j : Fin N', ∃ Dj : ℝ, HasDerivAt (fun s => ∫ x in ball (0 : 𝔼) 6,
        ρh j x ^ 2 * densAtAK A (fun d X => eDensH d X k) (Φ s) (σ j) x) Dj t₀ ∧
      ∀ e : ℝ, 0 < e → Dj ≤ -lam * (∫ x, ρh j x ^ 2 * ‖jet (k + 5) (φ j) x‖ ^ 2) +
        e * (∫ x in ball (0 : 𝔼) (9 / 4), ‖jet (k + 5) (φ j) x‖ ^ 2) +
        e * energy3 (k + 2) (7 / 2) (φ j) + cD e * (1 + energy3 (k + 1) (7 / 2) (φ j)) := by
    intro j
    have hdat := graphChartDataS_of_isGraphChartAK (hch j)
    obtain ⟨D₁, hD₁, -⟩ := hcD 1 one_pos hΦ ht₀ hdat (hjet j) (hcut' j) (hsupp' j)
    refine ⟨D₁, hD₁, fun e he => ?_⟩
    obtain ⟨D', hD', hb⟩ := hcD e he hΦ ht₀ hdat (hjet j) (hcut' j) (hsupp' j)
    rw [hD₁.unique hD']
    exact hb
  choose Dd hDd hDb using hder
  have hderiv : HasDerivAt (fun s => energyAK atlas A k (Φ s) (fun _ => 1)) (∑ j, Dd j) t₀ := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hDd j)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hΦ.isOpen.mem_nhds ht₀] with s hs
    exact hrep' s hs k
  refine ⟨∑ j, Dd j, hderiv, ?_⟩
  -- the quantities at time `t₀`
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ l ∈ Finset.range (k + 1), energyAK atlas A l (Φ t₀) (fun _ => 1) :=
    ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = energyAK atlas A (k + 1) (Φ t₀) (fun _ => 1) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = energyAK atlas A (k + 2) (Φ t₀) (fun _ => 1) := ⟨_, rfl⟩
  rw [← hS]
  have hS0 : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg fun l _ => hE0 l
  have hY0 : 0 ≤ Y := by rw [hY]; exact hE0 _
  have hX0 : 0 ≤ X := by rw [hX]; exact hE0 _
  have hsum1 : ∑ l ∈ Finset.range (k + 1 + 1), energyAK atlas A l (Φ t₀) (fun _ => 1) = S + Y := by
    rw [Finset.sum_range_succ, hS, hY]
  have hsum2 : ∑ l ∈ Finset.range (k + 2 + 1), energyAK atlas A l (Φ t₀) (fun _ => 1) = S + Y + X := by
    rw [Finset.sum_range_succ, hsum1, hX]
  -- Lemma 4.13
  have he0 : ∀ j, energy3 k (7 / 2) (φ j) ≤ C4 k * (1 + S) := fun j => by
    have := hC4 k himm (hch j) (hjet j)
    rwa [← hS] at this
  have he1 : ∀ j, energy3 (k + 1) (7 / 2) (φ j) ≤ C4 (k + 1) * (1 + (S + Y)) := fun j => by
    have := hC4 (k + 1) himm (hch j) (hjet j)
    rwa [hsum1] at this
  have he2 : ∀ j, energy3 (k + 2) (7 / 2) (φ j) ≤ C4 (k + 2) * (1 + (S + Y + X)) := fun j => by
    have := hC4 (k + 2) himm (hch j) (hjet j)
    rwa [hsum2] at this
  have h𝔇j : ∀ j, 0 ≤ ∫ x, ρh j x ^ 2 * ‖jet (k + 5) (φ j) x‖ ^ 2 := fun j =>
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h𝔇 : 0 ≤ ∑ j, ∫ x, ρh j x ^ 2 * ‖jet (k + 5) (φ j) x‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => h𝔇j j
  -- (G1)
  have hG1 : ∀ e > 0, 0 ≤ c1f e ∧ ∑ j, Dd j ≤ -lam * (∑ j, ∫ x, ρh j x ^ 2 * ‖jet (k + 5) (φ j) x‖ ^ 2) +
      e * (X + Y) + c1f e * (1 + S + Y) := by
    intro e he
    have hd : 0 < 2 * (N₀ : ℝ) * C4 (k + 2) + 1 := by
      have := hC4nn (k + 2)
      positivity
    obtain ⟨ε', hε'def⟩ : ∃ e' : ℝ, e' = e / (2 * (N₀ : ℝ) * C4 (k + 2) + 1) := ⟨_, rfl⟩
    have hε' : 0 < ε' := by rw [hε'def]; exact div_pos he hd
    have hε'eq : ε' * (2 * N₀ * C4 (k + 2) + 1) = e := by
      rw [hε'def]; exact div_mul_cancel₀ _ hd.ne'
    rw [hc1f, ← hε'def]
    refine ⟨?_, ?_⟩
    · have := hcD0 _ hε'
      positivity
    · have hper : ∀ j, Dd j ≤ -lam * (∫ x, ρh j x ^ 2 * ‖jet (k + 5) (φ j) x‖ ^ 2) +
          (2 * ε' * C4 (k + 2) * (1 + S + Y + X) +
            cD ε' * ((1 + C4 (k + 1)) * (1 + S + Y))) := by
        intro j
        exact gkr_per1 (hDb j ε' hε') (hB2 j) (he1 j) (he2 j) hε'.le (hcD0 _ hε') (hC4nn _) hS0 hY0
      have hb0 : 0 ≤ 2 * ε' * C4 (k + 2) * (1 + S + Y + X) +
          cD ε' * ((1 + C4 (k + 1)) * (1 + S + Y)) := by
        have := hcD0 _ hε'
        have := hC4nn (k + 2)
        positivity
      have hs := gkr_sum_lin hN Dd (fun j => ∫ x, ρh j x ^ 2 * ‖jet (k + 5) (φ j) x‖ ^ 2) (-lam) hb0
        hper
      exact gkr_alg1 he hε'eq hε'.le hS0 hX0 hY0 hs
  -- (G2)
  have hG2 : X ≤ Aa * (∑ j, ∫ x, ρh j x ^ 2 * ‖jet (k + 5) (φ j) x‖ ^ 2) + Aa * (1 + Y + S) := by
    have hper : ∀ j, ∫ x in ball (0 : 𝔼) 6,
        ρh j x ^ 2 * densAtAK A (fun d X => eDensH d X (k + 2)) (Φ t₀) (σ j) x ≤
        A₂ * (∫ x, ρh j x ^ 2 * ‖jet (k + 5) (φ j) x‖ ^ 2) +
          A₂ * ((1 + C4 (k + 1)) * (1 + S + Y)) := by
      intro j
      exact gkr_per2 (hA₂ himm (hch j) (hjet j) (hcut' j) (hsupp' j)) (he1 j) hA₂0 (hC4nn _) hS0 hY0
    have hb0 : 0 ≤ A₂ * ((1 + C4 (k + 1)) * (1 + S + Y)) :=
      mul_nonneg hA₂0 (mul_nonneg hCc1 (by linarith))
    have hs := gkr_sum_lin hN (fun j => ∫ x in ball (0 : 𝔼) 6,
        ρh j x ^ 2 * densAtAK A (fun d X => eDensH d X (k + 2)) (Φ t₀) (σ j) x)
      (fun j => ∫ x, ρh j x ^ 2 * ‖jet (k + 5) (φ j) x‖ ^ 2) A₂ hb0 hper
    rw [← hrep' t₀ ht₀ (k + 2), ← hX] at hs
    rw [hAa]
    exact gkr_alg2 hA₂0 hN₀ hCc1 h𝔇 hS0 hY0 hs
  -- (G3)
  have hG3 : ∀ e > 0, 0 ≤ c3f e ∧ Y ≤ e * X + c3f e * (1 + S) := by
    intro e he
    have hd : 0 < (N₀ : ℝ) * C4 (k + 2) + 1 := by
      have := mul_nonneg hN₀ (hC4nn (k + 2))
      linarith
    have hm : 0 < min (e / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
    obtain ⟨e', hedef⟩ : ∃ e' : ℝ, e' = ε2 e := ⟨_, rfl⟩
    have he' : 0 < e' := by rw [hedef, hε2]; exact div_pos hm hd
    have heq : e' * (N₀ * C4 (k + 2) + 1) = min (e / 2) (1 / 2) := by
      rw [hedef, hε2]; exact div_mul_cancel₀ _ hd.ne'
    have hc30' := hc30 e' he'
    refine ⟨by
      rw [hc3f, ← hedef]
      exact mul_nonneg zero_le_two (add_nonneg zero_le_one
        (mul_nonneg (mul_nonneg hc30' hN₀) hCc0)), ?_⟩
    have hper : ∀ j, ∫ x in ball (0 : 𝔼) 6,
        ρh j x ^ 2 * densAtAK A (fun d X => eDensH d X (k + 1)) (Φ t₀) (σ j) x ≤
        e' * (C4 (k + 2) * (1 + S + Y + X)) + c3 e' * ((1 + C4 k) * (1 + S)) := by
      intro j
      exact gkr_per3 (hc3 e' he' himm (hch j) (hjet j) (hcut' j) (hsupp' j)) le_rfl
        (he2 j) (he0 j) he'.le hc30' (hC4nn _) hS0
    have hb0 : 0 ≤ e' * (C4 (k + 2) * (1 + S + Y + X)) + c3 e' * ((1 + C4 k) * (1 + S)) :=
      add_nonneg (mul_nonneg he'.le (mul_nonneg (hC4nn _) (by linarith)))
        (mul_nonneg hc30' (mul_nonneg hCc0 (by linarith)))
    have hs := gkr_sum_le hN (fun j => ∫ x in ball (0 : 𝔼) 6,
        ρh j x ^ 2 * densAtAK A (fun d X => eDensH d X (k + 1)) (Φ t₀) (σ j) x) hb0 hper
    rw [← hrep' t₀ ht₀ (k + 1), ← hY] at hs
    rw [hc3f, ← hedef]
    exact gkr_alg3' he he'.le heq hN₀ (hC4nn _) hc30' hCc0 hS0 hX0 hY0 hs
  exact hCabs (∑ j, Dd j) X Y S _ h𝔇 hS0 hX0 hY0 hG1 hG2 hG3

end Main

end CWFlow.AK

/-- info: 'CWFlow.AK.exists_const_energy_ineqAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.exists_const_energy_ineqAK
