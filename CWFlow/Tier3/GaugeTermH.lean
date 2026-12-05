import CWFlow.Tier3.TimeGraphFlowH
import CWFlow.Tier3.GraphBridgeHPot
import CWFlow.Tier3.IBPBoundsH
import CWFlow.Extension.GaugeTerm

/-!
# The horizontal velocity of a graph as a symbol, and the gauge term (tier 3, P14j)

Variable-`h` version of `Extension/GaugeTerm.lean`. In Darboux data `d` the velocity of a graph is
`velH d (graphH φ) x = J(X) DX (g⁻¹ d pot)` with `X = graphH φ x`; its horizontal (`inl`) component is the jet
symbol

  `vSymH d p c = Σ_{k,a,b} J(wPt p)_{c k} · (∂_a X)^k · g^{ab} · ∂_b(potSymH)`

(`horC_velH_graphH`), which is a symbol of weights `(2, 2)` on an `AdmH` set (`isSymbol_vSymH`).
`exists_const_gauge_termH`: for a cutoff `ρ`, `|∫ eSymH_k · Σ_c ∂_c(ρ²) vSymH_c| ≤ ε · energy3 + C`.
-/

open Set Metric MeasureTheory
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Topology RealInnerProductSpace

namespace CWFlow.AK

variable {n N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The horizontal component of the velocity of a graph, on jet space. -/
noncomputable def vSymH (d : AKData (Fin n ⊕ Fin n)) (p : P n N) (c : Fin n) : ℝ :=
  ∑ k, ∑ a, ∑ b, d.J (wPt (lowH p)) (Sum.inl c) k * dXq (lowH p) a k * ginvSymH d p ![a, b] *
    totalD (potSymH d (N := N)) p (EuclideanSpace.single b 1)

section sym

variable {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} {A : Set (P n N)}

theorem isSymbol_vSymH (hd : IsAK d O) (h : AdmH O A) (hN : 5 ≤ N) (c : Fin n) :
    IsSymbol A 2 2 (fun p : P n N => vSymH d p c) := by
  have hG := isSymbol_ginvSymH hd h
  have hg : ∀ a b : Fin n, IsSymbol A 0 0 (fun p : P n N => ginvSymH d p ![a, b]) :=
    fun a b => hG.clm_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 → Fin n => ℝ) ![a, b])
  have hP := (isSymbol_potSymH hd h (by omega : 4 ≤ N)).totalD (by omega) h.hlow
  have hP' : ∀ b : Fin n, IsSymbol A 2 2
      (fun p : P n N => totalD (potSymH d (N := N)) p (EuclideanSpace.single b 1)) := fun b =>
    (hP.clm_comp (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single b (1 : ℝ) : EuclideanSpace ℝ (Fin n)))).mono (by omega) (by omega)
  have hJ : ∀ k : Fin n ⊕ Fin n, IsSymbol A 0 0
      (fun p : P n N => d.J (wPt (lowH p)) (Sum.inl c) k) := fun k =>
    h.symbol hd.isOpen (c := fun q : QH n => d.J (wPt q) (Sum.inl c) k)
      ((hd.smooth_J _ _).comp contDiff_wPt.contDiffOn (fun q hq => hq))
  have hX : ∀ (a : Fin n) (k : Fin n ⊕ Fin n), IsSymbol A 0 0
      (fun p : P n N => dXq (lowH p) a k) := fun a k =>
    h.symbol hd.isOpen (c := fun q : QH n => dXq q a k) (cd_dXq a k).contDiffOn
  have hterm : ∀ k a b, IsSymbol A 2 2 (fun p : P n N =>
      d.J (wPt (lowH p)) (Sum.inl c) k * dXq (lowH p) a k * ginvSymH d p ![a, b] *
        totalD (potSymH d (N := N)) p (EuclideanSpace.single b 1)) := fun k a b =>
    ((((hJ k).mul (hX a k)).mul (hg a b)).mul (hP' b)).mono (by omega) (by omega)
  exact IsSymbol.sum h.isOpen _ fun k _ => IsSymbol.sum h.isOpen _ fun a _ =>
    IsSymbol.sum h.isOpen _ fun b _ => hterm k a b

theorem horC_velH_graphH (hd : IsDarboux d O) (h : AdmH O A) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hN : 5 ≤ N) {x : 𝔼} (hx : jp N φ x ∈ A) (c : Fin n) :
    velH d (graphH φ) x (Sum.inl c) = vSymH d (jp N φ x) c := by
  have hxO : graphH φ x ∈ O := by
    obtain ⟨K, hK, hKU, hAK⟩ := h.compact
    have : lowH (jp N φ x) ∈ UH n O := hKU (hAK ⟨_, hx, rfl⟩)
    rw [← wPt_lowH_jp (N := N) (by omega) φ x]
    exact this
  have hV := isOpen_graphH_preimage hd.isOpen hφ
  have hev : potH d (graphH φ) =ᶠ[nhds x] fun y => potSymH d (jp N φ y) := by
    filter_upwards [hV.mem_nhds hxO] with y hy
    exact potH_graphH_eq_potSymH hd hφ (by omega) hy
  have hderiv : HasFDerivAt (fun y => potSymH d (jp N φ y)) (totalD (potSymH d (N := N)) (jp N φ x)) x :=
    hasFDerivAt_symbol_jp (isSymbol_potSymH hd.toIsAK h (by omega : 4 ≤ N)) (by omega) hφ hx
  have hb : ∀ b : Fin n, fderiv ℝ (potH d (graphH φ)) x (ebn b) =
      totalD (potSymH d (N := N)) (jp N φ x) (EuclideanSpace.single b 1) := by
    intro b
    rw [hev.fderiv_eq, hderiv.fderiv]
  have hg : ∀ a b : Fin n, (gH d (graphH φ) x)⁻¹ a b = ginvSymH d (jp N φ x) ![a, b] := by
    intro a b
    simp only [ginvSymH_apply, gH_graphH (by omega : 3 ≤ N) hφ]
  unfold vSymH
  simp only [velH, hb, hg, dXq_lowH_jp (by omega : 3 ≤ N) hφ x, ← wPt_lowH_jp (by omega : 3 ≤ N) φ x]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by ring

end sym

/-! ### The gauge term -/

section gauge

variable {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} {A : Set (P n N)}

theorem exists_const_gauge_termH {k : ℕ} (hk : 1 ≤ k) (hN : k + 7 ≤ N) (hd : IsAK d O) (hAd : AdmH O A)
    (Λ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : EuclideanSpace ℝ (Fin n) → ℝ, IsCutoff ρ Λ →
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3, jp N φ x ∈ A) →
      |∫ x, eSymH d k (jp N φ x) * ∑ c, fderiv ℝ (fun y => ρ y ^ 2) x (EuclideanSpace.single c 1) *
          vSymH d (jp N φ x) c| ≤ ε * energy3 (k + 2) 3 φ + C := by
  obtain ⟨K, hKn⟩ := hAd.norm3 (by omega : 3 ≤ N)
  have hS : ∀ c : Fin n, IsSymbol (A) (2 * k + 3) (k + 2)
      (fun p : P n N => eSymH d k p * vSymH d p c) := fun c =>
    (((isSymbol_eSymH hd hAd k (by omega)).mul (isSymbol_vSymH hd hAd (by omega) c)).mono
      (by omega) (by omega))
  have hex : ∀ c : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ)
      (x : EuclideanSpace ℝ (Fin n)), jp N φ x ∈ A →
      ‖eSymH d k (jp N φ x) * vSymH d (jp N φ x) c‖ ≤ C * Om (2 * k + 3) (k + 2) (aJet φ x) :=
    fun c => ibb_pt (hS c) (by omega)
  choose C hC0 hC using hex
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 2 * |Λ| * ∑ c, C c := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => hC0 c)
  obtain ⟨C', hC', hint⟩ := exists_const_integral_Om_odd (n := n) (m := k + 2) (by omega)
    (ρ := 2) (R := 3) (by norm_num) (by norm_num) K (ε := ε / (M + 1)) (div_pos hε (by linarith))
  refine ⟨M * C', mul_nonneg hM0 hC', fun ρ hρ φ hφ hadm => ?_⟩
  have hK : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3, ‖jet 3 φ x‖ ≤ K :=
    fun x hx => hKn φ x (hadm x hx)
  have hom : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, Om (2 * k + 3) (k + 2) (aJet φ x) ≤
      ε / (M + 1) * energy3 (k + 2) 3 φ + C' := by
    have := hint φ hφ hK
    have e : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
    rwa [e] at this
  set h : EuclideanSpace ℝ (Fin n) → ℝ := fun x => eSymH d k (jp N φ x) *
    ∑ c, fderiv ℝ (fun y => ρ y ^ 2) x (EuclideanSpace.single c 1) * vSymH d (jp N φ x) c with hh
  have hb : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2,
      |h x| ≤ M * Om (2 * k + 3) (k + 2) (aJet φ x) := by
    intro x hx
    have hxa := hadm x (ibb_ball_sub x hx)
    have hρ1 := hρ.le_one x
    calc |h x| = |∑ c, 2 * ρ x * fderiv ℝ ρ x (EuclideanSpace.single c 1) *
          (eSymH d k (jp N φ x) * vSymH d (jp N φ x) c)| := by
          congr 1
          simp only [hh]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [gt_dsq hρ.smooth]
          ring
      _ ≤ ∑ c, |2 * ρ x * fderiv ℝ ρ x (EuclideanSpace.single c 1) *
          (eSymH d k (jp N φ x) * vSymH d (jp N φ x) c)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, 2 * |Λ| * (C c * Om (2 * k + 3) (k + 2) (aJet φ x)) :=
          Finset.sum_le_sum fun c _ =>
            ibb_term hρ1 (ibb_d1 hρ x c)
              (by simpa [Real.norm_eq_abs] using hC c φ x hxa)
      _ = M * Om (2 * k + 3) (k + 2) (aJet φ x) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, hMdef]
          ring
  have hz : ∀ x, x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) 2 → h x = 0 := by
    intro x hx
    have hxs : x ∉ tsupport ρ := fun h' => hx (hρ.supp h')
    have h0 : ρ x = 0 := image_eq_zero_of_notMem_tsupport hxs
    simp [hh, gt_dsq hρ.smooth, h0]
  have hS' : closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 ⊆ {y | jp N φ y ∈ A} :=
    fun y hy => hadm y (closedBall_subset_ball (by norm_num) hy)
  have hcont : ContinuousOn h (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) := by
    have he := (contDiffOn_symbol_jp (isSymbol_eSymH hd hAd k (by omega)) hφ).continuousOn.mono hS'
    have hv : ∀ c : Fin n, ContinuousOn (fun y => vSymH d (jp N φ y) c)
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) := fun c =>
      (contDiffOn_symbol_jp (isSymbol_vSymH hd hAd (by omega) c) hφ).continuousOn.mono hS'
    have hd : ∀ c : Fin n, Continuous (fun y => fderiv ℝ (fun y => ρ y ^ 2) y
        (EuclideanSpace.single c 1)) := fun c =>
      ((hρ.smooth.pow 2).continuous_fderiv (by simp)).clm_apply continuous_const
    exact he.mul (continuousOn_finsetSum _ fun c _ => (hd c).continuousOn.mul (hv c))
  have hint_h : IntegrableOn h (ball (0 : EuclideanSpace ℝ (Fin n)) 2) :=
    (hcont.integrableOn_compact (isCompact_closedBall 0 2)).mono_set ball_subset_closedBall
  have hq : M * (ε / (M + 1)) ≤ ε := by
    calc M * (ε / (M + 1)) = ε * (M / (M + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by linarith)) hε.le
      _ = ε := mul_one _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc |∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, h x|
      ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, |h x| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict
          (ball (0 : EuclideanSpace ℝ (Fin n)) 2)) h
    _ ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, M * Om (2 * k + 3) (k + 2) (aJet φ x) :=
        setIntegral_mono_on hint_h.abs
          ((integrableOn_ball_of_continuous (continuous_Om hφ _ _) 2).const_mul _)
          measurableSet_ball hb
    _ = M * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, Om (2 * k + 3) (k + 2) (aJet φ x) :=
        integral_const_mul _ _
    _ ≤ M * (ε / (M + 1) * energy3 (k + 2) 3 φ + C') := mul_le_mul_of_nonneg_left hom hM0
    _ ≤ ε * energy3 (k + 2) 3 φ + M * C' := by
        nlinarith [mul_le_mul_of_nonneg_right hq (energy3_nonneg (n := n) (k + 2) 3 φ)]

end gauge

/-- info: 'CWFlow.AK.isSymbol_vSymH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isSymbol_vSymH

/-- info: 'CWFlow.AK.horC_velH_graphH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms horC_velH_graphH

/-- info: 'CWFlow.AK.exists_const_gauge_termH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_const_gauge_termH

end CWFlow.AK
