import CWFlow.Tier3.EnergySymbolH
import CWFlow.Tier3.ImmTensorsAK
import CWFlow.AK.Graph
import CWFlow.Extension.JetSymm

/-!
# The bridge from the graph to the symbols, variable metric (P14c2, part 1)

For `φ` smooth and `N ≥ 3`, the jet point `q = lowH (jp N φ x)` is `(x, Dφ(x), D²φ(x), D³φ(x))`, and the
coefficients of the graph `graphH φ` at `x` (`gH, ginvZH, gamH, cHZ, volH`) equal the literal copies
`gQ, ginvQ, gamQ, cQ, volQ` evaluated at `q`.  Hence `SXH d (graphH φ) k = tSymH d k (jp N φ ·)` on the open
set where the graph lies in `O` (`SXH_graphH`), and `eDensH_graphH`.
-/

open scoped ContDiff Matrix Topology
open CWFlow.Interp

namespace CWFlow.AK

open CWFlow.Extension

variable {n N : ℕ}

/-! ### The jet point -/

theorem slotOrZero_jp (m : ℕ) (hm : m ≤ N) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : slotOrZero (n := n) N m (jp N φ x) = jet m φ x :=
  slotN_jp m hm φ x

theorem lowH_jp_fst (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (lowH (jp N φ x) : QH n).1 = x := rfl

theorem lowH_jp_one (hN : 3 ≤ N) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (lowH (jp N φ x) : QH n).2.1 = jet 1 φ x := slotOrZero_jp 1 (by omega) φ x

theorem lowH_jp_two (hN : 3 ≤ N) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (lowH (jp N φ x) : QH n).2.2.1 = jet 2 φ x := slotOrZero_jp 2 (by omega) φ x

theorem lowH_jp_three (hN : 3 ≤ N) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (lowH (jp N φ x) : QH n).2.2.2 = jet 3 φ x := slotOrZero_jp 3 hN φ x

theorem jet_one_apply' {φ : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n)) (c : Fin n) :
    jet 1 φ x ![c] = fderiv ℝ φ x (ebn c) := by
  rw [jet_apply, iteratedFDeriv_one_apply]
  rfl

theorem jet_two_apply' {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : EuclideanSpace ℝ (Fin n)) (a c : Fin n) :
    jet 2 φ x ![a, c] = fderiv ℝ (fun z => fderiv ℝ φ z (ebn c)) x (ebn a) := by
  have h1 : jet 2 φ x ![a, c] = fderiv ℝ (fun z => jet 1 φ z ![c]) x (ebn a) :=
    jet_cons_eq_fderiv hφ 1 x a ![c]
  rw [h1]
  congr 1
  congr 1
  funext z
  rw [jet_one_apply']

theorem jet_three_apply' {φ : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n)) (a b c : Fin n) :
    jet 3 φ x ![a, b, c] = fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x (ebn a) (ebn b) (ebn c) := by
  rw [jet_apply]
  have : (fun k : Fin 3 => (EuclideanSpace.single (![a, b, c] k) (1 : ℝ) : EuclideanSpace ℝ (Fin n))) =
      ![ebn a, ebn b, ebn c] := by
    funext k; fin_cases k <;> rfl
  rw [this, iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  rfl

theorem wPt_lowH_jp (hN : 3 ≤ N) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    wPt (lowH (jp N φ x) : QH n) = graphH φ x := by
  unfold wPt graphH
  congr 1
  funext i
  rcases i with a | a
  · rfl
  · simp only [Sum.elim_inr]
    rw [lowH_jp_one hN, jet_one_apply']

theorem dXq_lowH_jp (hN : 3 ≤ N) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    dXi (graphH φ) x a = dXq (lowH (jp N φ x) : QH n) a := by
  have h2 : ContDiffAt ℝ 2 φ x := (hφ.contDiffAt).of_le (WithTop.coe_le_coe.2 le_top)
  funext i
  rcases i with b | b
  · rw [dXi_graphH_inl h2]
    simp [dXq]
  · rw [dXi_graphH_inr h2]
    simp only [dXq, Sum.elim_inr]
    rw [lowH_jp_two hN, jet_two_apply' hφ]

theorem ddXq_lowH_jp (hN : 3 ≤ N) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : EuclideanSpace ℝ (Fin n)) (a b : Fin n) :
    ddXi (graphH φ) x a b = ddXq (lowH (jp N φ x) : QH n) a b := by
  funext i
  rcases i with c | c
  · rw [gr_ddXi_inl hφ.contDiffAt]
    simp [ddXq]
  · rw [gr_ddXi_inr hφ.contDiffAt]
    simp only [ddXq, Sum.elim_inr]
    rw [lowH_jp_three hN, jet_three_apply']

/-! ### The coefficients -/

section coeff

variable {d : AKData (Fin n ⊕ Fin n)} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
  {x : EuclideanSpace ℝ (Fin n)}

theorem gH_graphH (hN : 3 ≤ N) (hφ : ContDiff ℝ ∞ φ) :
    gH d (graphH φ) x = gQ d (lowH (jp N φ x)) := by
  ext a b
  simp only [gH, gQ, ← wPt_lowH_jp hN φ x, dXq_lowH_jp hN hφ x]

theorem BH_graphH (hN : 3 ≤ N) (hφ : ContDiff ℝ ∞ φ) (a b : Fin n) (k : Fin n ⊕ Fin n) :
    BH d (graphH φ) x a b k = BQ d (lowH (jp N φ x)) a b k := by
  simp only [BH, BQ, ← wPt_lowH_jp hN φ x, dXq_lowH_jp hN hφ x, ddXq_lowH_jp hN hφ x]

theorem CH_graphH' (hN : 3 ≤ N) (hφ : ContDiff ℝ ∞ φ) (a b c : Fin n) :
    CH d (graphH φ) x a b c = CQ d (lowH (jp N φ x)) a b c := by
  simp only [CH, CQ, BH_graphH hN hφ, ← wPt_lowH_jp hN φ x, dXq_lowH_jp hN hφ x]

theorem ginvZH_graphH (hN : 3 ≤ N) (hφ : ContDiff ℝ ∞ φ) :
    ginvZH d (graphH φ) x = ginvSymH d (jp N φ x) := by
  unfold ginvZH ginvSymH ginvQ
  rw [gH_graphH hN hφ]

theorem volH_graphH (hN : 3 ≤ N) (hφ : ContDiff ℝ ∞ φ) :
    volH d (graphH φ) x = volSymH d (jp N φ x) := by
  unfold volH volSymH volQ
  rw [gH_graphH hN hφ]

theorem gamH_graphH (hN : 3 ≤ N) (hφ : ContDiff ℝ ∞ φ) :
    gamH d (graphH φ) x = gamSymH d (jp N φ x) := by
  unfold gamH gamSymH gamQ
  simp only [gH_graphH hN hφ, BH_graphH hN hφ, ← wPt_lowH_jp hN φ x, dXq_lowH_jp hN hφ x]

theorem cHZ_graphH (hN : 3 ≤ N) (hφ : ContDiff ℝ ∞ φ) :
    cHZ d (graphH φ) x = c0SymH d (jp N φ x) := by
  unfold cHZ c0SymH cQ
  simp only [CH_graphH' hN hφ]

end coeff

/-! ### Admissible neighbourhoods -/

theorem exists_admH {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hO : IsOpen O) {p₀ : P n N}
    (h : (lowH p₀ : QH n) ∈ UH n O) : ∃ A : Set (P n N), p₀ ∈ A ∧ AdmH O A := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_UH hO) _ h
  have hr2 : Metric.closedBall (lowH p₀ : QH n) (r / 2) ⊆ UH n O :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  refine ⟨{p | (lowH p : QH n) ∈ Metric.ball (lowH p₀ : QH n) (r / 2)} ∩ {p | ‖p.2 0‖ < ‖p₀.2 0‖ + 1},
    ⟨Metric.mem_ball_self (by linarith), by simp⟩, ?_⟩
  refine ⟨((Metric.isOpen_ball).preimage lowH.continuous).inter
    (isOpen_lt (continuous_norm.comp ((continuous_apply 0).comp continuous_snd)) continuous_const),
    ⟨Metric.closedBall (lowH p₀ : QH n) (r / 2), isCompact_closedBall _ _, hr2, ?_⟩, ⟨‖p₀.2 0‖ + 1, ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact Metric.ball_subset_closedBall hp.1
  · intro p hp
    exact hp.2.le

/-! ### `∇^k C` and the energy density along the jets -/

theorem isOpen_graphH_preimage {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hO : IsOpen O)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    IsOpen {y | graphH φ y ∈ O} := by
  refine hO.preimage ?_
  refine continuous_iff_continuousAt.2 fun y => ?_
  exact (gr_contDiff_graph (m := 0) (by
    have := hφ.contDiffAt (x := y)
    exact this.of_le (by exact_mod_cast le_top))).continuousAt

theorem exists_admH_graphH {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hO : IsOpen O) (hN : 3 ≤ N)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : graphH φ x ∈ O) :
    ∃ A : Set (P n N), jp N φ x ∈ A ∧ AdmH O A :=
  exists_admH hO (by show wPt (lowH (jp N φ x) : QH n) ∈ O; rw [wPt_lowH_jp hN]; exact hx)

/-- `∇^k C` of the graph is `tSymH` along the jets of `φ`, on the open set where the graph lies in `O`. -/
theorem SXH_graphH {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hd : IsAK d O) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) {N : ℕ} (k : ℕ)
    (hN : k + 3 ≤ N) {x : EuclideanSpace ℝ (Fin n)} (hx : graphH φ x ∈ O) :
    SXH d (graphH φ) k x = tSymH d k (jp N φ x) := by
  have hV := isOpen_graphH_preimage hd.isOpen hφ
  induction k generalizing x with
  | zero =>
    show cHZ d (graphH φ) x = c0SymH d (jp N φ x)
    exact cHZ_graphH (by omega) hφ
  | succ k ih =>
    obtain ⟨A, hxA, hA⟩ := exists_admH_graphH (N := N) hd.isOpen (by omega) hx
    have hT := isSymbol_tSymH hd hA k (by omega)
    have hdiff : DifferentiableAt ℝ (fun y => tSymH d k (jp N φ y)) x :=
      ((contDiffOn_symbol_jp hT hφ).contDiffAt
        ((isOpen_jp_preimage hT hφ).mem_nhds hxA)).differentiableAt (by simp)
    have hev : SXH d (graphH φ) k =ᶠ[nhds x] fun y => tSymH d k (jp N φ y) := by
      filter_upwards [hV.mem_nhds hx] with y hy using ih (by omega) hy
    ext I
    rw [SXH_succ, PiLp.sub_apply, curryZ_apply, actG_apply, hev.fderiv_eq,
      fderiv_piLp_apply hdiff, tSymH_succ, PiLp.sub_apply, Dz_jp_apply hT (by omega) hφ hxA I,
      actG_apply, gamH_graphH (N := N) (by omega) hφ, ih (by omega) hx]

theorem eDensH_graphH {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hd : IsAK d O) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) {N : ℕ} (k : ℕ)
    (hN : k + 3 ≤ N) {x : EuclideanSpace ℝ (Fin n)} (hx : graphH φ x ∈ O) :
    eDensH d (graphH φ) k x = eSymH d k (jp N φ x) := by
  unfold eDensH eSymH
  rw [ginvZH_graphH (N := N) (by omega) hφ, volH_graphH (N := N) (by omega) hφ, SXH_graphH hd hφ k hN hx]

/-- info: 'CWFlow.AK.SXH_graphH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SXH_graphH

/-- info: 'CWFlow.AK.eDensH_graphH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eDensH_graphH

end CWFlow.AK
