import CWFlow.Hairclip.EI.ModLevel0
import CWFlow.Hairclip.EI.L0All
import CWFlow.Hairclip.EI.SupsClose

/-!
# WP-21 join (level 0), part 1: integrability of `N_low′` and `Φ_F′`

The open item of WP-21b (integrability of `ζΦ_F′`) and the hypothesis `IntervalIntegrable f₁` of WP-21a's
`T5_split_statement` (for `f = N_low`). Route (WP-21b report, item 1): both are `G ∘ J` with `G` a `C¹` function of
finitely many jet variables near the image of `[10.25, 60]` (denominators `1 − ku`, `1 − ku₀`, `J`, nonzero by
`EIS.kuBox_of`, `EIS.kuZero_of`), and every jet component has a derivative bounded off the finite set `B`
(`u₀⁽⁵⁾` by `EIReg.s5b`, the others continuous on a compact interval). Then `(G ∘ J)′` is bounded off `B`, measurable
(`measurable_deriv`), hence interval integrable.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIJoin

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

/-! ### A generic lemma: bounded derivative of a `C¹` function of a jet -/

theorem comp_deriv_bdd {n : ℕ} {G : (Fin n → ℝ) → ℝ} (f f' : Fin n → ℝ → ℝ) {a b : ℝ} {B : Finset ℝ}
    (hc : ∀ i, ContinuousOn (f i) (Icc a b)) (hG : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 G (fun i => f i x))
    (hd : ∀ x ∈ Ioo a b, x ∉ B → ∀ i, HasDerivAt (f i) (f' i x) x)
    (hb : ∀ i, ∃ M, ∀ x ∈ Ioo a b, x ∉ B → |f' i x| ≤ M) :
    ∃ K, ∀ x ∈ Ioo a b, x ∉ B →
      HasDerivAt (fun y => G (fun i => f i y)) (fderiv ℝ G (fun i => f i x) (fun i => f' i x)) x ∧
        |fderiv ℝ G (fun i => f i x) (fun i => f' i x)| ≤ K := by
  choose Mi hMi using hb
  set M : ℝ := ∑ i, |Mi i| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hJb : ∀ x ∈ Ioo a b, x ∉ B → ‖(fun i => f' i x)‖ ≤ M := by
    intro x hx hB
    refine (pi_norm_le_iff_of_nonneg hM0).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact (hMi i x hx hB).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |Mi j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  have hJc : ContinuousOn (fun x => fun i => f i x) (Icc a b) := continuousOn_pi.2 hc
  have hcd : ContinuousOn (fun x => fderiv ℝ G (fun i => f i x)) (Icc a b) := by
    intro x hx
    have h0 : ContDiffAt ℝ 0 (fderiv ℝ G) (fun i => f i x) := (hG x hx).fderiv_right (m := 0) (by simp)
    exact h0.continuousAt.comp_continuousWithinAt (hJc x hx)
  obtain ⟨K1, hK1⟩ := isCompact_Icc.exists_bound_of_continuousOn hcd
  refine ⟨K1 * M, fun x hx hB => ⟨?_, ?_⟩⟩
  · have hJ : HasDerivAt (fun y => fun i => f i y) (fun i => f' i x) x := hasDerivAt_pi.2 (hd x hx hB)
    exact ((hG x (Ioo_subset_Icc_self hx)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x hJ
  · rw [← Real.norm_eq_abs]
    have hK := hK1 x (Ioo_subset_Icc_self hx)
    calc ‖fderiv ℝ G (fun i => f i x) (fun i => f' i x)‖
        ≤ ‖fderiv ℝ G (fun i => f i x)‖ * ‖(fun i => f' i x)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K1 * M := mul_le_mul hK (hJb x hx hB) (norm_nonneg _) ((norm_nonneg _).trans hK)

/-- Consequences: differentiable off `B`, continuous on `[a, b]`, derivative interval integrable. -/
theorem comp_reg {n : ℕ} {G : (Fin n → ℝ) → ℝ} (f f' : Fin n → ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) {B : Finset ℝ}
    (hc : ∀ i, ContinuousOn (f i) (Icc a b)) (hG : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 G (fun i => f i x))
    (hd : ∀ x ∈ Ioo a b, x ∉ B → ∀ i, HasDerivAt (f i) (f' i x) x)
    (hb : ∀ i, ∃ M, ∀ x ∈ Ioo a b, x ∉ B → |f' i x| ≤ M) :
    ContinuousOn (fun y => G (fun i => f i y)) (Icc a b) ∧
    (∀ x ∈ Ioo a b, x ∉ B →
      HasDerivAt (fun y => G (fun i => f i y)) (deriv (fun y => G (fun i => f i y)) x) x) ∧
    IntervalIntegrable (deriv (fun y => G (fun i => f i y))) volume a b := by
  obtain ⟨K, hK⟩ := comp_deriv_bdd f f' hc hG hd hb
  refine ⟨?_, fun x hx hB => (hK x hx hB).1.differentiableAt.hasDerivAt, ?_⟩
  · intro x hx
    exact ((hG x hx).continuousAt).comp_continuousWithinAt (continuousOn_pi.2 hc x hx)
  · refine EI.intervalIntegrable_of_bdd_off (M := K) hab (measurable_deriv _) (insert a (insert b B)) fun x hx hxB => ?_
    have ha : x ≠ a := fun h => hxB (by simp [h])
    have hb' : x ≠ b := fun h => hxB (by simp [h])
    have hB : x ∉ B := fun h => hxB (by simp [h])
    have hxo : x ∈ Ioo a b := ⟨lt_of_le_of_ne hx.1 (Ne.symm ha), lt_of_le_of_ne hx.2 hb'⟩
    rw [(hK x hxo hB).1.deriv]
    exact (hK x hxo hB).2

theorem bdd_of_cont {g : ℝ → ℝ} {a b : ℝ} {B : Finset ℝ} (h : ContinuousOn g (Icc a b)) :
    ∃ M, ∀ x ∈ Ioo a b, x ∉ B → |g x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact ⟨M, fun x hx _ => by simpa [Real.norm_eq_abs] using hM x (Ioo_subset_Icc_self hx)⟩

/-! ### The jet functions `G` -/

/-- `N_low` as a function of 13 jet variables. -/
def GN (v : Fin 13 → ℝ) : ℝ :=
  Nlow (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)

theorem GN_contDiffAt (v : Fin 13 → ℝ) (h1 : 1 - v 0 * (v 4 + v 9) ≠ 0) (h2 : 1 - v 0 * v 4 ≠ 0) :
    ContDiffAt ℝ 1 GN v := by
  have hp1 : 0 < (1 - v 0 * (v 4 + v 9)) ^ 2 + (v 5 + v 10) ^ 2 := by
    have := pow_pos (abs_pos.2 h1) 2; rw [sq_abs] at this; positivity
  have hp2 : 0 < (1 - v 0 * v 4) ^ 2 + (v 5) ^ 2 := by
    have := pow_pos (abs_pos.2 h2) 2; rw [sq_abs] at this; positivity
  have a1 := hp1.ne'; have a2 := hp2.ne'
  have s1 := (Real.sqrt_pos.2 hp1).ne'; have s2 := (Real.sqrt_pos.2 hp2).ne'
  have f1 : 4 * (1 - v 0 * (v 4 + v 9)) ≠ 0 := mul_ne_zero (by norm_num) h1
  have f2 : 4 * (1 - v 0 * v 4) ≠ 0 := mul_ne_zero (by norm_num) h2
  unfold GN Nlow d010 d100 d200 d110 d300 d000 Cof Fgr Fcurv Fcore Fquar c000 c100 c010 c001 c110 c200 c300 Jinv Jg
    alG c0 l1
  fun_prop (disch := assumption)

/-- `Φ_F` as a function of 11 jet variables (`α`, `λ̃` fixed). -/
def GP (lam α : ℝ) (v : Fin 11 → ℝ) : ℝ :=
  Fgr (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) - lam * (α * v 9 + 2 * α ^ 2 * v 10)

theorem GP_contDiffAt (lam α : ℝ) (v : Fin 11 → ℝ) (h2 : 1 - v 0 * v 4 ≠ 0) : ContDiffAt ℝ 1 (GP lam α) v := by
  have hp2 : 0 < (1 - v 0 * v 4) ^ 2 + (v 5) ^ 2 := by
    have := pow_pos (abs_pos.2 h2) 2; rw [sq_abs] at this; positivity
  have a2 := hp2.ne'
  have s2 := (Real.sqrt_pos.2 hp2).ne'
  have f2 : 4 * (1 - v 0 * v 4) ≠ 0 := mul_ne_zero (by norm_num) h2
  unfold GP Fgr Fcurv Fcore Fquar c000 c100 c010 c001 c110 c200 c300 Jinv Jg alG
  fun_prop (disch := assumption)

/-! ### The jets along the state -/

section state

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ}

theorem mem_O61 {x : ℝ} (hx : x ∈ Icc xIR0 xOR1) : x ∈ EI.O61 := EI.zone_sub_O61 hx

theorem u0_cd5 (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Icc xIR0 xOR1) (hB : x ∉ B) : ContDiffAt ℝ 5 (u0 D α) x := by
  have h5 := hr.s5 x (mem_O61 hx) hB
  have e : u0 D α = fun y => α * D.psi3 y + α ^ 2 * D.h2 y := rfl
  rw [e]; exact (contDiffAt_const.mul h5.1).add (contDiffAt_const.mul h5.2)

theorem u0_d4 (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Icc xIR0 xOR1) (hB : x ∉ B) :
    HasDerivAt (iteratedDeriv 4 (u0 D α)) (iteratedDeriv 5 (u0 D α) x) x :=
  EI.hasDerivAt_iteratedDeriv_of_contDiffAt (u0_cd5 hr hx hB) (by norm_num)

theorem u0_5_bdd (hr : EIReg D B w) :
    ∃ M, ∀ x ∈ Ioo xIR0 xOR1, x ∉ B → |iteratedDeriv 5 (u0 D α) x| ≤ M := by
  obtain ⟨M, hM⟩ := hr.s5b
  refine ⟨|α| * M + α ^ 2 * M, fun x hx hB => ?_⟩
  have hxI := Ioo_subset_Icc_self hx
  have h5 := hr.s5 x (mem_O61 hxI) hB
  have e : u0 D α = fun y => α * D.psi3 y + α ^ 2 * D.h2 y := rfl
  have h0 : x ∈ Icc (0 : ℝ) 60 := ⟨by unfold xIR0 at hxI; linarith [hxI.1], by unfold xOR1 at hxI; linarith [hxI.2]⟩
  obtain ⟨b1, b2⟩ := hM x h0 hB
  rw [e, iteratedDeriv_fun_add (contDiffAt_const.mul h5.1) (contDiffAt_const.mul h5.2),
    iteratedDeriv_const_mul _ h5.1, iteratedDeriv_const_mul _ h5.2]
  calc |α * iteratedDeriv 5 D.psi3 x + α ^ 2 * iteratedDeriv 5 D.h2 x|
      ≤ |α| * |iteratedDeriv 5 D.psi3 x| + α ^ 2 * |iteratedDeriv 5 D.h2 x| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg α)]
    _ ≤ |α| * M + α ^ 2 * M := add_le_add (mul_le_mul_of_nonneg_left b1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left b2 (sq_nonneg _))

/-- The 13 jets of `N_low`. -/
def fN (D : SlowData) (S : Shrinker) (α : ℝ) (w : ℝ → ℝ) : Fin 13 → ℝ → ℝ :=
  ![S.k, S.m, S.p, S.q, u0 D α, deriv (u0 D α), iteratedDeriv 2 (u0 D α), iteratedDeriv 3 (u0 D α),
    iteratedDeriv 4 (u0 D α), w, deriv w, iteratedDeriv 2 w, iteratedDeriv 3 w]

def fN' (D : SlowData) (S : Shrinker) (α : ℝ) (w : ℝ → ℝ) : Fin 13 → ℝ → ℝ :=
  ![S.m, fun y => S.p y / 4, fun y => -(S.k y * S.q y), fun y => 1 + S.k y * S.p y, deriv (u0 D α),
    iteratedDeriv 2 (u0 D α), iteratedDeriv 3 (u0 D α), iteratedDeriv 4 (u0 D α), iteratedDeriv 5 (u0 D α),
    deriv w, iteratedDeriv 2 w, iteratedDeriv 3 w, iteratedDeriv 4 w]

theorem NlowAt_eq_GN (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) :
    NlowAt S D α w = fun y => GN (fun i => fN D S α w i y) := rfl

theorem cont_ud (j : ℕ) (hj : j ≤ 4) : ContinuousOn (iteratedDeriv j (u0 D α)) (Icc xIR0 xOR1) :=
  (K6.continuous_u0j D α j hj).continuousOn

theorem cont_wd (hr : EIReg D B w) (j : ℕ) (hj : j ≤ 4) : ContinuousOn (iteratedDeriv j w) (Icc xIR0 xOR1) :=
  (EI.continuousOn_wj hr hj).mono EI.zone_sub_O61

theorem hd_ud (x : ℝ) (j : ℕ) (hj : j < 4) :
    HasDerivAt (iteratedDeriv j (u0 D α)) (iteratedDeriv (j + 1) (u0 D α) x) x :=
  K6.hasDerivAt_u0j D α x j hj

/-- **`N_low` along the state**: continuous on `[10.25, 60]`, differentiable off `B`, `N_low′` interval integrable. -/
theorem nlow_reg (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    ContinuousOn (NlowAt S D α w) (Icc xIR0 xOR1) ∧
    (∀ x ∈ Ioo xIR0 xOR1, x ∉ B → HasDerivAt (NlowAt S D α w) (deriv (NlowAt S D α w) x) x) ∧
    IntervalIntegrable (deriv (NlowAt S D α w)) volume xIR0 xOR1 := by
  rw [NlowAt_eq_GN]
  have c1 : ContinuousOn (deriv (u0 D α)) (Icc xIR0 xOR1) := by
    simpa [iteratedDeriv_one] using cont_ud (D := D) (α := α) 1 (by norm_num)
  have cw0 : ContinuousOn w (Icc xIR0 xOR1) := by simpa using cont_wd hr 0 (by norm_num)
  have cw1 : ContinuousOn (deriv w) (Icc xIR0 xOR1) := by simpa [iteratedDeriv_one] using cont_wd hr 1 (by norm_num)
  have ck := (EIMod.continuous_k S).continuousOn (s := Icc xIR0 xOR1)
  have cm := (EIMod.continuous_m S).continuousOn (s := Icc xIR0 xOR1)
  have cp := (EIMod.continuous_p S).continuousOn (s := Icc xIR0 xOR1)
  have cq := (EIMod.continuous_q S).continuousOn (s := Icc xIR0 xOR1)
  have cu0 : ContinuousOn (u0 D α) (Icc xIR0 xOR1) := by simpa using cont_ud (D := D) (α := α) 0 (by norm_num)
  refine comp_reg (fN D S α w) (fN' D S α w) (by norm_num [xIR0, xOR1]) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [ck, cm, cp, cq, cu0, c1, cont_ud 2 (by norm_num), cont_ud 3 (by norm_num), cont_ud 4 le_rfl, cw0, cw1,
      cont_wd hr 2 (by norm_num), cont_wd hr 3 (by norm_num)]
  · intro x hx
    exact GN_contDiffAt _ (EIMod.al_ne hT hA hb hx) (EIMod.al0_ne hT hA hb hx)
  · intro x hx hB i
    have hxO := mem_O61 (Ioo_subset_Icc_self hx)
    have d1 : HasDerivAt (deriv (u0 D α)) (iteratedDeriv 2 (u0 D α) x) x := EIMod.u01_hasDerivAt D α x
    fin_cases i
    exacts [GraphOp.Fr.hasDerivAt_k S x, GraphOp.Fr.hasDerivAt_m S x, GraphOp.Fr.hasDerivAt_p S x,
      GraphOp.Fr.hasDerivAt_q S x, EIMod.u0_hasDerivAt D α x, d1, hd_ud x 2 (by norm_num), hd_ud x 3 (by norm_num),
      u0_d4 hr (Ioo_subset_Icc_self hx) hB, EI.hasDerivAt_w hr hxO, EI.hasDerivAt_w1 hr hxO,
      EI.hasDerivAt_wj hr hxO (j := 2) (by norm_num), EI.hasDerivAt_wj hr hxO (j := 3) (by norm_num)]
  · intro i; fin_cases i
    · exact bdd_of_cont cm
    · exact bdd_of_cont (g := fun y => S.p y / 4) (by fun_prop)
    · exact bdd_of_cont (g := fun y => -(S.k y * S.q y)) (by fun_prop)
    · exact bdd_of_cont (g := fun y => 1 + S.k y * S.p y) (by fun_prop)
    · exact bdd_of_cont c1
    · exact bdd_of_cont (cont_ud 2 (by norm_num))
    · exact bdd_of_cont (cont_ud 3 (by norm_num))
    · exact bdd_of_cont (cont_ud 4 le_rfl)
    · exact u0_5_bdd hr
    · exact bdd_of_cont cw1
    · exact bdd_of_cont (cont_wd hr 2 (by norm_num))
    · exact bdd_of_cont (cont_wd hr 3 (by norm_num))
    · exact bdd_of_cont (cont_wd hr 4 le_rfl)

/-- The 11 jets of `Φ_F`. -/
def fP (D : SlowData) (S : Shrinker) (α : ℝ) : Fin 11 → ℝ → ℝ :=
  ![S.k, S.m, S.p, S.q, u0 D α, deriv (u0 D α), iteratedDeriv 2 (u0 D α), iteratedDeriv 3 (u0 D α),
    iteratedDeriv 4 (u0 D α), D.psi3, D.h2]

def fP' (D : SlowData) (S : Shrinker) (α : ℝ) : Fin 11 → ℝ → ℝ :=
  ![S.m, fun y => S.p y / 4, fun y => -(S.k y * S.q y), fun y => 1 + S.k y * S.p y, deriv (u0 D α),
    iteratedDeriv 2 (u0 D α), iteratedDeriv 3 (u0 D α), iteratedDeriv 4 (u0 D α), iteratedDeriv 5 (u0 D α),
    deriv D.psi3, deriv D.h2]

theorem PhiF_eq_GP (S : Shrinker) (D : SlowData) (α : ℝ) :
    PhiF S D α = fun y => GP D.lamt α (fun i => fP D S α i y) := rfl

/-- **`Φ_F` along the state**: continuous on `[10.25, 60]`, differentiable off `B`, `Φ_F′` interval integrable
(the open item 1 of WP-21b). -/
theorem phiF_reg (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    ContinuousOn (PhiF S D α) (Icc xIR0 xOR1) ∧
    (∀ x ∈ Ioo xIR0 xOR1, x ∉ B → HasDerivAt (PhiF S D α) (deriv (PhiF S D α) x) x) ∧
    IntervalIntegrable (deriv (PhiF S D α)) volume xIR0 xOR1 := by
  rw [PhiF_eq_GP]
  have c1 : ContinuousOn (deriv (u0 D α)) (Icc xIR0 xOR1) := by
    simpa [iteratedDeriv_one] using cont_ud (D := D) (α := α) 1 (by norm_num)
  have ck := (EIMod.continuous_k S).continuousOn (s := Icc xIR0 xOR1)
  have cm := (EIMod.continuous_m S).continuousOn (s := Icc xIR0 xOR1)
  have cp := (EIMod.continuous_p S).continuousOn (s := Icc xIR0 xOR1)
  have cq := (EIMod.continuous_q S).continuousOn (s := Icc xIR0 xOR1)
  have cu0 : ContinuousOn (u0 D α) (Icc xIR0 xOR1) := by simpa using cont_ud (D := D) (α := α) 0 (by norm_num)
  have cs := D.psi3_contDiff.continuous.continuousOn (s := Icc xIR0 xOR1)
  have ch := D.h2_contDiff.continuous.continuousOn (s := Icc xIR0 xOR1)
  have cs' := (D.psi3_contDiff.continuous_deriv (by norm_num)).continuousOn (s := Icc xIR0 xOR1)
  have ch' := (D.h2_contDiff.continuous_deriv (by norm_num)).continuousOn (s := Icc xIR0 xOR1)
  refine comp_reg (fP D S α) (fP' D S α) (by norm_num [xIR0, xOR1]) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [ck, cm, cp, cq, cu0, c1, cont_ud 2 (by norm_num), cont_ud 3 (by norm_num), cont_ud 4 le_rfl, cs, ch]
  · intro x hx
    exact GP_contDiffAt _ _ _ (EIMod.al0_ne hT hA hb hx)
  · intro x hx hB i
    have d1 : HasDerivAt (deriv (u0 D α)) (iteratedDeriv 2 (u0 D α) x) x := EIMod.u01_hasDerivAt D α x
    fin_cases i
    exacts [GraphOp.Fr.hasDerivAt_k S x, GraphOp.Fr.hasDerivAt_m S x, GraphOp.Fr.hasDerivAt_p S x,
      GraphOp.Fr.hasDerivAt_q S x, EIMod.u0_hasDerivAt D α x, d1, hd_ud x 2 (by norm_num), hd_ud x 3 (by norm_num),
      u0_d4 hr (Ioo_subset_Icc_self hx) hB, EIMod.psi3_hasDerivAt D x, EIMod.h2_hasDerivAt D x]
  · intro i; fin_cases i
    · exact bdd_of_cont cm
    · exact bdd_of_cont (g := fun y => S.p y / 4) (by fun_prop)
    · exact bdd_of_cont (g := fun y => -(S.k y * S.q y)) (by fun_prop)
    · exact bdd_of_cont (g := fun y => 1 + S.k y * S.p y) (by fun_prop)
    · exact bdd_of_cont c1
    · exact bdd_of_cont (cont_ud 2 (by norm_num))
    · exact bdd_of_cont (cont_ud 3 (by norm_num))
    · exact bdd_of_cont (cont_ud 4 le_rfl)
    · exact u0_5_bdd hr
    · exact bdd_of_cont cs'
    · exact bdd_of_cont ch'

end state

/-- info: 'CWFlow.Hairclip.EIJoin.nlow_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nlow_reg
/-- info: 'CWFlow.Hairclip.EIJoin.phiF_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms phiF_reg

end CWFlow.Hairclip.EIJoin
