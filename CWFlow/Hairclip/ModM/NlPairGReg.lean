import CWFlow.Hairclip.ModM.NlPairQRC
import CWFlow.Hairclip.ModM.NlPairJet
import CWFlow.Hairclip.ModM.NlPairBD
import CWFlow.Hairclip.EI.SupsCut

/-!
# Unit M6b, step 3: `g_i = dC_iΨ ∈ BD i` (`C^{i−1}` near `[0, x_χ₁]`, `C^i` off a finite set, `g_i⁽ⁱ⁾` bounded)

Records: `writeup/lean_wp/UNITM_M6b/`. Inputs: `S5Reg D B` (the `s5/s5b` fields of `EIReg`, review RM3 F-1),
`F3Reg D Bf`, `χ` smooth off its two breaks (`EI.contDiffAt_chi`, `EI.chi_jet_bound`).

* `Fv`: `F` as a function of the jet vector `(k, m, p, q, u₀, …, u₄) ∈ ℝ⁹`, `C^∞` where `al ≠ 0` (`cd_Fv`);
  `dF i = DFv·e_{4+i}` (`dF_eq_fderiv`);
* `Gi i v = DFv(v)e_{4+i} − DFv(v|_{u=0})e_{4+i}` (`C^∞` where `al ≠ 0`), and `dC_i(y) = Gi i (jc(y))` on `Oal`,
  with the slots `u_j`, `j + i > 5`, masked to `0` (`∂_iF` does not depend on them for `i ≥ 2`: `dF2/3/4_eq`);
* `BD` membership: `u₀ ∈ BD 5` (`s5/s5b`), `f₃, χ ∈ BD 4`, `Ψ_i ∈ BD 4`, **`g_i ∈ BD i`** (`bd_g`).
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S BDf

/-- The `C⁵` facts about `ψ̂₃, ĥ₂` (the fields `s5, s5b` of `EIReg`; review RM3 F-1). -/
structure S5Reg (D : SlowData) (B : Finset ℝ) : Prop where
  s5 : ∀ x ∈ Ioo (-1 : ℝ) 61, x ∉ B → ContDiffAt ℝ 5 D.psi3 x ∧ ContDiffAt ℝ 5 D.h2 x
  s5b : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 60, x ∉ B → |iteratedDeriv 5 D.psi3 x| ≤ M ∧ |iteratedDeriv 5 D.h2 x| ≤ M

theorem S5Reg.of_eiReg {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ} (h : EIReg D B w) : S5Reg D B := ⟨h.s5, h.s5b⟩

/-! ### `F` on the jet vector -/

/-- The jet vector `(k, m, p, q, U₀, …, U₄)`. -/
def vJ (k m p q : ℝ) (U : Fin 5 → ℝ) : Fin 9 → ℝ := ![k, m, p, q, U 0, U 1, U 2, U 3, U 4]

/-- `F` on `ℝ⁹`. -/
def Fv (v : Fin 9 → ℝ) : ℝ := Fgr (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)

theorem cd_Fv {v : Fin 9 → ℝ} (h : alG (v 0) (v 4) ≠ 0) : ContDiffAt ℝ ∞ Fv v := by
  have hJ := contDiffAt_Jinv_comp (k := fun v : Fin 9 → ℝ => v 0) (u0 := fun v => v 4) (u1 := fun v => v 5)
    (x := v) (by fun_prop) (by fun_prop) (by fun_prop) h
  have hA := contDiffAt_alG_comp (k := fun v : Fin 9 → ℝ => v 0) (u0 := fun v => v 4) (x := v) (by fun_prop)
    (by fun_prop)
  have h4 : 4 * alG (v 0) (v 4) ≠ 0 := mul_ne_zero (by norm_num) h
  unfold Fv Fgr Fcurv Fcore Fquar c000 c100 c010 c001 c110 c200 c300
  fun_prop (disch := first | exact h | exact h4)

/-- The slot direction `e_{4+i}`. -/
def dirv (i : Fin 5) : Fin 9 → ℝ := vJ 0 0 0 0 (Pi.single i 1)

theorem hasDerivAt_curve (k m p q : ℝ) (U : Fin 5 → ℝ) (i : Fin 5) :
    HasDerivAt (fun t => vJ k m p q (Function.update U i (U i + t))) (dirv i) 0 := by
  rw [hasDerivAt_pi]
  intro l
  have hc : ∀ c : ℝ, HasDerivAt (fun _ : ℝ => c) 0 0 := fun c => hasDerivAt_const _ _
  have hl : ∀ c : ℝ, HasDerivAt (fun t : ℝ => c + t) 1 0 := fun c => (hasDerivAt_id' 0).const_add c
  fin_cases i <;> fin_cases l <;> simp [vJ, dirv, Function.update, Pi.single_apply] <;>
    first | exact hc _ | exact hl _

theorem dF_eq_fderiv (i : Fin 5) (k m p q : ℝ) (U : Fin 5 → ℝ) (h : alG k (U 0) ≠ 0) :
    dF i k m p q U = fderiv ℝ Fv (vJ k m p q U) (dirv i) := by
  have h0 : vJ k m p q (Function.update U i (U i + 0)) = vJ k m p q U := by simp
  have hv : alG ((vJ k m p q U) 0) ((vJ k m p q U) 4) ≠ 0 := by simpa [vJ] using h
  have hd := (cd_Fv hv).differentiableAt (by simp)
  rw [← h0] at hd
  have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hd.hasFDerivAt (hasDerivAt_curve k m p q U i)
  unfold dF
  have e : (fun t => FgrV k m p q (Function.update U i (U i + t)))
      = Fv ∘ fun t => vJ k m p q (Function.update U i (U i + t)) := by
    funext t; simp [FgrV, Fv, vJ]
  rw [e, hc.deriv, h0]

/-! ### `Gi`: the profile function of `dC_i` -/

/-- `v` with the `u`-slots set to `0`. -/
def zm (v : Fin 9 → ℝ) : Fin 9 → ℝ := vJ (v 0) (v 1) (v 2) (v 3) 0

/-- `Gi i v = ∂_{4+i}F(v) − ∂_{4+i}F(v|_{u=0})`. -/
def Gi (i : Fin 5) (v : Fin 9 → ℝ) : ℝ := fderiv ℝ Fv v (dirv i) - fderiv ℝ Fv (zm v) (dirv i)

/-- Where `al ≠ 0`. -/
def Uset : Set (Fin 9 → ℝ) := {v | alG (v 0) (v 4) ≠ 0}

theorem cd_zm : ContDiff ℝ ∞ zm := by
  refine contDiff_pi.2 fun l => ?_
  fin_cases l <;> simp [zm, vJ] <;> first | exact contDiff_const | fun_prop

theorem cd_Gi (i : Fin 5) : ∀ v ∈ Uset, ContDiffAt ℝ ∞ (Gi i) v := by
  intro v hv
  have h1 := ((cd_Fv hv).fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := dirv i))
  have hz : alG ((zm v) 0) ((zm v) 4) ≠ 0 := by simp [zm, vJ, alG]
  have h2 := (((cd_Fv hz).fderiv_right (m := ∞) (by simp)).comp v cd_zm.contDiffAt).clm_apply
    (contDiffAt_const (c := dirv i))
  exact h1.sub h2

/-- The masked jet: `u_j` kept iff `j + i ≤ 5`. -/
def mk (D : SlowData) (i : Fin 5) (j : ℕ) (α y : ℝ) : ℝ := if j + (i : ℕ) ≤ 5 then iteratedDeriv j (u0 D α) y else 0

/-- The components of the jet curve for `dC_i`. -/
def jc (S : Shrinker) (D : SlowData) (i : Fin 5) (α : ℝ) : Fin 9 → ℝ → ℝ :=
  ![S.k, S.m, S.p, S.q, mk D i 0 α, mk D i 1 α, mk D i 2 α, mk D i 3 α, mk D i 4 α]

/-- The mask on a jet `U`. -/
def maskU (i : Fin 5) (U : Fin 5 → ℝ) : Fin 5 → ℝ := fun j => if (j : ℕ) + (i : ℕ) ≤ 5 then U j else 0

theorem dF_mask (i : Fin 5) (k m p q : ℝ) (U : Fin 5 → ℝ) : dF i k m p q (maskU i U) = dF i k m p q U := by
  fin_cases i <;> dsimp only
  · congr 1; funext j; simp only [maskU]; rw [if_pos (by omega)]
  · congr 1; funext j; simp only [maskU]; rw [if_pos (by first | omega | (simp; omega))]
  · show dF 2 k m p q (maskU 2 U) = dF 2 k m p q U
    rw [dF2_eq, dF2_eq]; simp [maskU, cU]
  · show dF 3 k m p q (maskU 3 U) = dF 3 k m p q U
    rw [dF3_eq, dF3_eq]; simp [maskU, cU]
  · show dF 4 k m p q (maskU 4 U) = dF 4 k m p q U
    rw [dF4_eq, dF4_eq]; simp [maskU, cU]

variable (S : Shrinker) (D : SlowData)

theorem jc_eq (i : Fin 5) (α y : ℝ) :
    (fun l => jc S D i α l y) = vJ (S.k y) (S.m y) (S.p y) (S.q y) (maskU i (aV D α y)) := by
  funext l; fin_cases l <;> rfl

/-- The open set where `al(k, u₀) ≠ 0`. -/
def Oal (α : ℝ) : Set ℝ := {y | y ∈ Ioo (-1 : ℝ) 61 ∧ alG (S.k y) (u0 D α y) ≠ 0}

theorem cont_al0 (α : ℝ) : Continuous fun y => alG (S.k y) (u0 D α y) := by
  have hk : Continuous S.k := (Fr.contDiff_k S).continuous
  have hu : Continuous (u0 D α) := by
    unfold u0; exact (continuous_const.mul D.psi3_contDiff.continuous).add
      (continuous_const.mul D.h2_contDiff.continuous)
  unfold alG; fun_prop

theorem isOpen_Oal (α : ℝ) : IsOpen (Oal S D α) :=
  isOpen_Ioo.inter (isOpen_ne_fun (cont_al0 S D α) continuous_const)

theorem Oal_sub (α : ℝ) : Oal S D α ⊆ Ioo (-1) 61 := fun _ h => h.1

theorem dCf_eq_Gi (i : Fin 5) (α : ℝ) {y : ℝ} (hy : y ∈ Oal S D α) :
    dCf S D i α y = Gi i (fun l => jc S D i α l y) := by
  have ha : alG (S.k y) (maskU i (aV D α y) 0) ≠ 0 := by
    have : maskU i (aV D α y) 0 = u0 D α y := by simp [maskU, aV]
    rw [this]; exact hy.2
  unfold dCf dFX
  rw [jc_eq, ← dF_mask i _ _ _ _ (aV D α y), dF_eq_fderiv i _ _ _ _ _ ha, Gi]
  have hz : zm (vJ (S.k y) (S.m y) (S.p y) (S.q y) (maskU i (aV D α y))) = vJ (S.k y) (S.m y) (S.p y) (S.q y) 0 := by
    funext l; fin_cases l <;> simp [zm, vJ]
  rw [hz, ← dF_eq_fderiv i (S.k y) (S.m y) (S.p y) (S.q y) 0 (by simp [alG])]

/-! ### `BD` membership -/

variable {B Bf : Finset ℝ} {α : ℝ}

/-- The exceptional set: `B ∪ B_f ∪ {x_χ₀, x_χ₁}`. -/
def Ebrk (B Bf : Finset ℝ) : Finset ℝ := B ∪ Bf ∪ {S.xChi0, S.xChi1}

variable (hK : Icc 0 S.xChi1 ⊆ Oal S D α) (hX : S.xChi1 ≤ 60)
include hK hX

omit hX in
theorem bd_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) : BD (Oal S D α) 0 S.xChi1 (Ebrk S B Bf) n f :=
  bd_of_contDiffOn (isOpen_Oal S D α) hK n (hf.of_le (by exact_mod_cast le_top)).contDiffOn

omit hK hX in
theorem mem_Ioo_of {x : ℝ} (hx : x ∈ Oal S D α \ (Ebrk S B Bf : Set ℝ)) : x ∈ Ioo (-1 : ℝ) 61 := hx.1.1

omit hK hX in
theorem notB {x : ℝ} (hx : x ∈ Oal S D α \ (Ebrk S B Bf : Set ℝ)) : x ∉ B ∧ x ∉ Bf ∧ x ≠ S.xChi0 ∧ x ≠ S.xChi1 := by
  have h := hx.2
  simp only [Ebrk, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_coe, not_or] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

theorem bd_slow (hs : S5Reg D B) {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (h5 : ∀ x ∈ Ioo (-1 : ℝ) 61, x ∉ B → ContDiffAt ℝ 5 f x)
    (hb : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 60, x ∉ B → |iteratedDeriv 5 f x| ≤ M) :
    BD (Oal S D α) 0 S.xChi1 (Ebrk S B Bf) 5 f := by
  obtain ⟨M, hM⟩ := hb
  refine bd_of_reg (isOpen_Oal S D α) hK 4 hf.contDiffOn (fun x hx => ?_) ⟨M, fun x hx hE => ?_⟩
  · exact (h5 x (mem_Ioo_of S D hx) (notB S D hx).1).contDiffWithinAt
  · have hB : x ∉ B := fun h => hE (by simp [Ebrk, h])
    exact hM x ⟨hx.1, hx.2.trans hX⟩ hB

theorem bd_u0 (hs : S5Reg D B) : BD (Oal S D α) 0 S.xChi1 (Ebrk S B Bf) 5 (u0 D α) := by
  obtain ⟨M, hM⟩ := hs.s5b
  have h1 := bd_slow (Bf := Bf) S D hK hX hs D.psi3_contDiff (fun x hx hB => (hs.s5 x hx hB).1)
    ⟨M, fun x hx hB => (hM x hx hB).1⟩
  have h2 := bd_slow (Bf := Bf) S D hK hX hs D.h2_contDiff (fun x hx hB => (hs.s5 x hx hB).2)
    ⟨M, fun x hx hB => (hM x hx hB).2⟩
  have hO := isOpen_Oal S D α
  exact bd_add hO hK 5 (bd_const_mul hO hK 5 α h1) (bd_const_mul hO hK 5 (α ^ 2) h2)

theorem bd_aj (hs : S5Reg D B) (j : ℕ) (hj : j ≤ 5) :
    BD (Oal S D α) 0 S.xChi1 (Ebrk S B Bf) (5 - j) (iteratedDeriv j (u0 D α)) := by
  rw [iteratedDeriv_eq_iterate]
  exact bd_iter j (5 - j) (by rw [Nat.sub_add_cancel hj]; exact bd_u0 S D hK hX hs)

theorem bd_f3 (hf : F3Reg D Bf) : BD (Oal S D α) 0 S.xChi1 (Ebrk S B Bf) 4 D.f3 := by
  obtain ⟨M, hM⟩ := hf.c4b
  refine bd_of_reg (isOpen_Oal S D α) hK 3 (hf.c3.mono (Oal_sub S D α)) (fun x hx => ?_) ⟨M, fun x hx hE => ?_⟩
  · exact (hf.c4 x (mem_Ioo_of S D hx) (notB S D hx).2.1).contDiffWithinAt
  · have hB : x ∉ Bf := fun h => hE (by simp [Ebrk, h])
    exact hM x ⟨hx.1, hx.2.trans hX⟩ hB

theorem bd_chi : BD (Oal S D α) 0 S.xChi1 (Ebrk S B Bf) 4 S.chi := by
  obtain ⟨M, hM⟩ := EI.chi_jet_bound S 4
  refine bd_of_reg (isOpen_Oal S D α) hK 3 (EI.contDiff_chi S).contDiffOn (fun x hx => ?_) ⟨M, fun x _ hE => ?_⟩
  · have h := notB S D hx
    exact (EI.contDiffAt_chi S h.2.2.1 h.2.2.2 4).contDiffWithinAt
  · exact hM x (fun h => hE (by simp [Ebrk, h])) (fun h => hE (by simp [Ebrk, h]))

omit hK hX in
theorem contDiff_m : ContDiff ℝ ∞ S.m := (contDiff_infty_iff_deriv.mp (Fr.contDiff_k S)).2

omit hK hX in
theorem contDiff_q : ContDiff ℝ ∞ S.q := S.smooth.inner ℝ S.contDiff_T

theorem bd_PsiH (hf : F3Reg D Bf) (h0 h1 h2 : ℝ) : BD (Oal S D α) 0 S.xChi1 (Ebrk S B Bf) 4 (PsiH S D h0 h1 h2) := by
  have hO := isOpen_Oal S D α
  have hc := bd_chi (B := B) (Bf := Bf) S D hK hX
  have hr := bd_smooth (B := B) (Bf := Bf) S D hK contDiff_rhoX 4
  have hp := bd_smooth (B := B) (Bf := Bf) S D hK (contDiff_pX S) 4
  have hq := bd_smooth (B := B) (Bf := Bf) S D hK (contDiff_psi2X S) 4
  have h3 := bd_f3 (B := B) S D hK hX hf
  exact bd_mul hO hK 4 (bd_mul hO hK 4 hr hc) (bd_add hO hK 4 (bd_add hO hK 4
    (bd_const_mul hO hK 4 h0 (bd_mul hO hK 4 hc hp)) (bd_const_mul hO hK 4 h1 (bd_mul hO hK 4 hc hq)))
    (bd_const_mul hO hK 4 h2 h3))

theorem bd_PsiI (hf : F3Reg D Bf) (j : Fin 3) : BD (Oal S D α) 0 S.xChi1 (Ebrk S B Bf) 4 (PsiI S D j) := by
  fin_cases j <;> exact bd_PsiH S D hK hX hf _ _ _

theorem bd_mk (hs : S5Reg D B) (n : ℕ) (i : Fin 5) (j : ℕ) (hj : j ≤ 4) (hn : j + (i : ℕ) ≤ 5 → n + j ≤ 5) :
    BD (Oal S D α) 0 S.xChi1 (Ebrk S B Bf) n (mk D i j α) := by
  have hO := isOpen_Oal S D α
  by_cases hc : j + (i : ℕ) ≤ 5
  · have e : mk D i j α = iteratedDeriv j (u0 D α) := by funext y; simp [mk, hc]
    rw [e]; exact bd_mono_le hO hK (by have := hn hc; omega) (bd_aj S D hK hX hs j (by omega))
  · have e : mk D i j α = fun _ => 0 := by funext y; simp [mk, hc]
    rw [e]; exact bd_const hO hK _ 0

theorem bd_jc (hs : S5Reg D B) (n : ℕ) (i : Fin 5) (hn : ∀ j ≤ 4, j + (i : ℕ) ≤ 5 → n + j ≤ 5) (l : Fin 9) :
    BD (Oal S D α) 0 S.xChi1 (Ebrk S B Bf) n (jc S D i α l) := by
  fin_cases l
  · exact bd_smooth S D hK (Fr.contDiff_k S) _
  · exact bd_smooth S D hK (contDiff_m S) _
  · exact bd_smooth S D hK (contDiff_pX S) _
  · exact bd_smooth S D hK (contDiff_q S) _
  all_goals exact bd_mk S D hK hX hs n i _ (by norm_num) (hn _ (by norm_num))

omit hK hX in
theorem cont_mk (i : Fin 5) (j : ℕ) (hj : j ≤ 4) : Continuous (mk D i j α) := by
  by_cases hc : j + (i : ℕ) ≤ 5
  · have e : mk D i j α = iteratedDeriv j (u0 D α) := by funext y; simp [mk, hc]
    rw [e]
    have h4 : ContDiff ℝ 4 (u0 D α) := by
      unfold u0; exact (contDiff_const.mul D.psi3_contDiff).add (contDiff_const.mul D.h2_contDiff)
    exact h4.continuous_iteratedDeriv j (by exact_mod_cast hj)
  · have e : mk D i j α = fun _ => 0 := by funext y; simp [mk, hc]
    rw [e]; exact continuous_const

omit hK hX in
theorem cont_jc (i : Fin 5) (l : Fin 9) : Continuous (jc S D i α l) := by
  fin_cases l
  · exact (Fr.contDiff_k S).continuous
  · exact (contDiff_m S).continuous
  · exact (contDiff_pX S).continuous
  · exact (contDiff_q S).continuous
  all_goals exact cont_mk D i _ (by norm_num)

/-- **`dC_i ∈ BD i`.** -/
theorem bd_dCf_n (hs : S5Reg D B) (n : ℕ) (i : Fin 5) (hn : ∀ j ≤ 4, j + (i : ℕ) ≤ 5 → n + j ≤ 5) :
    BD (Oal S D α) 0 S.xChi1 (Ebrk S B Bf) n (dCf S D i α) := by
  have hO := isOpen_Oal S D α
  have hU : ∀ y ∈ Oal S D α, (fun l => jc S D i α l y) ∈ Uset := by
    intro y hy
    show alG (jc S D i α 0 y) (jc S D i α 4 y) ≠ 0
    have : jc S D i α 4 y = u0 D α y := by simp [jc, mk]
    rw [this]; exact hy.2
  have h := bd_comp hO hK (jc S D i α) (fun l => (cont_jc S D i l).continuousOn) hU n (cd_Gi i)
    (bd_jc (Bf := Bf) S D hK hX hs n i hn)
  exact bd_congr hO hK n h fun y hy _ => (dCf_eq_Gi S D i α hy).symm

theorem bd_dCf (hs : S5Reg D B) (i : Fin 5) : BD (Oal S D α) 0 S.xChi1 (Ebrk S B Bf) i (dCf S D i α) :=
  bd_dCf_n S D hK hX hs i i fun j _ h => by omega

/-- `g₀ ∈ BD 1` (continuity of `g₀` on `Oal`). -/
theorem bd_g0 (hs : S5Reg D B) (hf : F3Reg D Bf) (j : Fin 3) :
    BD (Oal S D α) 0 S.xChi1 (Ebrk S B Bf) 1 (fun y => dCf S D 0 α y * PsiI S D j y) :=
  bd_mul (isOpen_Oal S D α) hK 1 (bd_dCf_n S D hK hX hs 1 0 fun j hj _ => by omega)
    (bd_mono_le (isOpen_Oal S D α) hK (by norm_num) (bd_PsiI S D hK hX hf j))

/-- **`g_i = dC_iΨ ∈ BD i`.** -/
theorem bd_g (hs : S5Reg D B) (hf : F3Reg D Bf) (i : Fin 5) (j : Fin 3) :
    BD (Oal S D α) 0 S.xChi1 (Ebrk S B Bf) i (fun y => dCf S D i α y * PsiI S D j y) :=
  bd_mul (isOpen_Oal S D α) hK i (bd_dCf S D hK hX hs i)
    (bd_mono_le (isOpen_Oal S D α) hK (by have := i.isLt; omega) (bd_PsiI S D hK hX hf j))

end CWFlow.Hairclip.ModM

/-- info: 'CWFlow.Hairclip.ModM.bd_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.ModM.bd_g
