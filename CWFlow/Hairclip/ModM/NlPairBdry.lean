import CWFlow.Hairclip.ModM.NlPairChain
import CWFlow.Hairclip.M1Angle

/-!
# Unit M6b, step 5: the boundary terms of the flux (parity at `0`, `χ` flat at `x_χ₁`)

Records: `writeup/lean_wp/UNITM_M6b/`. Precheck `UNITM_M6b/tools/sym_reflect.py` (sympy, `out/sym_reflect.json`):
`F(k, −m, p, −q, u₀, −u₁, u₂, −u₃, u₄) = F(k, m, p, q, u)` (`Fgr_reflect`, here by `ring`).

* germ parity: `f` even on `(−1, 1)` ⇒ odd jets vanish at `0`; `f` odd ⇒ even jets vanish (`ideriv_even0`,
  `ideriv_odd0`; review RM3 F-2);
* profile parity: `p, ψ₂` even, `q, m` odd (`p_neg`, `psi2_neg`, `q_neg`, `m_neg`; `k_neg` exists);
* `dF_i` has parity `(−1)ⁱ` under the reflection (`dF_reflect`), so `dC_i(−y) = (−1)ⁱdC_i(y)` (`dCf_neg`), `Ψ_i` is
  even on `(−1, 1)` (`PsiH_neg`), and `g_i = dC_iΨ` has parity `(−1)ⁱ` there;
* **`Rfl_zero`**: `R(0) = 0` (all `B_lin` terms odd, `w′(0) = w‴(0) = 0`, `A(0, s, 0) = B(0, s, 0) = 0`);
* **`Rfl_end`**: `R(x_χ₁) = 0` (`Ψ = 0` on `[x_χ₁, ∞)`, so the jets of `Ψ` and `g_i` of order `≤ 3` vanish there).
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S BDf

/-! ### Germ parity -/

theorem ideriv_even0 {f : ℝ → ℝ} (he : ∀ y ∈ Ioo (-1 : ℝ) 1, f (-y) = f y) {j : ℕ} (hj : Odd j) :
    iteratedDeriv j f 0 = 0 := by
  have hev : f =ᶠ[𝓝 0] fun y => f (-y) := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with y hy
    exact (he y hy).symm
  have h := hev.iteratedDeriv_eq j
  rw [iteratedDeriv_comp_neg, neg_zero, hj.neg_one_pow, smul_eq_mul] at h
  linarith

theorem ideriv_odd0 {f : ℝ → ℝ} (he : ∀ y ∈ Ioo (-1 : ℝ) 1, f (-y) = -f y) {j : ℕ} (hj : Even j) :
    iteratedDeriv j f 0 = 0 := by
  have hev : (fun y => f (-y)) =ᶠ[𝓝 0] -f := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with y hy
    rw [he y hy]; rfl
  have h := hev.iteratedDeriv_eq j
  rw [iteratedDeriv_neg, iteratedDeriv_comp_neg, neg_zero, hj.neg_one_pow, one_smul] at h
  linarith

/-! ### Parity of the profile -/

variable (S : Shrinker)

theorem p_neg (x : ℝ) : S.p (-x) = S.p x := by
  simp only [Shrinker.p, S.sym, S.nu_neg, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem q_neg (x : ℝ) : S.q (-x) = -S.q x := by
  simp only [Shrinker.q, S.sym, S.T_neg, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im]
  ring

theorem psi2_neg (x : ℝ) : psi2 S (-x) = psi2 S x := by
  simp only [psi2, S.nu_neg, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

theorem m_neg (x : ℝ) : S.m (-x) = -S.m x := by
  have h : deriv (fun y => S.k (-y)) x = -deriv S.k (-x) := deriv_comp_neg S.k x
  have e : (fun y => S.k (-y)) = S.k := funext S.k_neg
  rw [e] at h
  show deriv S.k (-x) = -deriv S.k x
  linarith

theorem rho_neg (x : ℝ) : rho (-x) = rho x := by simp [rho, phi]

/-! ### The reflection symmetry of `F` -/

theorem Jinv_negu1 (k u0 u1 : ℝ) : Jinv k u0 (-u1) = Jinv k u0 u1 := by simp [Jinv, Jg]

/-- **`F(k, −m, p, −q, u₀, −u₁, u₂, −u₃, u₄) = F`** (sympy precheck `sym_reflect.py`). -/
theorem Fgr_reflect (k m p q u0 u1 u2 u3 u4 : ℝ) :
    Fgr k (-m) p (-q) u0 (-u1) u2 (-u3) u4 = Fgr k m p q u0 u1 u2 u3 u4 := by
  unfold Fgr Fcurv Fcore Fquar c000 c100 c010 c001 c110 c200 c300
  rw [Jinv_negu1]
  ring

/-- The reflection of a jet: `u_j ↦ (−1)ʲu_j`. -/
def reflU (U : Fin 5 → ℝ) : Fin 5 → ℝ := fun j => (-1 : ℝ) ^ (j : ℕ) * U j

theorem FgrV_reflect (k m p q : ℝ) (U : Fin 5 → ℝ) : FgrV k (-m) p (-q) (reflU U) = FgrV k m p q U := by
  have := Fgr_reflect k m p q (U 0) (U 1) (U 2) (U 3) (U 4)
  simp only [FgrV, reflU]
  norm_num
  convert this using 2 <;> ring

theorem dF_reflect (i : Fin 5) (k m p q : ℝ) (U : Fin 5 → ℝ) :
    dF i k (-m) p (-q) (reflU U) = (-1 : ℝ) ^ (i : ℕ) * dF i k m p q U := by
  set c : ℝ := (-1 : ℝ) ^ (i : ℕ)
  have hc : c * c = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t' => FgrV k m p q (Function.update U i (U i + t')) := ⟨_, rfl⟩
  have e : (fun t => FgrV k (-m) p (-q) (Function.update (reflU U) i (reflU U i + t)))
      = fun t => g (c * t) := by
    funext t
    rw [hg]
    show _ = FgrV k m p q (Function.update U i (U i + c * t))
    rw [← FgrV_reflect k m p q (Function.update U i (U i + c * t))]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp only [reflU, Function.update_self]; rw [mul_add, ← mul_assoc, hc, one_mul]
    · simp [reflU, Function.update_of_ne hj]
  unfold dF
  rw [e, deriv_comp_mul_left, mul_zero, smul_eq_mul, hg]

variable (D : SlowData)

theorem aV_neg (α y : ℝ) : aV D α (-y) = reflU (aV D α y) := by
  funext j
  have he : (fun x => u0 D α (-x)) = u0 D α := funext fun x => by simp [u0, D.psi3_even, D.h2_even]
  have h := iteratedDeriv_comp_neg (j : ℕ) (u0 D α) y
  rw [he, smul_eq_mul] at h
  show iteratedDeriv j (u0 D α) (-y) = (-1) ^ (j : ℕ) * iteratedDeriv j (u0 D α) y
  have hc : ((-1 : ℝ) ^ (j : ℕ)) * (-1) ^ (j : ℕ) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [h, ← mul_assoc, hc, one_mul]

theorem reflU_zero : reflU (0 : Fin 5 → ℝ) = 0 := by funext j; simp [reflU]

theorem dCf_neg (i : Fin 5) (α y : ℝ) : dCf S D i α (-y) = (-1 : ℝ) ^ (i : ℕ) * dCf S D i α y := by
  unfold dCf dFX
  rw [aV_neg, S.k_neg, m_neg, p_neg, q_neg, dF_reflect, ← reflU_zero, dF_reflect, reflU_zero]
  ring

theorem PsiH_neg {Bf : Finset ℝ} (hf : F3Reg D Bf) (h1x : 1 ≤ S.xChi0) (h0 h1 h2 : ℝ) {y : ℝ}
    (hy : y ∈ Ioo (-1 : ℝ) 1) : PsiH S D h0 h1 h2 (-y) = PsiH S D h0 h1 h2 y := by
  have c1 : S.chi (-y) = 1 := S.chi_of_le (by linarith [hy.1])
  have c2 : S.chi y = 1 := S.chi_of_le (by linarith [hy.2])
  have hmy : y ∈ Ioo (-1 : ℝ) 1 := hy
  unfold PsiH f1 f2
  rw [rho_neg, c1, c2, p_neg, psi2_neg, hf.even y hmy]

theorem PsiI_neg {Bf : Finset ℝ} (hf : F3Reg D Bf) (h1x : 1 ≤ S.xChi0) (j : Fin 3) {y : ℝ}
    (hy : y ∈ Ioo (-1 : ℝ) 1) : PsiI S D j (-y) = PsiI S D j y := by
  fin_cases j <;> exact PsiH_neg S D hf h1x _ _ _ hy

theorem g_neg {Bf : Finset ℝ} (hf : F3Reg D Bf) (h1x : 1 ≤ S.xChi0) (i : Fin 5) (j : Fin 3) (α : ℝ) {y : ℝ}
    (hy : y ∈ Ioo (-1 : ℝ) 1) :
    dCf S D i α (-y) * PsiI S D j (-y) = (-1 : ℝ) ^ (i : ℕ) * (dCf S D i α y * PsiI S D j y) := by
  rw [dCf_neg, PsiI_neg S D hf h1x j hy]; ring

theorem g_even0 {Bf : Finset ℝ} (hf : F3Reg D Bf) (h1x : 1 ≤ S.xChi0) (i : Fin 5) (j : Fin 3) (α : ℝ)
    (hi : Even (i : ℕ)) {n : ℕ} (hn : Odd n) : iteratedDeriv n (fun y => dCf S D i α y * PsiI S D j y) 0 = 0 :=
  ideriv_even0 (fun y hy => by rw [g_neg S D hf h1x i j α hy, hi.neg_one_pow, one_mul]) hn

theorem g_odd0 {Bf : Finset ℝ} (hf : F3Reg D Bf) (h1x : 1 ≤ S.xChi0) (i : Fin 5) (j : Fin 3) (α : ℝ)
    (hi : Odd (i : ℕ)) {n : ℕ} (hn : Even n) : iteratedDeriv n (fun y => dCf S D i α y * PsiI S D j y) 0 = 0 :=
  ideriv_odd0 (fun y hy => by rw [g_neg S D hf h1x i j α hy, hi.neg_one_pow, neg_one_mul]) hn

/-! ### `R(0) = 0` -/

theorem HJ_negu1 (k u0 u1 : ℝ) : HJ k u0 (-u1) = HJ k u0 u1 := by simp [HJ, Jinv_negu1]

theorem aV1_zero (α : ℝ) : aV D α 0 1 = 0 := by
  have h := congrFun (aV_neg D α 0) 1
  simp only [neg_zero, reflU] at h
  norm_num at h
  linarith

theorem m_zero : S.m 0 = 0 := by have := m_neg S 0; simp at this; linarith

theorem q_zero' : S.q 0 = 0 := by have := q_neg S 0; simp at this; linarith

theorem AF_zero_pt {Bf : Finset ℝ} (hf : F3Reg D Bf) (h1x : 1 ≤ S.xChi0) (j : Fin 3) (α s : ℝ) :
    AF S D (PsiI S D j) α 0 s 0 = 0 := by
  have hY : deriv (fun y => YD4 S D (PsiI S D j) α y s 0) 0 = 0 := by
    have h := ideriv_even0 (f := fun y => YD4 S D (PsiI S D j) α y s 0) (j := 1) (fun y hy => by
      simp only [YD4_eq, PhiY, cY]
      rw [PsiI_neg S D hf h1x j hy, S.k_neg, show aV D α (-y) 0 = aV D α y 0 by rw [aV_neg]; simp [reflU],
        show aV D α (-y) 1 = -aV D α y 1 by rw [aV_neg]; simp [reflU], add_zero, add_zero, HJ_negu1, HJ_negu1])
      (by decide)
    simpa using h
  have hD3 : D3f S D α 0 s 0 0 = 0 := by
    unfold D3f dFX
    simp only [dF3_eq]
    obtain ⟨a0, a1, a2, -, -⟩ := shift3_apply (aV D α 0) s 0 0
    simp only [cU, Cof, a0, a1, a2, aV1_zero, m_zero, c010, c110]
    ring
  unfold AF Th
  rw [hY, hD3]
  ring

theorem BF_zero_pt (j : Fin 3) (α s : ℝ) (hal : alG (S.k 0) (aV D α 0 0 + s) ≠ 0) :
    BF S D (PsiI S D j) α 0 s 0 = 0 := by
  rw [BF_eq' S D _ α 0 s 0 hal]
  simp [PhiB, cY, aV1_zero]

/-- **`R(0) = 0`** (parity). -/
theorem Rfl_zero {Bf : Finset ℝ} (hf : F3Reg D Bf) (h1x : 1 ≤ S.xChi0) (j : Fin 3) (α : ℝ) {w : ℝ → ℝ}
    (hw1 : deriv w 0 = 0) (hw3 : iteratedDeriv 3 w 0 = 0) (hal : alG (S.k 0) (aV D α 0 0 + w 0) ≠ 0) :
    Rfl S D (PsiI S D j) α w 0 = 0 := by
  have o1 := g_odd0 S D hf h1x 1 j α (by decide) (n := 0) (by decide)
  have e2 := g_even0 S D hf h1x 2 j α (by decide) (n := 1) (by decide)
  have o30 := g_odd0 S D hf h1x 3 j α (by decide) (n := 0) (by decide)
  have o32 := g_odd0 S D hf h1x 3 j α (by decide) (n := 2) (by decide)
  have e41 := g_even0 S D hf h1x 4 j α (by decide) (n := 1) (by decide)
  have e43 := g_even0 S D hf h1x 4 j α (by decide) (n := 3) (by decide)
  simp only [iteratedDeriv_zero] at o1 o30
  have hw1' : iteratedDeriv 1 w 0 = 0 := by rw [iteratedDeriv_one]; exact hw1
  unfold Rfl Blin
  rw [Pq_eq, hw1, AF_zero_pt S D hf h1x j α, BF_zero_pt S D j α _ hal, e2, o32, e41, e43, hw1', hw3]
  simp only [o1, o30]
  ring

/-! ### `R(x_χ₁) = 0` -/

theorem PsiI_of_ge (j : Fin 3) {y : ℝ} (hy : S.xChi1 ≤ y) : PsiI S D j y = 0 := by
  fin_cases j <;> simp [PsiI, PsiH, S.chi_of_ge hy]

theorem g_jet_end {Bf : Finset ℝ} (hf : F3Reg D Bf) (i : Fin 5) (j : Fin 3) (α : ℝ) {n : ℕ}
    (hc : ContinuousAt (iteratedDeriv n (fun y => dCf S D i α y * PsiI S D j y)) S.xChi1) :
    iteratedDeriv n (fun y => dCf S D i α y * PsiI S D j y) S.xChi1 = 0 :=
  EI.iteratedDeriv_eq_zero_of_Ioi hc fun y hy => by rw [PsiI_of_ge S D j (le_of_lt hy), mul_zero]

/-- **`R(x_χ₁) = 0`** (`χ` flat): with the jets of `g_i` of order `< i` continuous at `x_χ₁`. -/
theorem Rfl_end {Bf : Finset ℝ} (hf : F3Reg D Bf) (j : Fin 3) (α : ℝ) {w : ℝ → ℝ}
    (hX : S.xChi1 ∈ Ioo (-1 : ℝ) 61)
    (hal : alG (S.k S.xChi1) (aV D α S.xChi1 0 + w S.xChi1) ≠ 0) (hb : alG (S.k S.xChi1) (aV D α S.xChi1 0) ≠ 0)
    (hc : ∀ i : Fin 5, ∀ n < (i : ℕ),
      ContinuousAt (iteratedDeriv n (fun y => dCf S D i α y * PsiI S D j y)) S.xChi1) :
    Rfl S D (PsiI S D j) α w S.xChi1 = 0 := by
  have hΨ := contDiffOn_PsiI S D hf j
  have hP0 : PsiI S D j S.xChi1 = 0 := PsiI_of_ge S D j le_rfl
  -- `Ψ′(x_χ₁) = 0`
  have hPd : HasDerivAt (PsiI S D j) 0 S.xChi1 := by
    have hd := ((hΨ.differentiableOn (by norm_num)) S.xChi1 hX).differentiableAt (isOpen_Ioo.mem_nhds hX)
    have hz : iteratedDeriv 1 (PsiI S D j) S.xChi1 = 0 :=
      EI.iteratedDeriv_eq_zero_of_Ioi
        (EI.continuousAt_iteratedDeriv_of_contDiffAt (hΨ.contDiffAt (isOpen_Ioo.mem_nhds hX)) (by norm_num))
        fun y hy => PsiI_of_ge S D j (le_of_lt hy)
    rw [iteratedDeriv_one] at hz
    rw [← hz]; exact hd.hasDerivAt
  -- `A(x_χ₁, s, r) = 0`, `B(x_χ₁, s, r) = 0`
  have hBF : BF S D (PsiI S D j) α S.xChi1 (w S.xChi1) (deriv w S.xChi1) = 0 := by
    rw [BF_eq' S D _ α S.xChi1 _ _ hal]; simp [PhiB, cY, hP0]
  have hAF : AF S D (PsiI S D j) α S.xChi1 (w S.xChi1) (deriv w S.xChi1) = 0 := by
    have hK : DifferentiableAt ℝ (fun y => PhiY (1, S.k y, aV D α y 0, aV D α y 1) (w S.xChi1) (deriv w S.xChi1))
        S.xChi1 := by
      have hcd : HasDerivAt (fun y => ((1 : ℝ), S.k y, aV D α y 0, aV D α y 1))
          ((0 : ℝ), S.m S.xChi1, aV D α S.xChi1 1, aV D α S.xChi1 2) S.xChi1 :=
        (hasDerivAt_const _ _).prodMk ((Fr.hasDerivAt_k S S.xChi1).prodMk ((ha_j D α S.xChi1 0 (by norm_num)).prodMk
          (ha_j D α S.xChi1 1 (by norm_num))))
      have hY := cd_PhiY (c := fun q : P4 × ℝ × ℝ => q.1) (s := fun q => q.2.1) (r := fun q => q.2.2)
        (x := (((1 : ℝ), S.k S.xChi1, aV D α S.xChi1 0, aV D α S.xChi1 1), w S.xChi1, deriv w S.xChi1)) contDiffAt_fst (by fun_prop) (by fun_prop)
        hal hb
      exact (hd_full (Φ := fun q : P4 × ℝ × ℝ => PhiY q.1 q.2.1 q.2.2) (f := fun _ => w S.xChi1) (g := fun _ => deriv w S.xChi1)
        (hY.differentiableAt (by simp)).hasFDerivAt hcd (hasDerivAt_const _ _) (hasDerivAt_const _ _)).differentiableAt
    have eY : (fun y => YD4 S D (PsiI S D j) α y (w S.xChi1) (deriv w S.xChi1))
        = fun y => PsiI S D j y * PhiY (1, S.k y, aV D α y 0, aV D α y 1) (w S.xChi1) (deriv w S.xChi1) := by
      funext y; simp only [YD4_eq, PhiY, cY, one_mul]
    have hy : deriv (fun y => YD4 S D (PsiI S D j) α y (w S.xChi1) (deriv w S.xChi1)) S.xChi1 = 0 := by
      rw [eY]; exact (hPd.mul hK.hasDerivAt).deriv.trans (by rw [hP0]; ring)
    have hs : (fun t => YD4 S D (PsiI S D j) α S.xChi1 t (deriv w S.xChi1)) = fun _ => 0 := by
      funext t; simp only [YD4, hP0, zero_mul]
    unfold AF Th
    rw [hy, hs, deriv_const, hP0]
    ring
  have b1 := g_jet_end S D hf 1 j α (n := 0) (hc 1 0 (by decide))
  have b2 := g_jet_end S D hf 2 j α (n := 0) (hc 2 0 (by decide))
  have b21 := g_jet_end S D hf 2 j α (n := 1) (hc 2 1 (by decide))
  have b3 := g_jet_end S D hf 3 j α (n := 0) (hc 3 0 (by decide))
  have b31 := g_jet_end S D hf 3 j α (n := 1) (hc 3 1 (by decide))
  have b32 := g_jet_end S D hf 3 j α (n := 2) (hc 3 2 (by decide))
  have b4 := g_jet_end S D hf 4 j α (n := 0) (hc 4 0 (by decide))
  have b41 := g_jet_end S D hf 4 j α (n := 1) (hc 4 1 (by decide))
  have b42 := g_jet_end S D hf 4 j α (n := 2) (hc 4 2 (by decide))
  have b43 := g_jet_end S D hf 4 j α (n := 3) (hc 4 3 (by decide))
  simp only [iteratedDeriv_zero, Nat.cast_ofNat] at b1 b2 b3 b4 b21 b31 b32 b41 b42 b43
  unfold Rfl Blin
  rw [Pq_eq, hAF, hBF, b21, b31, b32, b41, b42, b43]
  simp only [YD4, hP0]
  ring

/-- info: 'CWFlow.Hairclip.ModM.Rfl_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rfl_zero

/-- info: 'CWFlow.Hairclip.ModM.Rfl_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rfl_end

end CWFlow.Hairclip.ModM
