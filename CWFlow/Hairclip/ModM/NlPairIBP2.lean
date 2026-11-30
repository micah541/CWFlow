import CWFlow.Hairclip.ModM.NlPairCont
import CWFlow.Hairclip.E02S.Split

/-!
# Unit M6b, steps 1, 4, 6 and the assembly: **`NlIBP` proved** (`nlIBP_hair`)

Records: `writeup/lean_wp/UNITM_M6b/`.

* `psiPair_eq`: `Ψ_i-pairing = ∫₀^{x_χ₁} Ψ_i N(w)` (linearity of `ipRho`, `pNl = χN`);
* `lam_GA`: `Λ_i` is a.e. bounded and a.e.-strongly measurable on `(0, b]`, `b ≤ x_χ₁` (`Λ_i = Σ(−1)ʲg_j⁽ʲ⁾`,
  `g_j ∈ BD j`, `bd_top`; the `j = 0` term is continuous, `bd_g0`); hence integrable;
* `cont_Rfl`: the flux is continuous where `al ≠ 0`;
* **`nlIBP_hair`**: tip box, `F3Reg`, `NumE0T`, `6(1 − AG_MIN) < 1` ⇒ `NlIBP S D B` (FTC `K6.integral_eq_of_flux`
  with the exceptional set `B ∪ B_f ∪ {x_χ₀, x_χ₁}`, `flux_hasDerivAt`, `Rfl_zero`, `Rfl_end`). The `C⁵` data of
  `ψ̂₃, ĥ₂` come from the state's `EIReg` (review RM3 F-1).
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S BDf

variable (S : Shrinker) (D : SlowData)

/-! ### Step 1: the pairing as an integral -/

theorem psiPair_eq (i : Fin 3) (α : ℝ) (w : ℝ → ℝ)
    (h1 : IntervalIntegrable (fun x => rho x * pNl S D α w x * f1 S x) volume 0 S.xChi1)
    (h2 : IntervalIntegrable (fun x => rho x * pNl S D α w x * f2 S x) volume 0 S.xChi1)
    (h3 : IntervalIntegrable (fun x => rho x * pNl S D α w x * D.f3 x) volume 0 S.xChi1) :
    PsiPair S D i α w = ∫ x in (0 : ℝ)..S.xChi1, PsiI S D i x * NAt S D α w x := by
  have key : ∀ c0 c1 c2 : ℝ, ∫ x in (0 : ℝ)..S.xChi1, PsiH S D c0 c1 c2 x * NAt S D α w x
      = c0 * ipRho S (pNl S D α w) (f1 S) + c1 * ipRho S (pNl S D α w) (f2 S) + c2 * ipRho S (pNl S D α w) D.f3 := by
    intro c0 c1 c2
    unfold ipRho
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← integral_add (h1.const_mul c0) (h2.const_mul c1),
      ← integral_add ((h1.const_mul c0).add (h2.const_mul c1)) (h3.const_mul c2)]
    congr 1; funext x
    simp only [PsiH, pNl]; ring
  fin_cases i <;> simp only [PsiPair, PsiI, Psi0, Psi1, Psi2, msOf] <;> rw [key]

/-! ### `Λ` is bounded and measurable -/

variable {B Bf : Finset ℝ} {α : ℝ}

theorem lam_GA (hK : Icc 0 S.xChi1 ⊆ Oal S D α) (hX : S.xChi1 ≤ 60) (hs : S5Reg D B) (hf : F3Reg D Bf) (j : Fin 3)
    {b : ℝ} (hbX : b ≤ S.xChi1) : GA b (Lam S D (PsiI S D j) α) := by
  have hO := isOpen_Oal S D α
  have hsub : Icc 0 b ⊆ Icc 0 S.xChi1 := Icc_subset_Icc le_rfl hbX
  have hc : ∀ c : ℝ, GA b fun _ => c := fun c => GA.of_cont continuousOn_const
  have T : ∀ k : ℕ, ∀ i : Fin 5, (i : ℕ) = k + 1 →
      GA b (fun x => (-1 : ℝ) ^ (i : ℕ) * iteratedDeriv i (fun y => dCf S D i α y * PsiI S D j y) x) := by
    intro k i hi
    have hg := bd_g (B := B) S D hK hX hs hf i j
    obtain ⟨M, hM⟩ := bd_top hg
    refine (hc _).mul (GA.of_BM (Bv := Ebrk S B Bf) ⟨?_, M, fun x hx hE => hM x (hsub hx) hE⟩)
    rw [hi]; exact EI.measurable_iteratedDeriv_succ _ k
  have T0 : GA b (fun x => (-1 : ℝ) ^ ((0 : Fin 5) : ℕ) *
      iteratedDeriv ((0 : Fin 5) : ℕ) (fun y => dCf S D 0 α y * PsiI S D j y) x) := by
    refine (hc _).mul (GA.of_cont ?_)
    simp only [Fin.val_zero, iteratedDeriv_zero]
    exact ((bd_g0 (B := B) S D hK hX hs hf j).1.mono hK).mono hsub
  have e : Lam S D (PsiI S D j) α = fun x =>
      (-1 : ℝ) ^ ((0 : Fin 5) : ℕ) * iteratedDeriv ((0 : Fin 5) : ℕ) (fun y => dCf S D 0 α y * PsiI S D j y) x
      + (-1 : ℝ) ^ ((1 : Fin 5) : ℕ) * iteratedDeriv ((1 : Fin 5) : ℕ) (fun y => dCf S D 1 α y * PsiI S D j y) x
      + (-1 : ℝ) ^ ((2 : Fin 5) : ℕ) * iteratedDeriv ((2 : Fin 5) : ℕ) (fun y => dCf S D 2 α y * PsiI S D j y) x
      + (-1 : ℝ) ^ ((3 : Fin 5) : ℕ) * iteratedDeriv ((3 : Fin 5) : ℕ) (fun y => dCf S D 3 α y * PsiI S D j y) x
      + (-1 : ℝ) ^ ((4 : Fin 5) : ℕ) * iteratedDeriv ((4 : Fin 5) : ℕ) (fun y => dCf S D 4 α y * PsiI S D j y) x := by
    funext x; simp only [Lam, Fin.sum_univ_five]
  rw [e]
  exact ((((T0.add (T 0 1 rfl)).add (T 1 2 rfl)).add (T 2 3 rfl)).add (T 3 4 rfl))

/-! ### Continuity of the flux -/

theorem cont_Rfl {Ψ : ℝ → ℝ} (hΨ : ContDiffOn ℝ 3 Ψ (Ioo (-1) 61)) {w : ℝ → ℝ} (hw : ContDiffOn ℝ 4 w (Ioo (-1) 61))
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61) (h0 : alG (S.k x) (aV D α x 0 + w x) ≠ 0)
    (hb : alG (S.k x) (aV D α x 0 + 0) ≠ 0)
    (hc : ∀ i : Fin 5, ∀ n < (i : ℕ), ContinuousAt (iteratedDeriv n (fun y => dCf S D i α y * Ψ y)) x) :
    ContinuousAt (Rfl S D Ψ α w) x := by
  have w0 := cont_w0 hw hx
  have w1 := cont_wj hw hx 1 (by norm_num)
  have w2 := cont_wj hw hx 2 (by norm_num)
  have w3 := cont_wj hw hx 3 (by norm_num)
  have w1' := cont_w1 hw hx
  have g1 := hc 1 0 (by decide)
  have g2 := hc 2 0 (by decide)
  have g21 := hc 2 1 (by decide)
  have g3 := hc 3 0 (by decide)
  have g31 := hc 3 1 (by decide)
  have g32 := hc 3 2 (by decide)
  have g4 := hc 4 0 (by decide)
  have g41 := hc 4 1 (by decide)
  have g42 := hc 4 2 (by decide)
  have g43 := hc 4 3 (by decide)
  simp only [iteratedDeriv_zero, Nat.cast_ofNat] at g1 g2 g3 g4 g21 g31 g32 g41 g42 g43
  have hBl : ContinuousAt (Blin (fun y => dCf S D 1 α y * Ψ y) (fun y => dCf S D 2 α y * Ψ y)
      (fun y => dCf S D 3 α y * Ψ y) (fun y => dCf S D 4 α y * Ψ y) w) x := by
    unfold Blin
    exact (((g1.mul w0).add ((g2.mul w1).sub (g21.mul w0))).add (((g3.mul w2).sub (g31.mul w1)).add
      (g32.mul w0))).add ((((g4.mul w3).sub (g41.mul w2)).add (g42.mul w1)).sub (g43.mul w0))
  -- `ΨD₄` along the jet
  have hY : ContinuousAt (fun y => YD4 S D Ψ α y (w y) (deriv w y)) x := by
    rw [show (fun y => YD4 S D Ψ α y (w y) (deriv w y)) = fun y => YH (cY S D Ψ α y, w y, deriv w y) from
      funext fun y => YD4_eq S D Ψ α y _ _]
    have hd := cd_PhiY (c := fun q : P4 × ℝ × ℝ => q.1) (s := fun q => q.2.1) (r := fun q => q.2.2)
      (x := (cY S D Ψ α x, w x, deriv w x)) contDiffAt_fst (by fun_prop) (by fun_prop) h0 (al0 hb)
    exact ContinuousAt.comp (g := YH) (f := fun y => (cY S D Ψ α y, w y, deriv w y)) hd.continuousAt
      ((cont_cY S D (α := α) hΨ hx).prodMk (w0.prodMk w1'))
  -- `A`, `B` along the jet
  have hA : ContinuousAt (fun y => AF S D Ψ α y (w y) (deriv w y)) x := by
    have hd := cdA_at S D (Ψ := Ψ) (z1 := deriv w x) h0 hb
    refine (ContinuousAt.comp (g := AH) (f := fun y => (CCof S D Ψ α y, w y, deriv w y)) hd.continuousAt
      ((cont_CCof S D (α := α) hΨ hx).prodMk (w0.prodMk w1'))).congr ?_
    filter_upwards [ev_state S D hw hx h0, ev_base S D hb] with y ⟨hy, e0⟩ eb
    exact (AF_eq S D (hasDerivAt_cY S D hΨ α hy) (phiY_diff (c := cY S D Ψ α y) e0 (al0 eb))).symm
  have hB : ContinuousAt (fun y => BF S D Ψ α y (w y) (deriv w y)) x := by
    have hd := cdB_at S D (Ψ := Ψ) (z1 := deriv w x) h0
    refine (ContinuousAt.comp (g := BH) (f := fun y => (cY S D Ψ α y, w y, deriv w y)) hd.continuousAt
      ((cont_cY S D (α := α) hΨ hx).prodMk (w0.prodMk w1'))).congr ?_
    filter_upwards [ev_state S D hw hx h0] with y ⟨_, e0⟩
    exact (BF_eq' S D Ψ α y _ _ e0).symm
  have hP : ContinuousAt (fun y => Pq S D Ψ α y (w y) (deriv w y) (iteratedDeriv 2 w y)) x := by
    rw [show (fun y => Pq S D Ψ α y (w y) (deriv w y) (iteratedDeriv 2 w y)) = fun y =>
        AF S D Ψ α y (w y) (deriv w y) * iteratedDeriv 2 w y
          + BF S D Ψ α y (w y) (deriv w y) * (iteratedDeriv 2 w y ^ 2 / 2) from
      funext fun y => Pq_eq S D Ψ α y _ _ _]
    exact (hA.mul w2).add (hB.mul ((w2.pow 2).div_const 2))
  exact (hBl.add (hY.mul w3)).add hP

/-! ### `NlIBP` -/

/-- The jet box of the state gives `al ≠ 0` along `[0, x_χ₁]`, with and without `w`. -/
theorem al_state {C : E02C} (hT : NumE0T S D C) (hag : 6 * (1 - C.AG_MIN) < 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) S.xChi1) (hα : |α| ≤ 5e-4) {z : ℝ} (hz : |z| < 1 / 40) :
    alG (S.k x) (aV D α x 0 + z) ≠ 0 := by
  have h := al_pos_of hT hx hα hz
  have e : aV D α x 0 = u0 D α x := by simp [aV]
  rw [e]; exact (lt_of_lt_of_le (by linarith) h).ne'

/-- **M6b: `NlIBP` holds** under the tip box, `F3Reg`, `NumE0T` and `6(1 − AG_MIN) < 1`. -/
theorem nlIBP_hair {C : E02C} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hf : F3Reg D Bf)
    (hT : NumE0T S D C) (hag : 6 * (1 - C.AG_MIN) < 1) : NlIBP S D B := by
  intro α w S0 S1 S2 S3 hr _ _ hbox i
  obtain ⟨hα, -, -, hcore, hstrip, hS0, -, -⟩ := hbox
  have hX0 : 0 ≤ S.xChi1 := by unfold Shrinker.xChi1; linarith
  have hX60 : S.xChi1 ≤ 60 := by unfold Shrinker.xChi1; linarith
  have h1x : 1 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have h01 : S.xChi0 ≤ S.xChi1 := by unfold Shrinker.xChi0 Shrinker.xChi1; linarith
  have hsub : Icc 0 S.xChi1 ⊆ Ioo (-1) 61 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hXI : S.xChi1 ∈ Ioo (-1 : ℝ) 61 := hsub ⟨hX0, le_rfl⟩
  have hwb : ∀ x ∈ Icc 0 S.xChi1, |w x| < 1 / 40 := by
    intro x hx
    rcases le_total x S.xChi0 with h | h
    · have := (hcore x ⟨hx.1, h⟩).1; linarith
    · have := (hstrip x ⟨h, hx.2⟩).1; linarith
  have alw : ∀ x ∈ Icc 0 S.xChi1, alG (S.k x) (aV D α x 0 + w x) ≠ 0 := fun x hx =>
    al_state S D hT hag hx hα (hwb x hx)
  have al0' : ∀ x ∈ Icc 0 S.xChi1, alG (S.k x) (aV D α x 0 + 0) ≠ 0 := fun x hx =>
    al_state S D hT hag hx hα (by norm_num)
  have hK : Icc 0 S.xChi1 ⊆ Oal S D α := fun x hx => ⟨hsub hx, by simpa [aV] using al0' x hx⟩
  have hs := S5Reg.of_eiReg hr
  have hΨ := contDiffOn_PsiI S D hf i
  have hw := hr.w4
  have hO := isOpen_Oal S D α
  have hg : ∀ k : Fin 5, BD (Oal S D α) 0 S.xChi1 (Ebrk S B Bf) k (fun y => dCf S D k α y * PsiI S D i y) :=
    fun k => bd_g S D hK hX60 hs hf k i
  have hgc : ∀ x ∈ Icc 0 S.xChi1, ∀ k : Fin 5, ∀ n < (k : ℕ),
      ContinuousAt (iteratedDeriv n (fun y => dCf S D k α y * PsiI S D i y)) x := fun x hx k n hn =>
    (bd_contOn_iter (hg k) hn).continuousAt (hO.mem_nhds (hK hx))
  have hgd : ∀ x ∈ Icc 0 S.xChi1, x ∉ Ebrk S B Bf → ∀ k : Fin 5,
      DerivUpTo (fun y => dCf S D k α y * PsiI S D i y) k x := fun x hx hE k n hn =>
    bd_hasDerivAt (hg k) hn (hK hx) (Or.inr hE)
  -- integrability
  have hLam : IntervalIntegrable (Lam S D (PsiI S D i) α) volume 0 S.xChi1 :=
    (lam_GA S D hK hX60 hs hf i le_rfl).ii hX0
  have cw : ContinuousOn w (Icc 0 S.xChi1) := fun x hx => (cont_w0 hw (hsub hx)).continuousWithinAt
  have iwL : IntervalIntegrable (fun x => w x * Lam S D (PsiI S D i) α x) volume 0 S.xChi1 :=
    hLam.continuousOn_mul (by rw [uIcc_of_le hX0]; exact cw)
  have iQR : IntervalIntegrable (fun x => QR S D (PsiI S D i) α x (w x) (deriv w x) (iteratedDeriv 2 w x))
      volume 0 S.xChi1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hX0]
    exact fun x hx => (cont_QRJ S D hΨ hw (hsub hx) (alw x hx) (al0' x hx)).continuousWithinAt
  have cN : ∀ x ∈ Icc 0 S.xChi1, ContinuousAt (NAt S D α w) x := fun x hx =>
    cont_NAt S D hΨ hw (hsub hx) (alw x hx) (al0' x hx)
  have iF : IntervalIntegrable (fun x => PsiI S D i x * NAt S D α w x) volume 0 S.xChi1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hX0]
    exact fun x hx => ((cont_Psij hΨ (hsub hx) 0 (by norm_num)).mul (cN x hx)).continuousWithinAt
  have iP : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 S.xChi1) →
      IntervalIntegrable (fun x => rho x * pNl S D α w x * f x) volume 0 S.xChi1 := by
    intro f hfc
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hX0]
    intro x hx
    have hr : ContinuousAt rho x := contDiff_rhoX.continuous.continuousAt
    have hch : ContinuousAt S.chi x := (EI.contDiff_chi S).continuous.continuousAt
    exact ((hr.continuousWithinAt.mul ((hch.mul (cN x hx)).continuousWithinAt)).mul (hfc x hx))
  have cf1 : ContinuousOn (f1 S) (Icc 0 S.xChi1) :=
    ((EI.contDiff_chi S).continuous.mul (contDiff_pX S).continuous).continuousOn
  have cf2 : ContinuousOn (f2 S) (Icc 0 S.xChi1) :=
    ((EI.contDiff_chi S).continuous.mul (contDiff_psi2X S).continuous).continuousOn
  have cf3 : ContinuousOn D.f3 (Icc 0 S.xChi1) := hf.c3.continuousOn.mono hsub
  -- the flux identity
  have hFTC := K6.integral_eq_of_flux (f := fun x => PsiI S D i x * NAt S D α w x)
    (g := fun x => w x * Lam S D (PsiI S D i) α x + QR S D (PsiI S D i) α x (w x) (deriv w x) (iteratedDeriv 2 w x))
    (R := Rfl S D (PsiI S D i) α w) hX0 (Ebrk S B Bf)
    (fun x hx => (cont_Rfl S D hΨ hw (hsub hx) (alw x hx) (al0' x hx) (hgc x hx)).continuousWithinAt)
    (Rfl_zero S D hf h1x i α hr.even.1 hr.even.2 (alw 0 ⟨le_rfl, hX0⟩))
    (Rfl_end S D hf i α hXI (alw _ ⟨hX0, le_rfl⟩) (al0 (al0' _ ⟨hX0, le_rfl⟩)) (hgc _ ⟨hX0, le_rfl⟩))
    (fun x hx hE => flux_hasDerivAt S D hΨ hw (hsub (Ioo_subset_Icc_self hx)) (alw x (Ioo_subset_Icc_self hx))
      (al0' x (Ioo_subset_Icc_self hx)) (hgd x (Ioo_subset_Icc_self hx) hE 1) (hgd x (Ioo_subset_Icc_self hx) hE 2)
      (hgd x (Ioo_subset_Icc_self hx) hE 3) (hgd x (Ioo_subset_Icc_self hx) hE 4))
    iF (iwL.add iQR)
  refine ⟨iwL, iQR, ?_⟩
  rw [psiPair_eq S D i α w (iP _ cf1) (iP _ cf2) (iP _ cf3), hFTC, integral_add iwL iQR]

/-- info: 'CWFlow.Hairclip.ModM.nlIBP_hair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nlIBP_hair

end CWFlow.Hairclip.ModM
