import CWFlow.Hairclip.EI.SupsInterp

/-!
# WP-21d, part 5: the derived sups (`derivedSups_statement`)

`EIS/DerivedSups.lean`, `derivedSups_statement` (`ei:42`; `rhs_iv.py:241–252`; `SOB_NOTES.md` (I2), (I2_W)):
the verifier's formulas `supsV C (normsOf S w)` bound the true sups, i.e. `SupHyp w (supsV C N)`.

* `ρ`-Sobolev (`sset0/1/2`): Toolkit `abs_le_right_K` for `f = w̃^{(j)}` on `[0, x_{χ1}]`, `f(x_{χ1}) = 0`,
  `Ψ = Φ₁(X)` (`NumEIW.PHX`), `K` = a region constant with `1 ≤ Kρ(x)`: `K_{12}` on `[0, 12]` and the `KREG` fields on
  their regions; `K_ρ(16.25) = e^{φ(16.25)}` (exact) on `[0, 16.25]` (`φ` increasing on `x ≥ 0`). On `[0, 16.25]`,
  `w̃ = w` near `x` (`χ = 1` for `x < x_{χ0}`).
* `W`-Sobolev (`sI1`, `sI2`, `supv2`): `abs_le_right_K` for `f = v^{(j)}` on `[10.25, 60]`, `f(60) = 0`, `Ψ = Ψ_{1W}`,
  `K = K_W` on `[16.25, 34.25]`.
* Hardy (`S0s`): Toolkit `abs_le_hardy` on `[16.25, 34.25]` (`v = w′` there),
  `Φ(x) ≤ Φ(34.25) ≤ min(PHI34, PHI34_c4)`, `‖v‖_{W,[16.25,34.25]} ≤ V₀`.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit

/-! ### `φ` increasing, `K_ρ` facts -/

theorem phi_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : phi x ≤ phi y := by
  unfold phi
  have h : 1 + x ^ 2 ≤ 1 + y ^ 2 := by nlinarith
  have := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 2 / 3)
  linarith

theorem one_le_KR16_rho {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 16.25) : 1 ≤ KR16 * rho x := by
  unfold KR16 rho
  rw [← Real.exp_add, Real.one_le_exp_iff]
  linarith [phi_mono hx hx']

theorem one_le_of_inv_le {r K : ℝ} (hr : 0 < r) (h : r⁻¹ ≤ K) : 1 ≤ K * r := by
  have := mul_le_mul_of_nonneg_right h hr.le
  rwa [inv_mul_cancel₀ hr.ne'] at this

/-- `x` below one of seven numbers is below their nested `max` (the shape of `supsV.Sall34`). -/
theorem le_max7 {a b c d e f g x : ℝ}
    (h : x ≤ a ∨ x ≤ b ∨ x ≤ c ∨ x ≤ d ∨ x ≤ e ∨ x ≤ f ∨ x ≤ g) :
    x ≤ max (max (max (max (max (max a b) c) d) e) f) g := by
  simp only [le_max_iff]; tauto

/-! ### Sobolev at one point -/

section sob

variable {D : SlowData} {B : Finset ℝ} {C : EIC} {w : ℝ → ℝ} (S : Shrinker)

/-- `ρ`-Sobolev for `w̃^{(j)}`, `j ≤ 2`, in the verifier's form `(N_j K(Φ₁N_j + 2N_{j+1}))^{1/2}`. -/
theorem rho_sob (hN : NumEIW S C) (h : EIReg D B w) (hσ : -2.25 ≤ S.sigmaTip) (hσ' : S.sigmaTip ≤ -2.249)
    {j : ℕ} (hj : j < 3) {K x : ℝ} (hx : x ∈ Icc (0 : ℝ) S.xChi1) (hK : 1 ≤ K * rho x) :
    |iteratedDeriv j (wTilde S w) x|
      ≤ √(wl2 rho 0 S.xChi1 (iteratedDeriv j (wTilde S w))
          * (K * (C.PHX * wl2 rho 0 S.xChi1 (iteratedDeriv j (wTilde S w))
            + 2 * wl2 rho 0 S.xChi1 (iteratedDeriv (j + 1) (wTilde S w))))) := by
  have hX : S.xChi1 ≤ 34.25 := xChi1_le S hσ
  have hPHX : ∀ z ∈ Icc (0 : ℝ) S.xChi1, dphi z ≤ C.PHX := fun z hz => hN.PHX z ⟨hz.1, hz.2.trans hX⟩
  have hΨ : 0 ≤ C.PHX := by
    have := hPHX 0 ⟨le_rfl, by linarith [xChi1_ge S hσ']⟩; simpa using this
  have hb := abs_le_right_K (WJet2.toWJet1 (rho_wJet2 0 S.xChi1)) (wt_cont S h hσ (by omega))
    (wt_cont S h hσ (by omega)) (wt_hasDeriv S h hσ hj) (wt_jet_zero_right S h hσ hσ' (by omega)) hΨ hPHX hx hK
  refine hb.trans (le_of_eq ?_)
  congr 1; ring

/-- `W`-Sobolev for `v^{(j)}`, `j ≤ 2`, on `[16.25, 34.25]` with `K_W`. -/
theorem W_sob (hN : NumEIW S C) (h : EIReg D B w) {j : ℕ} (hj : j < 3) {x : ℝ} (hx : x ∈ Icc xIR1 34.25) :
    |iteratedDeriv j (vOf w) x|
      ≤ √(wl2 wW xIR0 xOR1 (iteratedDeriv j (vOf w))
          * (C.KW * (C.PSI1W * wl2 wW xIR0 xOR1 (iteratedDeriv j (vOf w))
            + 2 * wl2 wW xIR0 xOR1 (iteratedDeriv (j + 1) (vOf w))))) := by
  have hv := reg_jet4_v h
  have hx' : x ∈ Icc xIR0 xOR1 := ⟨by unfold xIR0; unfold xIR1 at hx; linarith [hx.1], by unfold xOR1; linarith [hx.2]⟩
  have hΨ : 0 ≤ C.PSI1W := (dpsi_nonneg (by norm_num [xIR0])).trans (hN.PSI1W xIR0 ⟨le_rfl, by norm_num [xIR0, xOR1]⟩)
  have hK : 1 ≤ C.KW * wW x := one_le_of_inv_le (wW_pos x) (hN.KW x hx)
  have hW1 := WJet2.toWJet1 (wJet4_wW xIR0 xOR1).toWJet2
  have hb : |iteratedDeriv j (vOf w) x|
      ≤ √(C.KW * (C.PSI1W * wl2 wW xIR0 xOR1 (iteratedDeriv j (vOf w)) ^ 2
        + 2 * (wl2 wW xIR0 xOR1 (iteratedDeriv j (vOf w)) * wl2 wW xIR0 xOR1 (iteratedDeriv (j + 1) (vOf w))))) := by
    interval_cases j
    · exact abs_le_right_K hW1 hv.c0 hv.c1 hv.d0 (v_jet_zero_right h (by norm_num)) hΨ hN.PSI1W hx' hK
    · exact abs_le_right_K hW1 hv.c1 hv.c2 hv.d1 (v_jet_zero_right h (by norm_num)) hΨ hN.PSI1W hx' hK
    · exact abs_le_right_K hW1 hv.c2 hv.c3 hv.d2 (v_jet_zero_right h (by norm_num)) hΨ hN.PSI1W hx' hK
  refine hb.trans (le_of_eq ?_)
  congr 1; ring

/-- `w(x) = w̃(x)` and the jets agree for `x ≤ 16.25`. -/
theorem w_eq_wt (hσ' : S.sigmaTip ≤ -2.249) {x : ℝ} (hx : x ≤ 16.25) (k : ℕ) :
    iteratedDeriv k w x = iteratedDeriv k (wTilde S w) x :=
  (iteratedDeriv_wTilde_of_lt S w (by unfold Shrinker.xChi0; linarith) k).symm

/-- Hardy on `[16.25, 34.25]`: `|w(x)| ≤ |w(16.25)| + Φ(34.25)^{1/2} V₀`, `Φ(34.25) ≤ min(PHI34, PHI34_c4)`. -/
theorem hardy_S0s (hN : NumEIW S C) (h : EIReg D B w) {x : ℝ} (hx : x ∈ Icc xIR1 34.25) :
    |w x| ≤ |w xIR1| + √(min C.PHI34 C.PHI34_c4) * wl2 wW xIR0 xOR1 (iteratedDeriv 0 (vOf w)) := by
  have hv := reg_jet4_v h
  have h01 : xIR1 ≤ (34.25 : ℝ) := by norm_num [xIR1]
  have hsub : Icc xIR1 (34.25 : ℝ) ⊆ Icc xIR0 xOR1 := Icc_subset_Icc (by norm_num [xIR0, xIR1]) (by norm_num [xOR1])
  have hvc : ContinuousOn (vOf w) (Icc xIR1 34.25) := by
    have := hv.c0.mono hsub; simpa using this
  have hwc : ContinuousOn w (Icc xIR1 34.25) := fun y hy =>
    (reg_cd4 h ⟨by unfold xIR1 at hy; linarith [hy.1], by linarith [hy.2]⟩).continuousAt.continuousWithinAt
  have dw : ∀ t ∈ Ioo xIR1 (34.25 : ℝ), HasDerivAt w (vOf w t) t := by
    intro t ht
    have ht' : t ∈ Ioo (-1 : ℝ) 61 := ⟨by unfold xIR1 at ht; linarith [ht.1], by linarith [ht.2]⟩
    rw [vOf_Z1 w ⟨by unfold xIR1 at ht; linarith [ht.1], by linarith [ht.2]⟩]
    exact ((reg_cd4 h ht').differentiableAt (by norm_num)).hasDerivAt
  have hH := abs_le_hardy (fun t _ => wW_pos t) continuous_wW.continuousOn hwc hvc dw hx
  -- `Φ(x) ≤ Φ(34.25) ≤ min(PHI34, PHI34_c4)`
  have hinv : IntervalIntegrable (fun t => 1 / wW t) volume xIR1 34.25 :=
    (continuousOn_const.div continuous_wW.continuousOn fun t _ => (wW_pos t).ne').intervalIntegrable_of_Icc h01
  have hPhi : hardyPhi wW xIR1 x ≤ min C.PHI34 C.PHI34_c4 := by
    have e : hardyPhi wW xIR1 34.25 = PhiH 34.25 := by
      unfold hardyPhi PhiH; simp only [one_div]
    have hm : hardyPhi wW xIR1 x ≤ hardyPhi wW xIR1 34.25 :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun t => (one_div_pos.2 (wW_pos t)).le) hinv
    rw [e] at hm
    exact le_min (hm.trans hN.PHI34) (hm.trans hN.PHI34_c4)
  -- `‖v‖_{W,[16.25,34.25]} ≤ V₀`
  have hV : wl2 wW xIR1 34.25 (vOf w) ≤ wl2 wW xIR0 xOR1 (iteratedDeriv 0 (vOf w)) := by
    rw [iteratedDeriv_zero]
    exact wl2_mono_interval (by norm_num [xIR0, xIR1]) h01 (by norm_num [xOR1]) (fun t _ => (wW_pos t).le)
      (ii_W_sq_of_continuousOn (by norm_num [xIR0, xOR1]) continuous_wW.continuousOn (by simpa using hv.c0))
  have hm := mul_le_mul (Real.sqrt_le_sqrt hPhi) hV (wl2_nonneg _ _ _ _) (Real.sqrt_nonneg _)
  linarith

end sob

/-! ### The target -/

/-- **WP-21d: `derivedSups_statement`.** -/
theorem derivedSups_statement_proof : derivedSups_statement := by
  intro S D B C w hN hreg hσ hσ'
  have hX := xChi1_ge S hσ'
  -- the `ρ`-Sobolev bound at `x ≤ 16.25`, for `w^{(j)}`, `j ≤ 2`, with a constant `K`
  have rs : ∀ {j : ℕ}, j < 3 → ∀ {K x : ℝ}, 0 ≤ x → x ≤ 16.25 → 1 ≤ K * rho x →
      |iteratedDeriv j w x| ≤ √(wl2 rho 0 S.xChi1 (iteratedDeriv j (wTilde S w))
          * (K * (C.PHX * wl2 rho 0 S.xChi1 (iteratedDeriv j (wTilde S w))
            + 2 * wl2 rho 0 S.xChi1 (iteratedDeriv (j + 1) (wTilde S w))))) := by
    intro j hj K x hx0 hx1 hK
    rw [w_eq_wt S hσ' hx1]
    exact rho_sob S hN hreg hσ hσ' hj ⟨hx0, by linarith⟩ hK
  have k12 : ∀ x ∈ Icc (0 : ℝ) 12, 1 ≤ C.K12 * rho x := fun x hx => one_le_of_inv_le (rho_pos x) (hN.K12 x hx)
  -- the three `ρ` sups on IR as `max` over `[10.25, 12]` (`K₁₂`) and `[12, 16.25]` (`K_ρ(16.25)`)
  have ir : ∀ {j : ℕ}, j < 3 → ∀ x ∈ Icc xIR0 xIR1,
      |iteratedDeriv j w x| ≤ max (√(wl2 rho 0 S.xChi1 (iteratedDeriv j (wTilde S w))
          * (C.K12 * (C.PHX * wl2 rho 0 S.xChi1 (iteratedDeriv j (wTilde S w))
            + 2 * wl2 rho 0 S.xChi1 (iteratedDeriv (j + 1) (wTilde S w))))))
        (√(wl2 rho 0 S.xChi1 (iteratedDeriv j (wTilde S w))
          * (KR16 * (C.PHX * wl2 rho 0 S.xChi1 (iteratedDeriv j (wTilde S w))
            + 2 * wl2 rho 0 S.xChi1 (iteratedDeriv (j + 1) (wTilde S w)))))) := by
    intro j hj x hx
    have h0 : 0 ≤ x := by unfold xIR0 at hx; linarith [hx.1]
    have h1 : x ≤ 16.25 := by unfold xIR1 at hx; linarith [hx.2]
    rcases le_total x 12 with hle | hge
    · exact le_max_of_le_left (rs hj h0 h1 (k12 x ⟨h0, hle⟩))
    · exact le_max_of_le_right (rs hj h0 h1 (one_le_KR16_rho h0 h1))
  have sw16 : |w xIR1| ≤ sset0 C (normsOf S w) KR16 := by
    have := rs (j := 0) (by norm_num) (K := KR16) (x := xIR1) (by norm_num [xIR1]) (by norm_num [xIR1])
      (one_le_KR16_rho (by norm_num [xIR1]) (by norm_num [xIR1]))
    have e : iteratedDeriv 0 w xIR1 = w xIR1 := by simp
    rw [e] at this
    exact this
  have s0s : ∀ x ∈ Icc xIR1 34.25, |w x| ≤ S0sV C (normsOf S w) :=
    fun x hx => (hardy_S0s S hN hreg hx).trans (add_le_add sw16 le_rfl)
  -- region sups of `|w|` on `[0, 16.25]`
  have reg : ∀ {K a b : ℝ}, 0 ≤ a → b ≤ 16.25 → (∀ x ∈ Icc a b, 1 ≤ K * rho x) →
      ∀ x ∈ Icc a b, |w x| ≤ sset0 C (normsOf S w) K := by
    intro K a b ha hb hK x hx
    have := rs (j := 0) (by norm_num) (K := K) (x := x) (ha.trans hx.1) (hx.2.trans hb) (hK x hx)
    have e : iteratedDeriv 0 w x = w x := by simp
    rw [e] at this
    exact this
  have hk : ∀ {a b K : ℝ}, (∀ x ∈ Icc a b, (rho x)⁻¹ ≤ K) → ∀ x ∈ Icc a b, 1 ≤ K * rho x :=
    fun hK x hx => one_le_of_inv_le (rho_pos x) (hK x hx)
  have e0 : ∀ x, |w x| = |iteratedDeriv 0 w x| := fun x => by simp
  have e1 : ∀ x, |deriv w x| = |iteratedDeriv 1 w x| := fun x => by simp
  have f0 : ∀ x, |vOf w x| = |iteratedDeriv 0 (vOf w) x| := fun x => by simp
  have f1 : ∀ x, |deriv (vOf w) x| = |iteratedDeriv 1 (vOf w) x| := fun x => by simp
  refine
    { S0r := fun x hx => (e0 x).le.trans (ir (j := 0) (by norm_num) x hx)
      S1r := fun x hx => (e1 x).le.trans (ir (j := 1) (by norm_num) x hx)
      S2r := fun x hx => ir (j := 2) (by norm_num) x hx
      sI1r := fun x hx => (f0 x).le.trans (W_sob S hN hreg (j := 0) (by norm_num) hx)
      sI2r := fun x hx => (f1 x).le.trans (W_sob S hN hreg (j := 1) (by norm_num) hx)
      sw16 := sw16
      S0s := s0s
      supv2 := fun x hx => W_sob S hN hreg (j := 2) (by norm_num) hx
      Sall34 := fun x hx => ?_ }
  -- `S_{all34}`: the max of the region sups
  refine le_max7 ?_
  have h0 := hx.1
  rcases le_total x 1 with a1 | a1
  · exact Or.inl (reg (by norm_num) (by norm_num) (hk hN.KREG01) x ⟨h0, a1⟩)
  rcases le_total x 2 with a2 | a2
  · exact Or.inr (Or.inl (reg (by norm_num) (by norm_num) (hk hN.KREG12) x ⟨a1, a2⟩))
  rcases le_total x 4 with a4 | a4
  · exact Or.inr (Or.inr (Or.inl (reg (by norm_num) (by norm_num) (hk hN.KREG24) x ⟨a2, a4⟩)))
  rcases le_total x 8 with a8 | a8
  · exact Or.inr (Or.inr (Or.inr (Or.inl (reg (by norm_num) (by norm_num) (hk hN.KREG48) x ⟨a4, a8⟩))))
  rcases le_total x 12 with a12 | a12
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (reg (by norm_num) (by norm_num) (hk hN.KREG812) x ⟨a8, a12⟩)))))
  rcases le_total x 16.25 with a16 | a16
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (reg (K := KR16) (a := 12) (b := 16.25) (by norm_num)
      le_rfl (fun y hy => one_le_KR16_rho (by linarith [hy.1]) hy.2) x ⟨a12, a16⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (s0s x ⟨by norm_num [xIR1]; linarith, hx.2⟩))))))

/-- info: 'CWFlow.Hairclip.EI.derivedSups_statement_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms derivedSups_statement_proof

end CWFlow.Hairclip.EI
