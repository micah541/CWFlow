import CWFlow.Hairclip.EIS.Hyp
import CWFlow.Hairclip.EIS.NumT

/-!
# WP-21-S, RC1 fix E-2: `|k u| < 1` is derived, not assumed

`writeup/lean_wp/RC1/REVIEW_RC1.md` §2.2 point 4a, §2.3 E-2. With the table fields `IR_kU`, `ZA_kU`, `ZB_kU` of
`NumEIT` (stage C2, `c2_t3d.py`: sup of `|k (u₀ + ω₀)|` over zone × box) and `EIArith` (`IR_kU, ZA_kU, ZB_kU < 1`),
the boxes (B-a)–(B-d) of `EIBox` give `KUBox`; so `KUBox` was dropped from the hypotheses of the `E_I` statements.
The same fields at `ω₀ = 0` give `1 − ku₀ ≠ 0` on `[10.25, 60]` (`kuZero_of`).

`eiArith_eiC`: the closed arithmetic `EIArith eiC` (kind a), so the hair-clip instance `EI_hair_statement` needs no
arithmetic hypothesis; in particular the RC1 E-1 signs `0 ≤ hA0, …, HEA1` hold at `eiC`.
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.EIS

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp

lemma atKU_eq (S : Shrinker) (D : SlowData) (α x ω0 : ℝ) :
    atKU S D α x ω0 = |S.k x * (u0 D α x + ω0)| := by
  simp [atKU, u0d]

/-- The `kU` fields with their zone boxes: `|k (u₀ + ω₀)| < 1` at every point of `[10.25, 60]` and every `ω₀` of
the zone box (`|ω₀| ≤ 10⁻³` on IR, `0.02` before 26, `½` from 26), for `|α| ≤ 2.5·10⁻⁴`. -/
lemma ku_lt_one {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} (hT : NumEIT S D B C) (hA : EIArith C)
    {α x ω0 : ℝ} (hα : |α| ≤ 2.5e-4) (hx : x ∈ Icc xIR0 xOR1)
    (hω : (x ≤ xIR1 → |ω0| ≤ 1e-3) ∧ (xIR1 ≤ x → |ω0| ≤ (if x < 26 then 0.02 else 0.5))) :
    |S.k x * (u0 D α x + ω0)| < 1 := by
  obtain ⟨-, h1, -, h4, h5, -⟩ := hA
  rw [← atKU_eq]
  by_cases hIR : x ≤ xIR1
  · have hb : BoxIR α ω0 0 := ⟨hα, hω.1 hIR, by norm_num⟩
    exact lt_of_le_of_lt (hT.IR_kU x ⟨hx.1, hIR⟩ α ω0 0 hb) h1
  · have hIR' : xIR1 ≤ x := le_of_lt (not_le.mp hIR)
    have hb : BoxF x α ω0 0 := ⟨hα, hω.2 hIR', by norm_num⟩
    by_cases hZA : x ≤ 34.25
    · exact lt_of_le_of_lt (hT.ZA_kU x ⟨hIR', hZA⟩ α ω0 0 hb) h4
    · exact lt_of_le_of_lt (hT.ZB_kU x ⟨le_of_lt (not_le.mp hZA), hx.2⟩ α ω0 0 hb) h5

/-- **RC1 E-2: `KUBox` follows from the fields and (B-a)–(B-d).** -/
theorem kuBox_of {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ}
    (hT : NumEIT S D B C) (hA : EIArith C) (hB : EIBox S α w) : KUBox S D α w := by
  intro x hx
  have hF : xIR1 ≤ x → |w x| ≤ (if x < 26 then 0.02 else 0.5) := by
    intro h
    by_cases h26 : x < 26
    · rw [if_pos h26]
      exact hB.Bd.1 x ⟨h, le_of_lt h26⟩
    · rw [if_neg h26]
      exact le_of_le_of_eq (hB.Bd.2 x ⟨not_lt.mp h26, hx.2⟩) (by norm_num)
  have h := ku_lt_one (ω0 := w x) hT hA hB.Ba hx ⟨fun h => (hB.Bb x ⟨hx.1, h⟩).1, hF⟩
  simpa [uOf] using h

/-- **RC1 E-2: `1 − k u₀ ≠ 0` on `[10.25, 60]`** (the denominators of `E_A`, `E_B`, `A₁(u₀)`, `B₁(u₀)`). -/
theorem kuZero_of {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α x : ℝ}
    (hT : NumEIT S D B C) (hA : EIArith C) (hα : |α| ≤ 2.5e-4) (hx : x ∈ Icc xIR0 xOR1) :
    1 - S.k x * u0 D α x ≠ 0 := by
  have h := ku_lt_one (ω0 := 0) hT hA hα hx ⟨fun _ => by norm_num, fun _ => by split_ifs <;> norm_num⟩
  rw [add_zero] at h
  intro h0
  have : S.k x * u0 D α x = 1 := by linarith
  rw [this] at h
  norm_num at h

/-- **The closed arithmetic at the verifier's constants** (kind a): `EIArith eiC`, including the RC1 additions
`ZA_kU, ZB_kU < 1` (E-2) and `0 ≤ hA0, HA0, hB0, HB0, hEA1, HEA1` (E-1). -/
theorem eiArith_eiC : EIArith eiC := by
  unfold EIArith
  norm_num [eiC]

#print axioms kuBox_of
#print axioms kuZero_of
#print axioms eiArith_eiC

end CWFlow.Hairclip.EIS
