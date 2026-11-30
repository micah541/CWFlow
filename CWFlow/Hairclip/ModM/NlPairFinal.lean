import CWFlow.Hairclip.ModM.NlPairQRC
import CWFlow.Hairclip.ModM.NlPairNum0

/-!
# Unit M6: `NlPair` from the certified bounds `NumNl₀`, the structural `F3Reg`, `NumE0T`, and the two open
qualitative obligations `NumNlInt` (R-3) and `NlIBP` (M6b)

Records: `writeup/lean_wp/UNITM_M6/`. `QRAlg` is no longer a hypothesis (`qrAlg_hair`, M6c closed). The two remaining
hypotheses are qualitative (integrability; the integration by parts), see `LOG.md` successor plan.
-/

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.E02S

/-- **`NlPair`** from `NumNl₀ + NumNlInt + NlIBP` and `F3Reg + NumE0T + tip box` (and `0 ≤ mI2`). -/
theorem nlPair_of {S : Shrinker} {D : SlowData} {C : ModC} {C2 : E02C} {B Bf : Finset ℝ}
    (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hm2 : 0 ≤ C.mI2) (h0 : NumNl0 S D C)
    (hi : NumNlInt S D) (hI : NlIBP S D B) (hf : F3Reg D Bf) (hT : NumE0T S D C2)
    (hag : 6 * (1 - C2.AG_MIN) < 1) : NlPair S D C B :=
  nlPair_reduction S D C B hlo hhi hm2 (numNl_of S D hlo hhi h0 hi) hI (qrAlg_hair hlo hhi hf hT hag)

/-- At `modC`/`e02C` the two arithmetic side conditions hold. **Conditional** on the hypotheses `NumNlInt` and
`NlIBP` (review RM3 F-5); the unconditional form is `nlPair_of_modC3` (`NlPairGam.lean`). -/
theorem nlPair_of_modC {S : Shrinker} {D : SlowData} {B Bf : Finset ℝ}
    (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (h0 : NumNl0 S D modC)
    (hi : NumNlInt S D) (hI : NlIBP S D B) (hf : F3Reg D Bf) (hT : NumE0T S D e02C) : NlPair S D modC B :=
  nlPair_of hlo hhi (by norm_num [modC]) h0 hi hI hf hT six_ag_lt

/-- info: 'CWFlow.Hairclip.ModM.nlPair_of_modC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nlPair_of_modC

end CWFlow.Hairclip.ModM
