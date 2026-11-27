import CWFlow.Hairclip.K6.EIStatement

/-!
# K6: proof of `T2_identity_statement` (`ei_lemma_v4c_v44.tex:130`, item (ii), IR, level 0: the identity)

`−⟨ζg, [L₁, ζ]g⟩_W = ∫ (A_z g² + B_z g′²)` (`step3nl_v4c/agent_coup/verify_identity.py`) by the flux
`R = 4G₁gg″ − 4G₁′gg′ + 2G₁″g² − 2G₁g′² + 6G₂gg′ − 3G₂′g² + (2G₃ + K)g²` (sympy: `K6/tools/flux_check.py`,
"T2 flux residual: 0"); `R` vanishes where `ζ′ = ζ″ = ζ‴ = 0` (and hence `G₁′ = G₁″ = G₂′ = 0`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.K6

theorem t2_identity : T2_identity_statement := by
  intro a b W z z1 z2 z3 z4 k cc G1 G1' G1'' G1''' G2 G2' G2'' G3 G3' K K' g0 g1 g2 g3 hab hG1 hG2 hG3 hK
    j1 j1' j1'' j2 j2' j3 jK cW cz cz1 cz2 cz3 cz4 ck ccc hg hz1a hz2a hz3a hz1b hz2b hz3b
    h1'a h1''a h2'a h1'b h1''b h2'b
  have cG1 := j1.c; have cG1' := j1.c'; have cG1'' := j1'.c'; have cG1''' := j1''.c'
  have cG2 := j2.c; have cG2' := j2.c'; have cG2'' := j2'.c'; have cG3 := j3.c; have cG3' := j3.c'
  have cK := jK.c; have cK' := jK.c'
  have c0 := hg.c0; have c1 := hg.c1; have c2 := hg.c2; have c3 := hg.c3
  have hRa : G1 a = 0 ∧ G2 a = 0 ∧ G3 a = 0 ∧ K a = 0 := by
    simp [hG1, hG2, hG3, hK, hz1a, hz2a, hz3a]
  have hRb : G1 b = 0 ∧ G2 b = 0 ∧ G3 b = 0 ∧ K b = 0 := by
    simp [hG1, hG2, hG3, hK, hz1b, hz2b, hz3b]
  rw [← intervalIntegral.integral_neg]
  refine integral_eq_of_flux hab ∅
    (R := fun x => 4 * G1 x * (g0 x * g2 x) - 4 * G1' x * (g0 x * g1 x) + 2 * G1'' x * (g0 x * g0 x)
      - 2 * G1 x * (g1 x * g1 x) + 6 * G2 x * (g0 x * g1 x) - 3 * G2' x * (g0 x * g0 x)
      + (2 * G3 x + K x) * (g0 x * g0 x))
    (by fun_prop) (by simp [hRa.1, hRa.2.1, hRa.2.2.1, hRa.2.2.2, h1'a, h1''a, h2'a])
    (by simp [hRb.1, hRb.2.1, hRb.2.2.1, hRb.2.2.2, h1'b, h1''b, h2'b]) ?_ ?_ ?_
  · intro x hx _
    have d0 := hg.d0 x hx; have d1 := hg.d1 x hx; have d2 := hg.d2 x hx
    have e1 := j1.d x hx; have e1' := j1'.d x hx; have e1'' := j1''.d x hx
    have e2 := j2.d x hx; have e2' := j2'.d x hx; have e3 := j3.d x hx; have eK := jK.d x hx
    have h := (((((((e1.const_mul 4).mul (d0.mul d2)).sub ((e1'.const_mul 4).mul (d0.mul d1))).add
      ((e1''.const_mul 2).mul (d0.mul d0))).sub ((e1.const_mul 2).mul (d1.mul d1))).add
      ((e2.const_mul 6).mul (d0.mul d1))).sub ((e2'.const_mul 3).mul (d0.mul d0))).add
      (((e3.const_mul 2).add eK).mul (d0.mul d0))
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply, hG1, hG2, hG3, hK, commL1,
      AzForm, BzForm]
    ring
  · exact (ContinuousOn.intervalIntegrable_of_Icc hab (by simp only [commL1]; fun_prop)).neg
  · exact ContinuousOn.intervalIntegrable_of_Icc hab (by simp only [AzForm, BzForm]; fun_prop)

/-- info: 'CWFlow.Hairclip.K6.t2_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t2_identity

end CWFlow.Hairclip.K6
