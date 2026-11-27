import CWFlow.Hairclip.K6.HairDefs

/-!
# K6: numerical hypotheses of the level-0 pieces `T₁`, `T₂`, `T₃` and of Lemma D level 0

Same conventions as `Hairclip/Numerics.lean` (PLAN §4): one field, one inequality, one certificate; docstring tag
`@cert <file under /home/claude> key=<json key> value=<certified value> kind=<a|b|c|d>`. Every field here is a bound on
an explicit Lean expression in `Shrinker` data and the explicit weight/cutoff of WP-8 (kind c), or, for Lemma D, on a
named constant of the (A) chain. Closed arithmetic (kind a) is proved by `norm_num` below, not assumed.
The decimal in each field is the outward-rounded `value` of `step3nl_v4c/v4cert/out/constants_v4.json`
(sha256 `590102ee…`), which is what the verifier `fin13v4c` reads; the raw certificate is cited too.
Not added to `Numerics.lean` (task rule); a later merge moves these into `Num.EI`, `Num.SA`.
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.K6.NumK6

open CWFlow.Hairclip.Step3

/-- `T₁` (`ei_lemma_v4c_v44.tex:129`): the Gårding function is at least `MU1` on `[10.25, 60]`. -/
structure Garding (S : Shrinker) : Prop where
  /-- `μ₁(x) ≥ MU1` for `x ∈ [10.25, 60]`.
  @cert s1spec/step3nl_v4c/agent_int/v2/v2_T4_P2_0.25.json key=sup[region]["-mu1"] (min over the 5 regions of minus the value; binding region [10.25,16.25]: -0.15552264661840653) value=0.15552264661840653 kind=c ; verifier copy s1spec/step3nl_v4c/v4cert/out/constants_v4.json key=constants.MU1 value=0.1555226466184065 dir=down -/
  MU1 : ∀ x ∈ Icc xIR0 xOR1, (0.1555226466184065 : ℝ) ≤ mu1Hair S x

/-- Weight sups on `[10.25, 60]` (`EI_SPEC.md` §3; `v4cert/c1_cut_sups.py:80–86`). -/
structure WeightSups : Prop where
  /-- `ψ′ ≤ PSI1` on `[10.25, 60]` (`PSI1 = sup ψ′`; `ψ′ ≥ 0` is `dpsi_nonneg`).
  @cert s1spec/step3nl_v4/v4cert/out/c1_cut_sups.json key=weight/PSI1 value=1.304871325847093 kind=c ; constants_v4.json key=constants.PSI1 value=1.3048713258470932 dir=up -/
  PSI1 : ∀ x ∈ Icc xIR0 xOR1, dpsi x ≤ 1.3048713258470932
  /-- `|ψ′² − ψ″| ≤ PSI2` on `[10.25, 60]`.
  @cert s1spec/step3nl_v4/v4cert/out/c1_cut_sups.json key=weight/PSI2 value=1.6954376780660843 kind=c ; constants_v4.json key=constants.PSI2 value=1.6954376780660845 dir=up -/
  PSI2 : ∀ x ∈ Icc xIR0 xOR1, |dpsi x ^ 2 - psiP2 x| ≤ 1.6954376780660845

/-- `T₂` on IR (`ei_lemma_v4c_v44.tex:130`; `a_f = sup_IR (A_z W⁻¹ · W/ρ)₊`, `run_coup.py:65–66`, i.e. `A_z ≤ a_f ρ`). -/
structure T2IR (S : Shrinker) : Prop where
  /-- `A_z ≤ a_f ρ` on IR.
  @cert s1spec/step3nl_v4/agent_coup/coupling_constants.json key=P/2/rigorous/a_f value=0.06955503763448806 kind=c ; constants_v4.json key=constants.AF value=0.06955503763448807 dir=up -/
  AF : ∀ x ∈ Icc xIR0 xIR1, AzHair S x ≤ 0.06955503763448807 * rho x
  /-- `B_z ≤ b_f ρ` on IR.
  @cert s1spec/step3nl_v4/agent_coup/coupling_constants.json key=P/2/rigorous/b_f value=0.03935891543587018 kind=c ; constants_v4.json key=constants.BF value=0.03935891543587019 dir=up -/
  BF : ∀ x ∈ Icc xIR0 xIR1, BzHair x ≤ 0.03935891543587019 * rho x

/-- **Lemma D at `k = 0`: the certified constants** (`lemmaU_v44.tex:173–197`, "Inputs"; `lemmaS_A_v44.tex:316–330`).
The constants are the ones (D1)–(D3) are stated with; each field is the certified bound of the (A) chain v37.
`A` = `writeup/lemmaU/bulk/fix13_v37chain/t2_A/out/A_interface.json` (sha256 `c48791b2…`), `U` =
`…/t4_cert/out/U_cert_v36_pass2.json` (sha256 `645b3a80…`). -/
structure LemmaD0 (Eh Dsrc F2 gp coup oh Ds : ℝ) : Prop where
  /-- `Ê₀` (D3), the energy bound at the supersolution.
  @cert writeup/lemmaU/bulk/fix13_v37chain/t4_cert/out/U_cert_v36_pass2.json key=supersolution.EA[0] value=1.2003045211715114232e-6 (± 3.03e-27) kind=c -/
  Eh_le : Eh ≤ 1.2003045211715115e-6
  /-- `D₀^src` (D2), the window constant (`D₀^c ≤ D₀^src`).
  @cert writeup/lemmaU/bulk/fix13_v37chain/t2_A/out/A_interface.json key=res.tight.Dsrc[0] value=1.80864916425478e-7 (± 3.89e-22) kind=c -/
  Dsrc_le : Dsrc ≤ 1.808649164254785e-7
  /-- `F₀²` (D1), forcing.
  @cert writeup/lemmaU/bulk/fix13_v37chain/t2_A/out/A_interface.json key=res.tight.F2[0] value=3.59312391541699e-13 (± 2.61e-28) kind=c -/
  F2_le : F2 ≤ 3.593123915417e-13
  F2_nonneg : 0 ≤ F2
  /-- `γ′₀` (D1), lower bound.
  @cert writeup/lemmaU/bulk/fix13_v37chain/t2_A/out/A_interface.json key=res.tight.gp[0] value=0.242926424882122 (± 2.13e-16, bound lo) kind=c -/
  gp_ge : (0.242926424882121 : ℝ) ≤ gp
  /-- `coup₀ = 0` (no lower level; `lemmaS_A_v44.tex`, `coup_j = Σ_{k<j}`); the chain stores `≤ 1e-323`.
  @cert writeup/lemmaU/bulk/fix13_v37chain/t2_A/out/A_interface.json key=res.tight.coup[0] value=1e-323 kind=c -/
  coup_le : coup ≤ 1e-20
  coup_nonneg : 0 ≤ coup
  /-- `oh₀ = Σ_i κᵒ_{0i} N̄_i²` at the supersolution (`κᵒ` = `res.tight.kappa_o[0]`, `N̄²` = `U` `supersolution.N2`):
  `5.84251055786476e-9·0.071470377045385745542 + 1.70282351482778e-9·0.33010950945996508613
   + κᵒ₀₂·5.0425572628186599205 ≤ 9.797e-10` with `κᵒ₀₂·N̄₂² ≤ 9.89e-324·5.05 ≤ 10⁻²⁰` (the last term, and `coup₀ ≤ 1e-323`, are bounded by `10⁻²⁰`) (the bound is closed arithmetic over the certified factors,
  `oh0_const` below).
  @cert writeup/lemmaU/bulk/fix13_v37chain/t2_A/out/A_interface.json key=res.tight.kappa_o[0] ; U_cert_v36_pass2.json key=supersolution.N2 kind=c -/
  oh_le : oh ≤ 5.84251055786477e-9 * 0.071470377045385746 + 1.70282351482779e-9 * 0.33010950945996509
    + 1e-20
  /-- `D₀^s` (D2), the window slope.
  @cert writeup/lemmaU/bulk/fix13_v37chain/t2_A/out/A_interface.json key=res.tight.B0.D_window_slope[0] value=8.73827264919033e-10 (± 4.64e-25) kind=c -/
  Ds_le : Ds ≤ 8.738272649190335e-10

/-! ### Closed arithmetic (kind a) -/

/-- `2·PSI1` as coded (`constants_v4.json` `two_PSI1 = 2.6097426516941864`) covers `2·PSI1`. -/
theorem two_PSI1_const : 2 * (1.3048713258470932 : ℝ) ≤ 2.6097426516941864 := by norm_num

/-- `a_c = (1 + 0.11²)^{−2} ≥ amin_c = 0.976232249400863` (`lemmaU_v44.tex:174`;
`A_interface.json` `res.tight.amin_c` `[0.976232249400864 ± 3.04e-16]`). -/
theorem ac_const : (0.976232249400863 : ℝ) ≤ ((1 + 0.11 ^ 2) ^ 2)⁻¹ := by norm_num

/-- The bound for `oh₀` is below `9.797e-10`. -/
theorem oh0_const : (5.84251055786477e-9 : ℝ) * 0.071470377045385746 + 1.70282351482779e-9 * 0.33010950945996509
    + 1e-20 ≤ 9.797e-10 := by norm_num

end CWFlow.Hairclip.K6.NumK6
