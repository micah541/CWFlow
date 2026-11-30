import CWFlow.Hairclip.E02S.Defs

/-!
# WP-20-S: `Num.Spectral`, the S1 spectral and projection facts as statements over functions

The coercivity / Gram certificates of the E0 and E2 blocks are not proved in Lean: each is a **numeric hypothesis**
(PLAN_CORE_v2 WP-20, "`Num.Spectral`: coercivity as statements over functions"), a field of `NumSpectral` stated for
every function of the test class `SpecClass` (`Defs.lean`). The constants are fields of `E02C` (`Const.lean`), each
with its certificate tag; the field docstrings below cite the certificate and the text line.

Fields (design record: `WP20S_REPORT.md` §DESIGN-2):

* `theta` — θ-form constrained coercivity, `step3_proof_v32.tex:130`, certificate
  `step3/certificate_step3_theta_T1.json` (`omega = 1/32`, `form_mult = 9/8`, i.e. `θ = 1/9`);
* `proj123` — `|⟨g₀, v⟩_ρ| ≤ n₃,₁₂₃ ‖v‖_ρ` on `{f₁, f₂, f₃}^⊥`, `E0_LEMMA_v4c_v44.tex:53` (i);
* `g0norm` — `‖g₀‖_ρ ≤ n₃`, `E0_LEMMA_v4c_v44.tex:54`, `:118`;
* `u3res` — the adjoint residual `u₃ = (L* − λ̃)f₃` exists with `‖u₃‖ ≤ ε₁`, `|⟨u₃, g₀⟩| ≤ X`,
  `E0_LEMMA_v4c_v44.tex:56–57` (ii), stated without `L*`: `⟨Lv, f₃⟩ = ⟨v, u₃⟩ + λ̃⟨v, f₃⟩` on the test class;
* `nf12` — `‖y₁f₁ + y₂f₂‖_ρ ≤ N_{F12}|y|` (Gram of `f₁, f₂`), `E0_LEMMA_v4c_v44.tex:118`;
* `q2lead` — the E2 lead form: on `{f₁, f₂}^⊥`, with `(y₁, y₂)` solving the 2×2 lead system
  `Σ_k y_k⟨f_k, f_j⟩ = ⟨Lv, f_j⟩` (`j = 1, 2`), `−y₁⟨f₁, D_ρv⟩ − y₂⟨f₂, D_ρv⟩ ≤ Q₂‖v‖²` with `Q₂ ≤ 43.3271`,
  `E0_LEMMA_v4c_v44.tex:115–116`, `E2_AUDIT.md` §1 T5a, certificate `agent_mod/mod_forms.json` `L2max_upper`;
* `lamt` — `D.lamt` is the certificate double `−0.2561532224577463` (S2, review F-3).

S2 (review F-4): level-2 Gårding and the `D_q` bound are no longer hypotheses here: they are theorems from pointwise
fields (`Gard.lean`: `NumGard`, `garding2_statement`, `drho_statement`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

/-- `‖v‖_ρ` (half line). -/
def nrm (S : Shrinker) (v : ℝ → ℝ) : ℝ := Real.sqrt (normRhoSq S v)

/-- **`Num.Spectral`**: the spectral and projection certificates of the E0/E2 blocks, as statements over the test
class. Numeric hypotheses (not proved in Lean); constants in `C : E02C`. -/
structure NumSpectral (S : Shrinker) (D : SlowData) (C : E02C) : Prop where
  /-- θ-form coercivity (`step3_proof_v32.tex:130`; `certificate_step3_theta_T1.json`):
  `⟨Lv, v⟩_ρ + θ‖v″‖²_ρ ≤ −ω‖v‖²_ρ` on even `v ⊥ f₁, f₂, f₃`, `θ = 1 − 1/thFM`, `ω = thOmega`. -/
  theta : ∀ v, SpecClass S v → Perp123 S D v →
    ipRho S (LAt S v) v + (1 - 1 / C.thFM) * normRhoSq S (iteratedDeriv 2 v) ≤ -(C.thOmega * normRhoSq S v)
  /-- projection (E0 lemma (i); `e0v4b_constants.json` `N3P`). -/
  proj123 : ∀ v, SpecClass S v → Perp123 S D v → |ipRho S (g0 S D) v| ≤ C.N3P * nrm S v
  /-- `‖χψ̂₃‖_ρ ≤ n₃` (E0 lemma (i), E2 couplings; `e2v4b_constants.json` `N3E2`). -/
  g0norm : nrm S (g0 S D) ≤ C.N3E2
  /-- the adjoint residual of `f₃` (E0 lemma (ii); `e0_lemma_consts.json` `beta_lead_split/eps1`, `Pi3/X_direct_cert`). -/
  u3res : ∃ u3 : ℝ → ℝ,
    (∀ v, SpecClass S v → ipRho S (LAt S v) D.f3 = ipRho S v u3 + D.lamt * ipRho S v D.f3) ∧
      nrm S u3 ≤ C.EPS1 ∧ |ipRho S u3 (g0 S D)| ≤ C.XU3
  /-- Gram of `f₁, f₂` (`e2v4b_constants.json` `NF12`). -/
  nf12 : ∀ y1 y2 : ℝ, nrm S (fun x => y1 * f1 S x + y2 * f2 S x) ≤ C.NF12 * Real.sqrt (y1 ^ 2 + y2 ^ 2)
  /-- the E2 lead quadratic form (`mod_forms.json` `L2max_upper = 43.3271 ≤ MODE2`). -/
  q2lead : ∀ v, SpecClass S v → ipRho S v (f1 S) = 0 → ipRho S v (f2 S) = 0 →
    ∀ y1 y2 : ℝ,
      y1 * ipRho S (f1 S) (f1 S) + y2 * ipRho S (f2 S) (f1 S) = ipRho S (LAt S v) (f1 S) →
      y1 * ipRho S (f1 S) (f2 S) + y2 * ipRho S (f2 S) (f2 S) = ipRho S (LAt S v) (f2 S) →
        -(y1 * ipRho S (f1 S) (Drho v)) - y2 * ipRho S (f2 S) (Drho v) ≤ C.MODE2 * normRhoSq S v
  /-- **`λ̃` is the certificate double** (review F-3): the certificates of `f₃`, `u₃`, `ε₁`, `X` are built for
  `λ̃ = −0.2561532224577463` (`e2_consts.json` `a_LAMT`). The verifier's `LAMT = −0.2561532` is less negative by
  `2.2458·10⁻⁸`; consumers of `α_τ = λ̃α + β` use `D.lamt ≤ −0.2561532` (the safe direction, `a_LAMT.direction`). -/
  lamt : D.lamt = -C.LAMTabs

end CWFlow.Hairclip.E02S
