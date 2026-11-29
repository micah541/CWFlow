import CWFlow.Hairclip.Cells.Reflected
import CWFlow.Hairclip.Cells.Compare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# WP-22: proof of `march_step_statement` (one march step, first touch)

Continuous induction (`IsClosed.Icc_subset_of_forall_mem_nhdsWithin`) on `S = {Y ≤ B ∧ g ≤ A}`,
`B = L₀e^{2r′(t−t₀)}`, `A = c + (a₀ − c)e^{−|λ̃|(t−t₀)}`. At `x ∈ S`:

* `α`: where `g > A`, `(g − A)′ ≤ −|λ̃|(g − A) + β(g, Λ) − |λ̃|c < 0` because `β(g, Λ) < bb ≤ |λ̃|c` near `x`
  (continuity of `β`, `β(g(x), Λ(x)) ≤ β(au, hi) < bb`) — `nonpos_of_pos_deriv_neg`;
* `Y`: on a short interval `[x, x + ε]` (`2|U|ε < 1`) take the maximum `M = G(t*)` of `G = Y − B`; if `M > 0`, from the
  last zero `s′` of `G` before `t*` the cell certificate gives `G(t*) − G(s′) ≤ 2(t* − s′)(|U|M − c₀)`,
  `c₀ = (r′ − U)lo − max(U, 0)·2C′ > 0` ((C3)), a contradiction.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Cells

theorem march_step : march_step_statement := by
  intro totS F0 twoC ac c t₀ D rp au bb cc L0 a0 Λ Y g x hnn hcell hD htwoC hL hUrp hC3 ha0 hau haup hβbb
    hbbc hΛc hYc hgc hpt hGi hYinc hαd hY0 hg0
  obtain ⟨hlam, -⟩ := ac.nonnegB_spec hnn
  set lam : ℝ := (ac.lamtAbs : ℝ) with hlamdef
  set U : ℝ := (c.U : ℝ) with hUdef
  set lo : ℝ := (c.lo : ℝ) with hlodef
  set hi : ℝ := (c.hi : ℝ) with hhidef
  set aup : ℝ := (c.aup : ℝ) with haupdef
  set b := t₀ + D with hbdef
  have htb : t₀ ≤ b := by linarith
  clear_value lam U lo hi aup b
  -- constants
  have hmaxU : 0 ≤ max U 0 * twoC := mul_nonneg (le_max_right _ _) htwoC
  have hlo : 0 < lo := by
    have : 0 < (rp - U) * lo := lt_of_le_of_lt hmaxU hC3
    exact pos_of_mul_pos_right this (by linarith)
  have hc0 : 0 < (rp - U) * lo - max U 0 * twoC := by linarith
  have hhi : lo < hi := by
    have := hL t₀ ⟨le_rfl, htb⟩
    linarith
  have hau0 : 0 ≤ au := le_trans ha0 ((le_max_left _ _).trans hau)
  have hβau0 : 0 ≤ ac.beta au hi := ac.beta_nonneg hnn hau0 (by linarith)
  have hcc : 0 < cc := by
    have : 0 < lam * cc := by linarith
    exact pos_of_mul_pos_right this hlam.le
  -- barrier functions (opaque, with defining equations)
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ → ℝ, B = fun t => L0 * Real.exp (2 * rp * (t - t₀)) := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ → ℝ, A = fun t => cc + (a0 - cc) * Real.exp (-lam * (t - t₀)) := ⟨_, rfl⟩
  have hB' : ∀ t, HasDerivAt B (2 * rp * B t) t := by
    intro t
    have h1 : HasDerivAt (fun t => 2 * rp * (t - t₀)) (2 * rp) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (2 * rp)
    have h2 := HasDerivAt.const_mul L0 (HasDerivAt.exp h1)
    subst hBdef
    exact h2.congr_deriv (by ring)
  have hA' : ∀ t, HasDerivAt A (-lam * (A t - cc)) t := by
    intro t
    have h1 : HasDerivAt (fun t => -lam * (t - t₀)) (-lam) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-lam)
    have h2 := HasDerivAt.const_add cc (HasDerivAt.const_mul (a0 - cc) (HasDerivAt.exp h1))
    subst hAdef
    exact h2.congr_deriv (by ring)
  have hBc : Continuous B := by subst hBdef; fun_prop
  have hAc : Continuous A := by subst hAdef; fun_prop
  have hBy : ∀ t, B t = L0 * Real.exp (2 * rp * (t - t₀)) := fun t => by rw [hBdef]
  have hA_le : ∀ t, t₀ ≤ t → A t ≤ max a0 cc := by
    intro t ht
    have he : Real.exp (-lam * (t - t₀)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have he0 : 0 < Real.exp (-lam * (t - t₀)) := Real.exp_pos _
    subst hAdef
    rcases le_total cc a0 with h | h
    · have : (a0 - cc) * Real.exp (-lam * (t - t₀)) ≤ a0 - cc := by nlinarith
      linarith [le_max_left a0 cc]
    · have : (a0 - cc) * Real.exp (-lam * (t - t₀)) ≤ 0 := by nlinarith
      linarith [le_max_right a0 cc]
  have hA_nn : ∀ t, t₀ ≤ t → 0 ≤ A t := by
    intro t ht
    have he : Real.exp (-lam * (t - t₀)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have he0 : 0 < Real.exp (-lam * (t - t₀)) := Real.exp_pos _
    subst hAdef
    nlinarith
  -- the induction set
  obtain ⟨S, hSdef⟩ : ∃ S : Set ℝ, S = {t | Y t ≤ B t ∧ g t ≤ A t} := ⟨_, rfl⟩
  have hK : IsClosed {q : ℝ × ℝ | q.1 ≤ 0 ∧ q.2 ≤ 0} :=
    (isClosed_le continuous_fst continuous_const).inter (isClosed_le continuous_snd continuous_const)
  have hSc : IsClosed (S ∩ Icc t₀ b) := by
    have hcont : ContinuousOn (fun t => (Y t - B t, g t - A t)) (Icc t₀ b) :=
      (hYc.sub hBc.continuousOn).prodMk (hgc.sub hAc.continuousOn)
    have := hcont.preimage_isClosed_of_isClosed isClosed_Icc hK
    convert this using 1
    ext t
    simp only [hSdef, mem_inter_iff, mem_ofPred_eq, mem_preimage, sub_nonpos]
    tauto
  have hS0 : t₀ ∈ S := by
    rw [hSdef]
    refine ⟨?_, ?_⟩
    · rw [hBdef]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; exact hY0
    · rw [hAdef]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; linarith
  have hβc : ContinuousOn (fun u => ac.beta (g u) (Λ u)) (Icc t₀ b) :=
    ac.beta_continuous.comp_continuousOn (hgc.prodMk hΛc)
  -- the local step
  have hloc : ∀ y ∈ S ∩ Ico t₀ b, S ∈ 𝓝[>] y := by
    rintro y ⟨hyS, hy⟩
    rw [hSdef] at hyS
    obtain ⟨hYy, hgy⟩ := hyS
    have hyI : y ∈ Icc t₀ b := Ico_subset_Icc_self hy
    obtain ⟨hYΛ, hΛY, hlyap, hxnn, hg0y⟩ := hpt y hyI
    have hΛy0 : 0 ≤ Λ y := hlyap ▸ lyap_nonneg
    have hΛyhi : Λ y < hi := by have := (hL y hyI).2; rw [← hBy] at this; linarith
    have hgyau : g y ≤ au := hgy.trans ((hA_le y hy.1).trans hau)
    have hβy : ac.beta (g y) (Λ y) < bb :=
      lt_of_le_of_lt (ac.beta_mono hnn hg0y hgyau hΛy0 hΛyhi.le) hβbb
    have hev : ∀ᶠ u in 𝓝[Icc t₀ b] y, ac.beta (g u) (Λ u) < bb ∧ Λ u < hi :=
      ((hβc y hyI).eventually_lt continuousWithinAt_const hβy).and
        ((hΛc y hyI).eventually_lt continuousWithinAt_const hΛyhi)
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set ε : ℝ := min (min (δ / 2) (b - y)) (1 / (4 * |U| + 4)) with hεdef
    have hε : 0 < ε := lt_min (lt_min (by linarith) (by linarith [hy.2])) (by positivity)
    have hεb : y + ε ≤ b := by have := min_le_right (δ / 2) (b - y); have := min_le_left (min (δ / 2) (b - y)) (1 / (4 * |U| + 4)); linarith
    have hεδ : ε < δ := by have := min_le_left (δ / 2) (b - y); have := min_le_left (min (δ / 2) (b - y)) (1 / (4 * |U| + 4)); linarith
    have hεU : 2 * |U| * ε < 1 := by
      have h1 : ε ≤ 1 / (4 * |U| + 4) := min_le_right _ _
      have h2 : 0 ≤ |U| := abs_nonneg _
      have h3 : ε * (4 * |U| + 4) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h1
      have h4 : 0 ≤ |U| * ε := mul_nonneg h2 hε.le
      linarith
    clear_value ε
    have hsub : Icc y (y + ε) ⊆ Icc t₀ b := Icc_subset_Icc hy.1 hεb
    have hnear : ∀ u ∈ Icc y (y + ε), ac.beta (g u) (Λ u) < bb ∧ Λ u < hi := by
      intro u hu
      refine hδs ⟨?_, hsub hu⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
      linarith [hu.2]
    -- (α) part
    have hα : ∀ u ∈ Icc y (y + ε), g u ≤ A u := by
      have hh := nonpos_of_pos_deriv_neg (h := fun u => g u - A u) (a := y) (b := y + ε)
        ((hgc.mono hsub).sub hAc.continuousOn) (by show g y - A y ≤ 0; linarith) (by
          intro u hu hpos
          change 0 < g u - A u at hpos
          have huI : u ∈ Ico t₀ b := ⟨hy.1.trans hu.1, hu.2.trans_le hεb⟩
          have hgpos : 0 < g u := lt_of_le_of_lt (hA_nn u huI.1) (by linarith)
          obtain ⟨d, hd, hdle⟩ := hαd u huI hgpos
          refine ⟨d - -lam * (A u - cc), ?_, hd.sub (hA' u).hasDerivWithinAt⟩
          have hβu := (hnear u (Ico_subset_Icc_self hu)).1
          have hprod : 0 < lam * (g u - A u) := mul_pos hlam hpos
          linarith)
      intro u hu; have := hh u hu; change g u - A u ≤ 0 at this; linarith
    -- (Y) part
    have hY : ∀ u ∈ Icc y (y + ε), Y u ≤ B u := by
      by_contra hneg
      push Not at hneg
      obtain ⟨u₀, hu₀, hu₀Y⟩ := hneg
      have hGc : ContinuousOn (fun u => Y u - B u) (Icc y (y + ε)) := (hYc.mono hsub).sub hBc.continuousOn
      obtain ⟨ts, hts, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y, ⟨le_rfl, by linarith⟩⟩ hGc
      set M := Y ts - B ts with hMdef
      clear_value M
      have hMpos : 0 < M := by have := hmax hu₀; simp only [mem_ofPred_eq] at this; linarith
      set T : Set ℝ := Icc y ts ∩ (fun u => Y u - B u) ⁻¹' Iic 0 with hT
      have hTc : IsClosed T := (hGc.mono (Icc_subset_Icc le_rfl hts.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
      have hTne : T.Nonempty := ⟨y, ⟨le_rfl, hts.1⟩, by simp only [mem_preimage, mem_Iic]; linarith⟩
      have hTb : BddAbove T := ⟨ts, fun u hu => hu.1.2⟩
      set s' := sSup T with hs'def
      clear_value s'
      have hs'T : s' ∈ T := by rw [hs'def]; exact hTc.csSup_mem hTne hTb
      have hGs' : Y s' - B s' ≤ 0 := hs'T.2
      have hs'ts : s' < ts := lt_of_le_of_ne hs'T.1.2 (fun he => by rw [he] at hGs'; linarith)
      have hs'I : s' ∈ Icc y (y + ε) := ⟨hs'T.1.1, hs'T.1.2.trans hts.2⟩
      have hgt : ∀ u ∈ Ioo s' ts, 0 < Y u - B u := by
        intro u hu
        by_contra hle; push Not at hle
        have : u ≤ s' := by rw [hs'def]; exact le_csSup hTb ⟨⟨hs'T.1.1.trans hu.1.le, hu.2.le⟩, hle⟩
        linarith [hu.1]
      -- pointwise bound on `(s', ts)`
      set c0 : ℝ := (rp - U) * lo - max U 0 * twoC with hc0def
      clear_value c0
      have hpw : ∀ u ∈ Ioo s' ts, totS (g u) (x u) + F0 - rp * B u ≤ |U| * M - c0 := by
        intro u hu
        have huI : u ∈ Icc y (y + ε) := ⟨hs'I.1.trans hu.1.le, hu.2.le.trans hts.2⟩
        have huIb := hsub huI
        obtain ⟨hYΛu, hΛYu, hlyapu, hxnnu, hg0u⟩ := hpt u huIb
        have hGu := hgt u hu
        have hGM : Y u - B u ≤ M := by rw [hMdef]; exact hmax huI
        have hBlo : lo ≤ B u := by have := (hL u huIb).1; rwa [← hBy] at this
        have hΛhi : Λ u < hi := (hnear u huI).2
        have hgaup : g u ≤ aup := (hα u huI).trans ((hA_le u huIb.1).trans (hau.trans haup))
        have hcert := hcell (g u) (x u) hg0u (by rw [← haupdef]; exact hgaup) hxnnu (by rw [hlyapu, ← hlodef]; linarith)
          (by rw [hlyapu, ← hhidef]; exact hΛhi.le)
        rw [hlyapu, ← hUdef] at hcert
        rcases le_or_gt 0 U with hU | hU
        · rw [abs_of_nonneg hU, hc0def, max_eq_left hU]
          have h1 : U * Λ u ≤ U * (Y u + twoC) := mul_le_mul_of_nonneg_left hΛYu hU
          have h2 : U * (Y u - B u) ≤ U * M := mul_le_mul_of_nonneg_left hGM hU
          have h3 : (rp - U) * lo ≤ (rp - U) * B u := mul_le_mul_of_nonneg_left hBlo (by linarith)
          linarith
        · rw [abs_of_neg hU, hc0def, max_eq_right hU.le]
          have h1 : U * Λ u ≤ U * Y u := mul_le_mul_of_nonpos_left hYΛu hU.le
          have h2 : U * (Y u - B u) ≤ U * 0 := mul_le_mul_of_nonpos_left hGu.le hU.le
          have h3 : (rp - U) * lo ≤ (rp - U) * B u := mul_le_mul_of_nonneg_left hBlo (by linarith)
          have h4 : 0 ≤ -U * M := mul_nonneg (by linarith) hMpos.le
          linarith
      -- integrals on `[s', ts]`
      have hs'b : t₀ ≤ s' := hy.1.trans hs'I.1
      have htsb : ts ≤ b := hts.2.trans hεb
      have hYi := hYinc s' ts hs'b hs'ts.le htsb
      have hGi' : IntervalIntegrable (fun u => totS (g u) (x u)) volume s' ts :=
        ii_mono hGi ⟨hs'b, hs'ts.le.trans htsb⟩ ⟨hs'b.trans hs'ts.le, htsb⟩
      have hBint : IntervalIntegrable (fun u => rp * B u) volume s' ts := by
        apply Continuous.intervalIntegrable; fun_prop
      have hBi2 : IntervalIntegrable (fun u => 2 * (rp * B u)) volume s' ts := by
        apply Continuous.intervalIntegrable; fun_prop
      have hFTC : B ts - B s' = ∫ u in s'..ts, 2 * (rp * B u) := by
        rw [integral_eq_sub_of_hasDerivAt (fun u _ => by simpa [mul_assoc] using hB' u)
          hBi2]
      have hlin : (∫ u in s'..ts, (totS (g u) (x u) + F0)) - ∫ u in s'..ts, rp * B u
          = ∫ u in s'..ts, (totS (g u) (x u) + F0 - rp * B u) := by
        rw [← intervalIntegral.integral_sub (hGi'.add intervalIntegrable_const) hBint]
      have hmono : (∫ u in s'..ts, (totS (g u) (x u) + F0 - rp * B u)) ≤ ∫ u in s'..ts, (|U| * M - c0) :=
        integral_mono_on_of_le_Ioo hs'ts.le ((hGi'.add intervalIntegrable_const).sub hBint)
          intervalIntegrable_const hpw
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hB2 : (∫ u in s'..ts, 2 * (rp * B u)) = 2 * ∫ u in s'..ts, rp * B u :=
        intervalIntegral.integral_const_mul _ _
      have hkey : M ≤ 2 * ((ts - s') * (|U| * M - c0)) := by
        have : Y ts - B ts - (Y s' - B s') ≤ 2 * ((ts - s') * (|U| * M - c0)) := by
          rw [hB2] at hFTC
          linarith
        linarith
      have hlen : ts - s' ≤ ε := by linarith [hts.2, hs'I.1]
      have hc0pos : 0 < c0 := hc0
      have hUM : 0 ≤ 2 * |U| * M := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg U)) hMpos.le
      have h1 : (ts - s') * (2 * |U| * M) ≤ ε * (2 * |U| * M) := mul_le_mul_of_nonneg_right hlen hUM
      have h2 : 2 * |U| * ε * M < 1 * M := mul_lt_mul_of_pos_right hεU hMpos
      have h3 : 0 < (ts - s') * c0 := mul_pos (by linarith) hc0pos
      linarith
    have hsubS : Ioo y (y + ε) ⊆ S := fun u hu => by
      rw [hSdef]; exact ⟨hY u (Ioo_subset_Icc_self hu), hα u (Ioo_subset_Icc_self hu)⟩
    exact mem_of_superset (Ioo_mem_nhdsGT (by linarith)) hsubS
  have hall := hSc.Icc_subset_of_forall_mem_nhdsWithin hS0 hloc
  intro t ht
  have := hall ht
  rw [hSdef] at this
  obtain ⟨h1, h2⟩ := this
  rw [hBdef] at h1; rw [hAdef] at h2
  exact ⟨h1, h2⟩

/-- info: 'CWFlow.Hairclip.Cells.march_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms march_step

end CWFlow.Hairclip.Cells
