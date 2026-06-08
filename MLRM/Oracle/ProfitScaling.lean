import Mathlib.Analysis.Asymptotics.Defs
import MLRM.Model.Revenue.AtDataSize
import MLRM.Model.Revenue.Bounds
import MLRM.Oracle.ContinuousApproximation.ValueGap.Pointwise
import MLRM.Oracle.ContinuousProfit.Asymptotics
import MLRM.Oracle.DiscreteProfit.Bounds

/-!
# Asymptotic profit scaling

This file proves the Section 2 revenue-scaling corollary by combining the
continuous optimizer growth window with the discrete-continuous value gap.
-/

noncomputable section

open Filter MeasureTheory Topology
open scoped Interval
open Asymptotics

namespace MLRM.Oracle

/-- Revenue regularity makes revenue highest at zero prediction error. -/
theorem revenue_le_revenue_zero_of_revenueRegular
    {m : Real → Real}
    (hrev : MLRM.RevenueRegular m)
    {v : Real}
    (hv : 0 ≤ v) :
    m v ≤ m 0 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  have hanti : StrictAntiOn m (Set.Ici (0 : Real)) :=
    MLRM.strictAntiOn_of_mDeriv_neg_of_continuousOn hrev.continuousOn_nonnegative
      (fun x hx => hrev.hasDerivAt_of_pos hx)
      (fun x hx => hrev.marginal_negative x (Set.mem_Ici.mpr hx.le))
  exact (hanti (by simp) (Set.mem_Ici.mpr hv) hvpos).le

/--
A lower/upper growth window for the continuous optimizer gives a lower bound
on the continuous oracle value.
-/
theorem oracleContinuousProfit_lower_bound_of_growth_window
    {m : Real → Real}
    {a b c M Clow Cup T t₀ : Real}
    (hreg : MLRM.ModelRegular a b c m)
    (hM : 0 ≤ M)
    (hM_bound : ∀ v ∈ Set.Ici (0 : Real), |deriv m v| ≤ M)
    (hT : 1 ≤ T)
    (ht₀_mem : t₀ ∈ Set.Icc 1 T)
    (hlow : Clow * T ^ (1 / (b + 1 : Real)) ≤ t₀)
    (hup : t₀ ≤ Cup * T ^ (1 / (b + 1 : Real)))
    (hClow : 0 < Clow)
    (_hCup : 0 ≤ Cup) :
    m 0 * T - ((c + m 0) * Cup + M * a * Clow ^ (-b)) * T ^ (1 / (b + 1 : Real)) ≤
      oracleContinuousProfit m a b c T t₀ := by
  obtain ⟨ha, hb, _hb_lt_one⟩ := hreg.scaling
  have hc : 0 ≤ c := le_of_lt hreg.cost
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hscaling_mem : MLRM.scalingLaw a b t₀ ∈ Set.Icc 0 a := by
    exact MLRM.scalingLaw_mem_Icc ha hb ht₀_mem.1
  have hdiff :
      |m (MLRM.scalingLaw a b t₀) - m 0| ≤ M * MLRM.scalingLaw a b t₀ := by
    exact
      MLRM.norm_m_sub_m_zero_le_of_bdd_deriv
        (m := m) (m' := deriv m) (a := a) (M := M) ha hscaling_mem
        (hreg.revenue.continuousOn_nonnegative.mono (fun y hy => Set.mem_Ici.mpr hy.1))
        (fun v hv => hreg.hasDerivAt_revenue_of_pos hv.1)
        (fun v hv => hM_bound v (Set.mem_Ici.mpr hv.1))
  have hm_lower :
      m 0 - M * MLRM.scalingLaw a b t₀ ≤ m (MLRM.scalingLaw a b t₀) := by
    have := (abs_le.mp hdiff).1
    linarith
  have hT_sub_nonneg : 0 ≤ T - t₀ := by
    linarith [ht₀_mem.2]
  have hmain_term :
      (T - t₀) * (m 0 - M * MLRM.scalingLaw a b t₀) ≤
        (T - t₀) * m (MLRM.scalingLaw a b t₀) := by
    gcongr
  have hscale :
      T * MLRM.scalingLaw a b t₀ ≤ a * Clow ^ (-b) * T ^ (1 / (b + 1 : Real)) := by
    have ht_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀_mem.1
    have hb_nonpos : -b ≤ 0 := by linarith
    have hpow_le :
        t₀ ^ (-b) ≤ (Clow * T ^ (1 / (b + 1 : Real))) ^ (-b) := by
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hlow hb_nonpos
    have hb_ne : b ≠ -1 := by linarith
    have htrial_eq :
        T * (Clow * T ^ (1 / (b + 1 : Real))) ^ (-b) =
          Clow ^ (-b) * T ^ (1 / (b + 1 : Real)) := by
      exact trial_scaling_term (b := b) (C := Clow) (T := T) hClow hTpos hb_ne
    calc
      T * MLRM.scalingLaw a b t₀ = a * (T * t₀ ^ (-b)) := by
        dsimp [MLRM.scalingLaw]
        ring
      _ ≤ a * (T * (Clow * T ^ (1 / (b + 1 : Real))) ^ (-b)) := by
        gcongr
      _ = a * (Clow ^ (-b) * T ^ (1 / (b + 1 : Real))) := by rw [htrial_eq]
      _ = a * Clow ^ (-b) * T ^ (1 / (b + 1 : Real)) := by ring
  have hcost_t :
      c * t₀ ≤ c * (Cup * T ^ (1 / (b + 1 : Real))) := by
    gcongr
  have hm0_t :
      m 0 * t₀ ≤ m 0 * (Cup * T ^ (1 / (b + 1 : Real))) := by
    have hm00 : 0 ≤ m 0 := hreg.revenue.nonnegative 0 (by simp)
    gcongr
  have hint_nonneg : 0 ≤ ∫ u in (1 : Real)..t₀, m (MLRM.scalingLaw a b u) := by
    apply intervalIntegral.integral_nonneg ht₀_mem.1
    intro u hu
    exact hreg.revenue.nonnegative (MLRM.scalingLaw a b u)
      (Set.mem_Ici.mpr (le_of_lt (MLRM.scalingLaw_pos_of_pos ha (by linarith [hu.1]))))
  have hma_nonneg : 0 ≤ m a := hreg.revenue.nonnegative a (Set.mem_Ici.mpr ha.le)
  have htextra_nonneg : 0 ≤ t₀ * M * MLRM.scalingLaw a b t₀ := by
    have ht₀_nonneg : 0 ≤ t₀ := by linarith [ht₀_mem.1]
    have hscaling_nonneg : 0 ≤ MLRM.scalingLaw a b t₀ := by
      exact le_of_lt (MLRM.scalingLaw_pos_of_pos ha (by linarith [ht₀_mem.1]))
    positivity
  calc
    m 0 * T - ((c + m 0) * Cup + M * a * Clow ^ (-b)) * T ^ (1 / (b + 1 : Real))
        ≤ m 0 * T - (c * t₀ + m 0 * t₀ + M * (T * MLRM.scalingLaw a b t₀)) := by
          nlinarith [hcost_t, hm0_t, hscale, hM]
    _ ≤ -c * t₀ + (T - t₀) * m (MLRM.scalingLaw a b t₀) + m a +
          ∫ u in (1 : Real)..t₀, m (MLRM.scalingLaw a b u) := by
          have hstep :
              m 0 * T - (c * t₀ + m 0 * t₀ + M * (T * MLRM.scalingLaw a b t₀))
                ≤ -c * t₀ + (T - t₀) * (m 0 - M * MLRM.scalingLaw a b t₀) := by
            ring_nf
            nlinarith [htextra_nonneg]
          have hstep2 :
              -c * t₀ + (T - t₀) * (m 0 - M * MLRM.scalingLaw a b t₀)
                ≤ -c * t₀ + (T - t₀) * m (MLRM.scalingLaw a b t₀) := by
            linarith [hmain_term]
          linarith [hstep, hstep2, hma_nonneg, hint_nonneg, htextra_nonneg]
    _ = oracleContinuousProfit m a b c T t₀ := by
          rfl

/--
The discrete oracle value differs from the benchmark `m 0 * N` by at most a
constant multiple of `N^(1/(b+1))`.
-/
theorem eventually_exists_discrete_argmax_with_profit_scaling_of_modelRegular
    {m : Real → Real}
    {a b c : Real}
    (hreg : MLRM.ModelRegular a b c m)
    (hconcave : MLRM.RevenueConcaveInData a b m) :
    ∃ Kprofit : Real,
      0 < Kprofit ∧
        ∀ᶠ N : ℕ in Filter.atTop,
          ∃ nStar : ℕ,
            1 ≤ nStar ∧
              nStar ≤ N ∧
              (∀ n : ℕ, 1 ≤ n → n ≤ N →
                discreteProfit m a b c (N : Real) n ≤
                  discreteProfit m a b c (N : Real) nStar) ∧
              |discreteProfit m a b c (N : Real) nStar - m 0 * (N : Real)| ≤
                Kprofit * (N : Real) ^ (1 / (b + 1 : Real)) := by
  obtain ⟨ha, hb, _hb_lt_one⟩ := hreg.scaling
  rcases hreg.revenue.marginal_bounded with ⟨M, hM_pos, hM_bound⟩
  let γ : Real := 1 / (b + 1)
  let A : Real := ((a * b * (-(deriv m 0))) / c) ^ γ
  let Clow : Real := A / 2
  let Cup : Real := A + 1
  let Kcont : Real := (c + m 0) * Cup + M * a * Clow ^ (-b)
  let Kgap : Real := (m 0 - m a) + c + m 0
  let Kprofit : Real := Kcont + Kgap
  have hc : 0 < c := hreg.cost
  have hm0neg : deriv m 0 < 0 := hreg.revenue.marginal_negative 0 Set.self_mem_Ici
  have hApos : 0 < A := by
    dsimp [A, γ]
    have hm0pos : 0 < -(deriv m 0) := by linarith
    positivity
  have hClow_pos : 0 < Clow := by
    dsimp [Clow]
    positivity
  have hCup_nonneg : 0 ≤ Cup := by
    dsimp [Cup]
    linarith
  have hm0_nonneg : 0 ≤ m 0 := hreg.revenue.nonnegative 0 (by simp)
  have hma_le_m0 : m a ≤ m 0 := revenue_le_revenue_zero_of_revenueRegular hreg.revenue ha.le
  have hKgap_nonneg : 0 ≤ Kgap := by
    dsimp [Kgap]
    linarith
  have hKcont_pos : 0 < Kcont := by
    dsimp [Kcont, Cup, Clow]
    have hc_m0_pos : 0 < c + m 0 := by linarith
    have hCup_pos : 0 < A + 1 := by linarith
    have hfirst_pos : 0 < (c + m 0) * (A + 1) := mul_pos hc_m0_pos hCup_pos
    have hsecond_nonneg : 0 ≤ M * a * (A / 2) ^ (-b) := by positivity
    linarith
  have hKprofit_pos : 0 < Kprofit := by
    dsimp [Kprofit]
    linarith
  rcases oracleContinuousProfit_optimizer_firstOrderAsymptotics hreg hconcave with
    ⟨t, ht_event, hratio, _hsublinear⟩
  have hlow_ratio : ∀ᶠ T : Real in Filter.atTop, Clow < t T / T ^ γ := by
    exact hratio.eventually_const_lt (by dsimp [Clow]; linarith)
  have hup_ratio : ∀ᶠ T : Real in Filter.atTop, t T / T ^ γ < Cup := by
    exact hratio.eventually_lt_const (by dsimp [Cup]; linarith)
  have hwindowReal :
      ∀ᶠ T : Real in Filter.atTop,
        Clow * T ^ γ ≤ t T ∧ t T ≤ Cup * T ^ γ := by
    filter_upwards [hlow_ratio, hup_ratio, Ioi_mem_atTop (0 : Real)] with T hlowT hupT hTpos
    have hpow_pos : 0 < T ^ γ := Real.rpow_pos_of_pos hTpos γ
    constructor
    · exact le_of_lt ((lt_div_iff₀ hpow_pos).mp hlowT)
    · exact le_of_lt ((div_lt_iff₀ hpow_pos).mp hupT)
  have hoptNat :
      ∀ᶠ N : ℕ in Filter.atTop,
        t (N : Real) ∈ Set.Ioo (1 : Real) (N : Real) ∧
          IsMaxOn (oracleContinuousProfit m a b c (N : Real)) (Set.Icc 1 (N : Real)) (t (N : Real)) ∧
          oracleFOC (deriv m) a b c (N : Real) (t (N : Real)) = 0 :=
    tendsto_natCast_atTop_atTop.eventually ht_event
  have hwindowNat :
      ∀ᶠ N : ℕ in Filter.atTop,
        Clow * (N : Real) ^ γ ≤ t (N : Real) ∧
          t (N : Real) ≤ Cup * (N : Real) ^ γ :=
    tendsto_natCast_atTop_atTop.eventually hwindowReal
  refine ⟨Kprofit, hKprofit_pos, ?_⟩
  filter_upwards [hoptNat, hwindowNat] with N hopt hwindow
  have hN : 1 ≤ N := by
    have hNreal : (1 : Real) < (N : Real) := lt_trans hopt.1.1 hopt.1.2
    exact_mod_cast (le_of_lt hNreal : (1 : Real) ≤ (N : Real))
  rcases
      exists_discrete_argmax_with_uniform_pointwise_valueGap_of_modelRegular
        (m := m) (a := a) (b := b) (c := c) (t₀ := t (N : Real)) (N := N)
        hreg hN hopt.1 hopt.2.1 with
    ⟨nStar, hnStar, hnStarN, hmax_disc, hgap⟩
  have ht_Icc : t (N : Real) ∈ Set.Icc (1 : Real) (N : Real) := ⟨hopt.1.1.le, hopt.1.2.le⟩
  have hcont_lower :
      m 0 * (N : Real) - Kcont * (N : Real) ^ γ ≤
        oracleContinuousProfit m a b c (N : Real) (t (N : Real)) := by
    exact
      oracleContinuousProfit_lower_bound_of_growth_window
        (m := m) (a := a) (b := b) (c := c) (M := M) (Clow := Clow) (Cup := Cup)
        (T := (N : Real)) (t₀ := t (N : Real)) hreg hM_pos.le hM_bound
        (by exact_mod_cast hN) ht_Icc hwindow.1 hwindow.2 hClow_pos hCup_nonneg
  have hdisc_lower_raw :
      m 0 * (N : Real) - (Kcont * (N : Real) ^ γ + Kgap) ≤
        discreteProfit m a b c (N : Real) nStar := by
    have hgap_lower :
        oracleContinuousProfit m a b c (N : Real) (t (N : Real)) - Kgap ≤
          discreteProfit m a b c (N : Real) nStar := by
      have := (abs_le.mp hgap).1
      linarith
    linarith
  have hpow_ge_one : (1 : Real) ≤ (N : Real) ^ γ := by
    have hNreal : (1 : Real) ≤ (N : Real) := by exact_mod_cast hN
    have hγ_nonneg : 0 ≤ γ := by
      dsimp [γ]
      positivity
    exact Real.one_le_rpow hNreal hγ_nonneg
  have hKgap_scaled : Kgap ≤ Kgap * (N : Real) ^ γ := by
    calc
      Kgap = Kgap * 1 := by ring
      _ ≤ Kgap * (N : Real) ^ γ := by gcongr
  have hdisc_lower :
      m 0 * (N : Real) - Kprofit * (N : Real) ^ γ ≤
        discreteProfit m a b c (N : Real) nStar := by
    dsimp [Kprofit]
    nlinarith [hdisc_lower_raw, hKgap_scaled]
  have hm_top : ∀ v, 0 ≤ v → m v ≤ m 0 := by
    intro v hv
    exact revenue_le_revenue_zero_of_revenueRegular hreg.revenue hv
  have hdisc_upper :
      discreteProfit m a b c (N : Real) nStar ≤ m 0 * (N : Real) := by
    exact discreteProfit_le_revenue_zero_horizon
      (m := m) (a := a) (b := b) (c := c) (m0 := m 0) (N := N) (n := nStar)
      hnStar hnStarN (le_of_lt hc) ha hm_top
  refine ⟨nStar, hnStar, hnStarN, hmax_disc, ?_⟩
  have habs :
      |discreteProfit m a b c (N : Real) nStar - m 0 * (N : Real)| =
        m 0 * (N : Real) - discreteProfit m a b c (N : Real) nStar := by
    have hnonpos :
        discreteProfit m a b c (N : Real) nStar - m 0 * (N : Real) ≤ 0 := by
      exact sub_nonpos.mpr hdisc_upper
    rw [abs_of_nonpos hnonpos]
    ring
  rw [habs]
  linarith

/--
Choose an eventual discrete optimizer and express the profit-scaling bound in
Landau notation.
-/
theorem exists_discrete_argmax_selector_profit_scaling_isBigO_of_modelRegular
    {m : Real → Real}
    {a b c : Real}
    (hreg : MLRM.ModelRegular a b c m)
    (hconcave : MLRM.RevenueConcaveInData a b m) :
    ∃ nStar : ℕ → ℕ,
      (∀ᶠ N : ℕ in Filter.atTop,
        1 ≤ nStar N ∧ nStar N ≤ N ∧
          ∀ n : ℕ, 1 ≤ n → n ≤ N →
            discreteProfit m a b c (N : Real) n ≤ discreteProfit m a b c (N : Real) (nStar N)) ∧
        (fun N : ℕ => discreteProfit m a b c (N : Real) (nStar N) - m 0 * (N : Real)) =O[Filter.atTop]
          (fun N : ℕ => (N : Real) ^ (1 / (b + 1 : Real))) := by
  classical
  rcases eventually_exists_discrete_argmax_with_profit_scaling_of_modelRegular hreg hconcave with
    ⟨Kprofit, hKprofit_pos, hKprofit⟩
  let P : ℕ → Prop := fun N =>
    ∃ nStar : ℕ,
      1 ≤ nStar ∧ nStar ≤ N ∧
        (∀ n : ℕ, 1 ≤ n → n ≤ N →
          discreteProfit m a b c (N : Real) n ≤ discreteProfit m a b c (N : Real) nStar) ∧
        |discreteProfit m a b c (N : Real) nStar - m 0 * (N : Real)| ≤
          Kprofit * (N : Real) ^ (1 / (b + 1 : Real))
  let nStar : ℕ → ℕ := fun N => if h : P N then Classical.choose h else 1
  refine ⟨nStar, ?_, ?_⟩
  · filter_upwards [hKprofit] with N hP
    dsimp [nStar]
    rw [dif_pos hP]
    rcases Classical.choose_spec hP with ⟨hn1, hnN, hmax, _hbound⟩
    exact ⟨hn1, hnN, hmax⟩
  · refine (Asymptotics.IsBigOWith.of_bound (c := Kprofit) ?_).isBigO
    filter_upwards [hKprofit] with N hP
    dsimp [nStar]
    rw [dif_pos hP]
    rcases Classical.choose_spec hP with ⟨_hn1, _hnN, _hmax, hbound⟩
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
    simpa [one_div] using hbound

end MLRM.Oracle
