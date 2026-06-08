import MLRM.Oracle.ContinuousProfit.Asymptotics.OptimizerWindows

/-!
# Continuous oracle asymptotics

This file contains the high-level first-order asymptotic results for the
continuous full-information oracle. Trial-point algebra and optimizer-window
lemmas live in the `Asymptotics/` submodules.
-/

noncomputable section

open Filter Topology

namespace MLRM.Oracle

/-! ## First-order optimizer asymptotics -/

theorem tendsto_oracle_maximizer_one_term_ratio_of_eventually
    {m m' : Real → Real}
    {t : Real → Real}
    (hm'_cont_zero : ContinuousWithinAt m' (Set.Ici (0 : Real)) 0)
    {a b c : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hc : 0 < c)
    (hm0 : m' 0 < 0)
    (hOracle :
      ∀ᶠ T : Real in atTop,
        1 < T ∧
          (∀ s ∈ Set.Icc (1 : Real) T,
            HasDerivAt m (m' (scalingLaw a b s)) (scalingLaw a b s)) ∧
          (∀ s ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b s) < 0) ∧
          ConcaveOn ℝ (Set.Icc 1 T) (fun s => m (scalingLaw a b s)) ∧
          t T ∈ Set.Ioo (1 : Real) T ∧
          oracleFOC m' a b c T (t T) = 0)
    (hTrialMem :
      ∀ ε > 0, ε < ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) →
        ∀ᶠ T : Real in atTop,
          (((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) - ε) *
              T ^ (1 / (b + 1 : Real)) ∈ Set.Ioo (1 : Real) T ∧
            (((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) + ε) *
              T ^ (1 / (b + 1 : Real)) ∈ Set.Ioo (1 : Real) T) :
    Tendsto (fun T : Real => t T / T ^ (1 / (b + 1 : Real))) atTop
      (𝓝 (((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)))) := by
  let A : Real := ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real))
  have hApos : 0 < A := by
    dsimp [A]
    have hm0pos : 0 < -m' 0 := by linarith
    positivity
  rw [LinearOrderedAddCommGroup.tendsto_nhds]
  intro ε hε
  let δ : Real := min ε (A / 2)
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδltA : δ < A := by
    have hAhalf : 0 < A / 2 := by positivity
    dsimp [δ]
    have hmin : δ ≤ A / 2 := min_le_right _ _
    linarith
  rcases
      exists_threshold_oracle_maximizer_one_term_ratio_window
        (m := m) (m' := m') hm'_cont_zero (a := a) (b := b) (c := c) (ε := δ)
        ha hb hc hm0 hδpos hδltA with
    ⟨T0, hT0⟩
  have hT0event : ∀ᶠ T : Real in atTop, T0 ≤ T := by
    exact eventually_ge_atTop T0
  have htrial := hTrialMem δ hδpos hδltA
  filter_upwards [hOracle, htrial, hT0event] with T hdata hmem hT0le
  rcases hdata with ⟨hT, hm_deriv, hm'_neg, hconcave, ht_mem, ht_zero⟩
  have hwindow := hT0 hT0le hT hm_deriv hm'_neg hconcave ht_mem ht_zero hmem.1 hmem.2
  have hleft : t T / T ^ (1 / (b + 1 : Real)) - A < δ := by
    linarith
  have hright : A - t T / T ^ (1 / (b + 1 : Real)) < δ := by
    linarith
  have habs : |t T / T ^ (1 / (b + 1 : Real)) - A| < δ := by
    exact (abs_sub_lt_iff).2 ⟨hleft, hright⟩
  have hδleε : δ ≤ ε := by
    dsimp [δ]
    exact min_le_left _ _
  exact lt_of_lt_of_le habs hδleε

theorem tendsto_oracle_maximizer_div_horizon_zero_of_eventually
    {m m' : Real → Real}
    {t : Real → Real}
    (hm'_cont_zero : ContinuousWithinAt m' (Set.Ici (0 : Real)) 0)
    {a b c : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hc : 0 < c)
    (hm0 : m' 0 < 0)
    (hOracle :
      ∀ᶠ T : Real in atTop,
        1 < T ∧
          (∀ s ∈ Set.Icc (1 : Real) T,
            HasDerivAt m (m' (scalingLaw a b s)) (scalingLaw a b s)) ∧
          (∀ s ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b s) < 0) ∧
          ConcaveOn ℝ (Set.Icc 1 T) (fun s => m (scalingLaw a b s)) ∧
          t T ∈ Set.Ioo (1 : Real) T ∧
          oracleFOC m' a b c T (t T) = 0)
    (hTrialMem :
      ∀ ε > 0, ε < ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) →
        ∀ᶠ T : Real in atTop,
          (((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) - ε) *
              T ^ (1 / (b + 1 : Real)) ∈ Set.Ioo (1 : Real) T ∧
            (((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) + ε) *
              T ^ (1 / (b + 1 : Real)) ∈ Set.Ioo (1 : Real) T) :
    Tendsto (fun T : Real => t T / T) atTop (𝓝 0) := by
  let A : Real := ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real))
  have hratio :
      Tendsto (fun T : Real => t T / T ^ (1 / (b + 1 : Real))) atTop (𝓝 A) := by
    exact
      tendsto_oracle_maximizer_one_term_ratio_of_eventually
        (m := m) (m' := m') (t := t) hm'_cont_zero ha hb hc hm0 hOracle hTrialMem
  have hβ : 0 < b / (b + 1 : Real) := by positivity
  have hsmall : Tendsto (fun T : Real => T ^ (-b / (b + 1 : Real))) atTop (𝓝 0) := by
    simpa [neg_div] using tendsto_rpow_neg_atTop hβ
  have hmul :
      Tendsto
          (fun T : Real => (t T / T ^ (1 / (b + 1 : Real))) *
            T ^ (-b / (b + 1 : Real))) atTop
          (𝓝 (A * 0)) := by
    exact hratio.mul hsmall
  have hb_ne : b ≠ -1 := by linarith
  have hEq :
      (fun T : Real => (t T / T ^ (1 / (b + 1 : Real))) *
        T ^ (-b / (b + 1 : Real))) =ᶠ[atTop] fun T : Real => t T / T := by
    filter_upwards [Ioi_mem_atTop (0 : Real)] with T hT
    have hpow_ne : T ^ (1 / (b + 1 : Real)) ≠ 0 := by
      exact ne_of_gt (Real.rpow_pos_of_pos hT _)
    calc
      (t T / T ^ (1 / (b + 1 : Real))) * T ^ (-b / (b + 1 : Real))
          = (((t T / T ^ (1 / (b + 1 : Real))) * T ^ (1 / (b + 1 : Real))) / T) := by
              rw [trial_ratio_term
                (b := b) (C := t T / T ^ (1 / (b + 1 : Real))) (T := T) hT hb_ne]
      _ = t T / T := by
        field_simp [hpow_ne]
  exact Filter.Tendsto.congr' hEq (by simpa using hmul)

/--
First-order asymptotics for any family that is eventually an interior solution
of the continuous oracle first-order condition.
-/
theorem oracleContinuousProfit_optimizer_firstOrderAsymptotics_of_eventually_interior_foc
    {m : Real → Real}
    {t : Real → Real}
    {a b c : Real}
    (hreg : MLRM.ModelRegular a b c m)
    (hconcave : MLRM.RevenueConcaveInData a b m)
    (hInteriorFOC :
      ∀ᶠ T : Real in Filter.atTop,
        1 < T ∧
          t T ∈ Set.Ioo (1 : Real) T ∧
          oracleFOC (deriv m) a b c T (t T) = 0) :
    Tendsto (fun T : Real => t T / T ^ (1 / (b + 1 : Real))) atTop
        (𝓝 (((a * b * (-(deriv m 0))) / c) ^ (1 / (b + 1 : Real)))) ∧
      Tendsto (fun T : Real => t T / T) atTop (𝓝 0) := by
  obtain ⟨ha, hb, _hb_lt_one⟩ := hreg.scaling
  have hc : 0 < c := hreg.cost
  have hconcave_pointwise : MLRM.RevenuePointwiseConcaveInData a b m :=
    hconcave.pointwise
  have hm0 : deriv m 0 < 0 :=
    hreg.revenue.marginal_negative 0 Set.self_mem_Ici
  have hOracle :
      ∀ᶠ T : Real in Filter.atTop,
        1 < T ∧
          (∀ s ∈ Set.Icc (1 : Real) T,
            HasDerivAt m (deriv m (MLRM.scalingLaw a b s)) (MLRM.scalingLaw a b s)) ∧
          (∀ s ∈ Set.Ioo (1 : Real) T, deriv m (MLRM.scalingLaw a b s) < 0) ∧
          ConcaveOn ℝ (Set.Icc 1 T) (fun s => m (MLRM.scalingLaw a b s)) ∧
          t T ∈ Set.Ioo (1 : Real) T ∧
          oracleFOC (deriv m) a b c T (t T) = 0 := by
    filter_upwards [hInteriorFOC] with T hdata
    rcases hdata with ⟨hT, ht_mem, ht_zero⟩
    refine ⟨hT, ?_, ?_, ?_, ht_mem, ht_zero⟩
    · intro s hs
      exact
        hreg.hasDerivAt_revenue_of_pos
          (MLRM.scalingLaw_pos_of_pos ha (lt_of_lt_of_le zero_lt_one hs.1))
    · intro s hs
      exact hreg.revenue.marginal_negative (MLRM.scalingLaw a b s)
        (Set.mem_Ici.mpr
          (le_of_lt (MLRM.scalingLaw_pos_of_pos ha (lt_trans zero_lt_one hs.1))))
    · exact hconcave_pointwise.subset (s := Set.Icc 1 T) (fun _ hx => Set.mem_Ici.mpr hx.1)
        (convex_Icc 1 T)
  have hTrialMem :
      ∀ ε > 0, ε < ((a * b * (-(deriv m 0))) / c) ^ (1 / (b + 1 : Real)) →
        ∀ᶠ T : Real in Filter.atTop,
          (((a * b * (-(deriv m 0))) / c) ^ (1 / (b + 1 : Real)) - ε) *
              T ^ (1 / (b + 1 : Real)) ∈ Set.Ioo (1 : Real) T ∧
            (((a * b * (-(deriv m 0))) / c) ^ (1 / (b + 1 : Real)) + ε) *
              T ^ (1 / (b + 1 : Real)) ∈ Set.Ioo (1 : Real) T := by
    intro ε hε hεltA
    exact eventually_one_term_trial_points_mem_Ioo
      (m' := deriv m) ha hb hc hm0 hε hεltA
  exact
    ⟨tendsto_oracle_maximizer_one_term_ratio_of_eventually
        (m := m) (m' := deriv m) (t := t)
        hreg.continuousWithinAt_revenue_deriv_zero ha hb hc hm0 hOracle hTrialMem,
      tendsto_oracle_maximizer_div_horizon_zero_of_eventually
        (m := m) (m' := deriv m) (t := t)
        hreg.continuousWithinAt_revenue_deriv_zero ha hb hc hm0 hOracle hTrialMem⟩

/--
Construct an eventual continuous oracle optimizer from well-posedness and prove
its first-order asymptotics.
-/
theorem oracleContinuousProfit_optimizer_firstOrderAsymptotics
    {m : Real → Real}
    {a b c : Real}
    (hreg : MLRM.ModelRegular a b c m)
    (hconcave : MLRM.RevenueConcaveInData a b m) :
    ∃ t : Real → Real,
      (∀ᶠ T : Real in Filter.atTop,
        t T ∈ Set.Ioo (1 : Real) T ∧
          IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) (t T) ∧
          oracleFOC (deriv m) a b c T (t T) = 0) ∧
        Tendsto (fun T : Real => t T / T ^ (1 / (b + 1 : Real))) atTop
          (𝓝 (((a * b * (-(deriv m 0))) / c) ^ (1 / (b + 1 : Real)))) ∧
        Tendsto (fun T : Real => t T / T) atTop (𝓝 0) := by
  have hunique :
      ∀ᶠ T : Real in Filter.atTop,
        ∃! t,
          t ∈ Set.Ioo (1 : Real) T ∧
            IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t ∧
            oracleFOC (deriv m) a b c T t = 0 := by
    filter_upwards [eventually_oracleContinuousProfit_wellPosed_interior_of_modelRegular
      hreg hconcave] with T hwell
    exact hwell.2
  rcases exists_eventual_oracleContinuousProfit_interior_maximizer_family
      (m := m) (m' := deriv m) (a := a) (b := b) (c := c) hunique with
    ⟨t, ht⟩
  have hInteriorFOC :
      ∀ᶠ T : Real in Filter.atTop,
        1 < T ∧
          t T ∈ Set.Ioo (1 : Real) T ∧
          oracleFOC (deriv m) a b c T (t T) = 0 := by
    filter_upwards [ht] with T hT
    exact ⟨lt_trans hT.1.1 hT.1.2, hT.1, hT.2.2⟩
  rcases oracleContinuousProfit_optimizer_firstOrderAsymptotics_of_eventually_interior_foc
      hreg hconcave hInteriorFOC with
    ⟨hasymp, hsublinear⟩
  exact ⟨t, ht, hasymp, hsublinear⟩

end MLRM.Oracle
