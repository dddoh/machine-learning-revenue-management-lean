import MLRM.Oracle.ContinuousApproximation.PointwiseError.Limit
import MLRM.Oracle.ContinuousApproximation.Rounding
import MLRM.Oracle.ContinuousProfit.WellPosed
import MLRM.Oracle.DiscreteProfit.Argmax

/-!
# Value-gap bounds from pointwise error

The shorter value-gap route: combine a pointwise error bound, rounding from the
continuous optimizer to the integer grid, and finite discrete optimality.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped Interval

namespace MLRM.Oracle

/--
A uniform pointwise-error bound on the grid controls the absolute value gap
between a discrete maximizer and an interior continuous maximizer.
-/
theorem abs_valueGap_le_uniform_pointwiseErrorBound_nat_horizon
    {m : Real → Real}
    {a b c t₀ E : Real}
    {N nStar : ℕ}
    (hreg : MLRM.ModelRegular a b c m)
    (hnStar : 1 ≤ nStar)
    (hnStarN : nStar ≤ N)
    (ht₀_mem : t₀ ∈ Set.Ioo (1 : Real) (N : Real))
    (hmax_disc :
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
        discreteProfit m a b c (N : Real) n ≤
          discreteProfit m a b c (N : Real) nStar)
    (hmax_cont : IsMaxOn (oracleContinuousProfit m a b c (N : Real)) (Set.Icc 1 (N : Real)) t₀)
    (hE_bound : ∀ n : ℕ, 1 ≤ n → |pointwiseErrorNat m a b c (N : Real) n| ≤ E) :
    |discreteProfit m a b c (N : Real) nStar -
        oracleContinuousProfit m a b c (N : Real) t₀| ≤
      E + c + m 0 := by
  have ht₀_Icc : t₀ ∈ Set.Icc (1 : Real) (N : Real) := ⟨ht₀_mem.1.le, ht₀_mem.2.le⟩
  have hk_mem : 1 ≤ Nat.ceil t₀ ∧ Nat.ceil t₀ ≤ N := natCeil_mem_Icc_of_mem ht₀_Icc
  have hnStar_mem : (nStar : Real) ∈ Set.Icc (1 : Real) (N : Real) := by
    constructor
    · exact_mod_cast hnStar
    · exact_mod_cast hnStarN
  have hcont_upper :
      oracleContinuousProfit m a b c (N : Real) nStar ≤
        oracleContinuousProfit m a b c (N : Real) t₀ := by
    exact hmax_cont hnStar_mem
  have hE_upper :
      pointwiseErrorNat m a b c (N : Real) nStar ≤ E := by
    exact le_trans (le_abs_self _) (hE_bound nStar hnStar)
  have hupper :
      discreteProfit m a b c (N : Real) nStar -
          oracleContinuousProfit m a b c (N : Real) t₀ ≤ E := by
    calc
      discreteProfit m a b c (N : Real) nStar -
          oracleContinuousProfit m a b c (N : Real) t₀ =
        pointwiseErrorNat m a b c (N : Real) nStar +
          (oracleContinuousProfit m a b c (N : Real) nStar -
            oracleContinuousProfit m a b c (N : Real) t₀) := by
          rw [pointwiseErrorNat]
          ring
      _ ≤ pointwiseErrorNat m a b c (N : Real) nStar := by linarith
      _ ≤ E := hE_upper
  have hE_lower : -E ≤ pointwiseErrorNat m a b c (N : Real) (Nat.ceil t₀) := by
    exact (abs_le.mp (hE_bound (Nat.ceil t₀) hk_mem.1)).1
  have hround :
      -(c + m 0) ≤
        oracleContinuousProfit m a b c (N : Real) (Nat.ceil t₀) -
          oracleContinuousProfit m a b c (N : Real) t₀ := by
    exact
      oracleContinuousProfit_natCeil_sub_ge_neg_cost_sub_revenue_zero_of_modelRegular
        hreg ht₀_mem
  have hdisc :
      discreteProfit m a b c (N : Real) (Nat.ceil t₀) ≤
        discreteProfit m a b c (N : Real) nStar := by
    exact hmax_disc (Nat.ceil t₀) hk_mem.1 hk_mem.2
  have hlower :
      -(E + c + m 0) ≤
        discreteProfit m a b c (N : Real) nStar -
          oracleContinuousProfit m a b c (N : Real) t₀ := by
    have hstep :
        -(E + c + m 0) ≤
          pointwiseErrorNat m a b c (N : Real) (Nat.ceil t₀) +
            (oracleContinuousProfit m a b c (N : Real) (Nat.ceil t₀) -
              oracleContinuousProfit m a b c (N : Real) t₀) := by
      linarith
    have hrewrite :
        pointwiseErrorNat m a b c (N : Real) (Nat.ceil t₀) +
            (oracleContinuousProfit m a b c (N : Real) (Nat.ceil t₀) -
              oracleContinuousProfit m a b c (N : Real) t₀) =
          discreteProfit m a b c (N : Real) (Nat.ceil t₀) -
            oracleContinuousProfit m a b c (N : Real) t₀ := by
      rw [pointwiseErrorNat]
      ring
    rw [hrewrite] at hstep
    linarith
  have hm0_nonneg : 0 ≤ m 0 := hreg.revenue.nonnegative 0 (by simp)
  have hc_nonneg : 0 ≤ c := le_of_lt hreg.cost
  refine abs_le.mpr ?_
  constructor
  · exact hlower
  · linarith

/--
A pointwise error bound on all grid points controls the absolute value gap
between a discrete maximizer and an interior continuous maximizer.
-/
theorem abs_valueGap_le_pointwiseErrorBound_nat_horizon
    {m : Real → Real}
    {a b c t₀ M Einf : Real}
    {N nStar : ℕ}
    (hreg : MLRM.ModelRegular a b c m)
    (hnStar : 1 ≤ nStar)
    (hnStarN : nStar ≤ N)
    (ht₀_mem : t₀ ∈ Set.Ioo (1 : Real) (N : Real))
    (hmax_disc :
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
        discreteProfit m a b c (N : Real) n ≤
          discreteProfit m a b c (N : Real) nStar)
    (hmax_cont : IsMaxOn (oracleContinuousProfit m a b c (N : Real)) (Set.Icc 1 (N : Real)) t₀)
    (hE_bound :
      ∀ n : ℕ, 1 ≤ n →
        |pointwiseErrorNat m a b c (N : Real) n| ≤ M * a + |Einf|) :
    |discreteProfit m a b c (N : Real) nStar -
        oracleContinuousProfit m a b c (N : Real) t₀| ≤
      M * a + |Einf| + c + m 0 := by
  exact
    abs_valueGap_le_uniform_pointwiseErrorBound_nat_horizon
      (m := m) (a := a) (b := b) (c := c) (t₀ := t₀) (E := M * a + |Einf|)
      (N := N) (nStar := nStar) hreg hnStar hnStarN ht₀_mem hmax_disc hmax_cont hE_bound

/--
Under `ModelRegular`, there is a discrete maximizer and constants `M,Einf`
giving the pointwise-error value-gap bound.
-/
theorem exists_discrete_argmax_with_pointwise_valueGap_of_modelRegular
    {m : Real → Real}
    {a b c t₀ : Real}
    {N : ℕ}
    (hreg : MLRM.ModelRegular a b c m)
    (hN : 1 ≤ N)
    (ht₀_mem : t₀ ∈ Set.Ioo (1 : Real) (N : Real))
    (hmax_cont : IsMaxOn (oracleContinuousProfit m a b c (N : Real)) (Set.Icc 1 (N : Real)) t₀) :
    ∃ M : Real,
      0 < M ∧
        (∀ v ∈ Set.Ici (0 : Real), |deriv m v| ≤ M) ∧
        ∃ Einf : Real,
          Filter.Tendsto
              (fun n => pointwiseErrorNat m a b c (N : Real) (n + 1))
              Filter.atTop
              (nhds Einf) ∧
            (∀ n : ℕ,
              1 ≤ n →
                |Einf - pointwiseErrorNat m a b c (N : Real) n| ≤
                  M * a * (n : Real) ^ (-b)) ∧
            (∀ n : ℕ,
              1 ≤ n → |pointwiseErrorNat m a b c (N : Real) n| ≤ M * a + |Einf|) ∧
            ∃ nStar : ℕ,
              1 ≤ nStar ∧
                nStar ≤ N ∧
                (∀ n : ℕ, 1 ≤ n → n ≤ N →
                  discreteProfit m a b c (N : Real) n ≤
                    discreteProfit m a b c (N : Real) nStar) ∧
                |discreteProfit m a b c (N : Real) nStar -
                    oracleContinuousProfit m a b c (N : Real) t₀| ≤
                  M * a + |Einf| + c + m 0 := by
  rcases
    exists_pointwiseErrorNat_limit_with_bounds_of_modelRegular
      (m := m) (a := a) (b := b) (c := c) (T := (N : Real)) hreg with
    ⟨M, hM_pos, hM_bound, Einf, hlim, hrate, hE_bound⟩
  rcases
    exists_discrete_argmax_nat_horizon
      (m := m) (a := a) (b := b) (c := c) (N := N) hN with
    ⟨nStar, hnStar, hnStarN, hmax_disc⟩
  refine
    ⟨M, hM_pos, hM_bound, Einf, hlim, hrate, hE_bound, nStar, hnStar, hnStarN,
      hmax_disc, ?_⟩
  exact
    abs_valueGap_le_pointwiseErrorBound_nat_horizon
      (m := m) (a := a) (b := b) (c := c) (t₀ := t₀) (M := M)
      (Einf := Einf) (N := N) (nStar := nStar) hreg hnStar hnStarN
      ht₀_mem hmax_disc hmax_cont hE_bound

/--
Under `ModelRegular`, there is a discrete maximizer whose value is within the
uniform pointwise-error envelope of an interior continuous maximizer.
-/
theorem exists_discrete_argmax_with_uniform_pointwise_valueGap_of_modelRegular
    {m : Real → Real}
    {a b c t₀ : Real}
    {N : ℕ}
    (hreg : MLRM.ModelRegular a b c m)
    (hN : 1 ≤ N)
    (ht₀_mem : t₀ ∈ Set.Ioo (1 : Real) (N : Real))
    (hmax_cont : IsMaxOn (oracleContinuousProfit m a b c (N : Real)) (Set.Icc 1 (N : Real)) t₀) :
    ∃ nStar : ℕ,
      1 ≤ nStar ∧
        nStar ≤ N ∧
        (∀ n : ℕ, 1 ≤ n → n ≤ N →
          discreteProfit m a b c (N : Real) n ≤
            discreteProfit m a b c (N : Real) nStar) ∧
        |discreteProfit m a b c (N : Real) nStar -
            oracleContinuousProfit m a b c (N : Real) t₀| ≤
          (m 0 - m a) + c + m 0 := by
  obtain ⟨ha, hb, _hb_lt_one⟩ := hreg.scaling
  rcases
    exists_discrete_argmax_nat_horizon
      (m := m) (a := a) (b := b) (c := c) (N := N) hN with
    ⟨nStar, hnStar, hnStarN, hmax_disc⟩
  have hE_bound :
      ∀ n : ℕ, 1 ≤ n →
        |pointwiseErrorNat m a b c (N : Real) n| ≤ m 0 - m a := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa [Nat.add_comm] using
      abs_pointwiseErrorNat_uniform_upper_bound
        (m := m) (m' := deriv m) hreg.continuousOn_revenue (a := a) (b := b) (c := c)
        (T := (N : Real)) ha hb
        (fun t ht =>
          hreg.hasDerivAt_revenue_of_pos
            (MLRM.scalingLaw_pos_of_pos ha (lt_of_lt_of_le zero_lt_one ht)))
        (fun t ht =>
          hreg.revenue.marginal_negative (MLRM.scalingLaw a b t)
            (Set.mem_Ici.mpr (MLRM.scalingLaw_pos_of_pos ha (lt_trans zero_lt_one ht)).le))
        (fun v hv => hreg.hasDerivAt_revenue_of_pos hv)
        (fun v hv => hreg.revenue.marginal_negative v (Set.mem_Ici.mpr hv.le))
        (n := k)
  refine ⟨nStar, hnStar, hnStarN, hmax_disc, ?_⟩
  exact
    abs_valueGap_le_uniform_pointwiseErrorBound_nat_horizon
      (m := m) (a := a) (b := b) (c := c) (t₀ := t₀) (E := m 0 - m a)
      (N := N) (nStar := nStar) hreg hnStar hnStarN ht₀_mem hmax_disc hmax_cont hE_bound

/--
For all sufficiently large integer horizons, the continuous optimizer supplied
by well-posedness and a discrete optimizer satisfy the pointwise-error
value-gap bound.
-/
theorem eventually_exists_discrete_argmax_with_pointwise_valueGap_of_modelRegular
    {m : Real → Real}
    {a b c : Real}
    (hreg : MLRM.ModelRegular a b c m)
    (hconcave : MLRM.RevenueConcaveInData a b m) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ t₀ : Real,
        t₀ ∈ Set.Ioo (1 : Real) (N : Real) ∧
          IsMaxOn (oracleContinuousProfit m a b c (N : Real)) (Set.Icc 1 (N : Real)) t₀ ∧
          oracleFOC (deriv m) a b c (N : Real) t₀ = 0 ∧
          ∃ M : Real,
            0 < M ∧
              (∀ v ∈ Set.Ici (0 : Real), |deriv m v| ≤ M) ∧
              ∃ Einf : Real,
                Filter.Tendsto
                    (fun n => pointwiseErrorNat m a b c (N : Real) (n + 1))
                    Filter.atTop
                    (nhds Einf) ∧
                  (∀ n : ℕ,
                    1 ≤ n →
                      |Einf - pointwiseErrorNat m a b c (N : Real) n| ≤
                        M * a * (n : Real) ^ (-b)) ∧
                  (∀ n : ℕ,
                    1 ≤ n →
                      |pointwiseErrorNat m a b c (N : Real) n| ≤ M * a + |Einf|) ∧
                  ∃ nStar : ℕ,
                    1 ≤ nStar ∧
                      nStar ≤ N ∧
                      (∀ n : ℕ, 1 ≤ n → n ≤ N →
                        discreteProfit m a b c (N : Real) n ≤
                          discreteProfit m a b c (N : Real) nStar) ∧
                      |discreteProfit m a b c (N : Real) nStar -
                          oracleContinuousProfit m a b c (N : Real) t₀| ≤
                        M * a + |Einf| + c + m 0 := by
  have hwellReal :=
    eventually_oracleContinuousProfit_wellPosed_interior_of_modelRegular hreg hconcave
  have hwellNat :
      ∀ᶠ N : ℕ in Filter.atTop,
        StrictConcaveOn ℝ (Set.Icc 1 (N : Real)) (oracleContinuousProfit m a b c (N : Real)) ∧
          ∃! t,
            t ∈ Set.Ioo (1 : Real) (N : Real) ∧
              IsMaxOn (oracleContinuousProfit m a b c (N : Real)) (Set.Icc 1 (N : Real)) t ∧
              oracleFOC (deriv m) a b c (N : Real) t = 0 := by
    exact tendsto_natCast_atTop_atTop.eventually hwellReal
  filter_upwards [hwellNat] with N hwell
  rcases hwell.2 with ⟨t₀, ht₀, _huniq⟩
  have hN : 1 ≤ N := by
    have hNreal : (1 : Real) < (N : Real) := lt_trans ht₀.1.1 ht₀.1.2
    exact_mod_cast (le_of_lt hNreal : (1 : Real) ≤ (N : Real))
  rcases
      exists_discrete_argmax_with_pointwise_valueGap_of_modelRegular
        (m := m) (a := a) (b := b) (c := c) (t₀ := t₀) (N := N)
        hreg hN ht₀.1 ht₀.2.1 with
    ⟨M, hM_pos, hM_bound, Einf, hlim, hrate, hE_bound, nStar, hnStar, hnStarN,
      hmax_disc, hgap⟩
  exact
    ⟨t₀, ht₀.1, ht₀.2.1, ht₀.2.2, M, hM_pos, hM_bound, Einf, hlim, hrate,
      hE_bound, nStar, hnStar, hnStarN, hmax_disc, hgap⟩

end MLRM.Oracle
