import MLRM.Oracle.FrontLoading
import MLRM.Oracle.ContinuousProfit.Asymptotics.UniformLowerGrowth
import MLRM.Oracle.ProfitScaling

/-!
# Paper-facing Section 2 API

This file exposes the Section 2 objects and statements that correspond to the
paper.  Implementation lemmas remain in `MLRM.Oracle.*`.
-/

noncomputable section

open scoped BigOperators
open Asymptotics

namespace MLRM.Paper

/--
TeX label: `prop_front_loaded_oracle`.
-/
theorem frontLoaded_optimal
    {m : Real → Real} {a b c : Real} {T n : ℕ} {τ : ℕ → ℕ}
    (hreg : MLRM.ModelRegular a b c m)
    (hn : 1 ≤ n)
    (hfirst : τ 1 = 1)
    (hstrict : MLRM.Oracle.StrictAcquisitionSchedule τ n) :
    MLRM.Oracle.scheduleProfit m a b c T n τ ≤
      MLRM.Oracle.frontLoadedScheduleProfit m a b c T n := by
  exact MLRM.Oracle.frontLoaded_optimal hreg hn hfirst hstrict

/--
TeX label: `prop_well_posed_interior`.
-/
theorem wellPosed_interior
    {m : Real → Real} {a b c : Real}
    (hreg : MLRM.ModelRegular a b c m)
    (hconcave : MLRM.RevenueConcaveInData a b m) :
    ∀ᶠ T : Real in Filter.atTop,
      StrictConcaveOn ℝ (Set.Icc 1 T) (MLRM.Oracle.oracleContinuousProfit m a b c T) ∧
        ∃! t,
          t ∈ Set.Ioo (1 : Real) T ∧
            IsMaxOn (MLRM.Oracle.oracleContinuousProfit m a b c T) (Set.Icc 1 T) t ∧
            MLRM.Oracle.oracleFOC (deriv m) a b c T t = 0 := by
  exact MLRM.Oracle.eventually_oracleContinuousProfit_wellPosed_interior_of_modelRegular hreg hconcave

/--
TeX label: `lem_disc_cont_pointwise_error`.
-/
theorem discCont_pointwiseError
    {m : Real → Real} {a b c T : Real}
    (hreg : MLRM.ModelRegular a b c m) :
    let E : ℕ → Real := fun n => MLRM.Oracle.pointwiseErrorNat m a b c T n
    ∃ M : Real, 0 < M ∧
      -- `M` is a uniform upper bound on marginal revenue.
      (∀ v ∈ Set.Ici (0 : Real), |deriv m v| ≤ M) ∧
      ∃ Einf : Real,
        -- The pointwise error sequence converges to `Einf`.
        Filter.Tendsto (fun n => E (n + 1)) Filter.atTop (nhds Einf) ∧
        -- The tail error decays at rate `a n^{-b}`.
        (∀ n : ℕ, 1 ≤ n → |Einf - E n| ≤ M * a * (n : Real) ^ (-b)) ∧
        -- The pointwise error is uniformly bounded.
        (∀ n : ℕ, 1 ≤ n → |E n| ≤ M * a + |Einf|) := by
  exact MLRM.Oracle.exists_pointwiseErrorNat_limit_with_bounds_of_modelRegular hreg

/--
TeX label: `cor_disc_cont_value_gap`.
-/
theorem discCont_valueGap
    {m : Real → Real} {a b c : Real}
    (hreg : MLRM.ModelRegular a b c m)
    (hconcave : MLRM.RevenueConcaveInData a b m) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ t₀ : Real,
        -- Well-posedness selects an interior continuous optimizer.
        t₀ ∈ Set.Ioo (1 : Real) (N : Real) ∧
          IsMaxOn
            (MLRM.Oracle.oracleContinuousProfit m a b c (N : Real))
            (Set.Icc 1 (N : Real))
            t₀ ∧
        MLRM.Oracle.oracleFOC (deriv m) a b c (N : Real) t₀ = 0 ∧
        ∃ M : Real, 0 < M ∧
            -- `M` is a uniform upper bound on marginal revenue.
            (∀ v ∈ Set.Ici (0 : Real), |deriv m v| ≤ M) ∧
            ∃ Einf : Real,
              -- The pointwise error sequence converges to `Einf`.
              Filter.Tendsto (fun n => MLRM.Oracle.pointwiseErrorNat m a b c (N : Real) (n + 1))
                Filter.atTop (nhds Einf) ∧
              -- The tail error decays at rate `a n^{-b}`.
              (∀ n : ℕ, 1 ≤ n →
                |Einf - MLRM.Oracle.pointwiseErrorNat m a b c (N : Real) n| ≤
                  M * a * (n : Real) ^ (-b)) ∧
              -- The pointwise error is uniformly bounded.
              (∀ n : ℕ, 1 ≤ n →
                |MLRM.Oracle.pointwiseErrorNat m a b c (N : Real) n| ≤
                  M * a + |Einf|) ∧
              -- A discrete maximizer exists on `{1, ..., N}`.
              ∃ nStar : ℕ,
                1 ≤ nStar ∧
                nStar ≤ N ∧
                (∀ n : ℕ, 1 ≤ n → n ≤ N →
                  MLRM.Oracle.discreteProfit m a b c (N : Real) n ≤
                    MLRM.Oracle.discreteProfit m a b c (N : Real) nStar) ∧
              -- The selected discrete maximizer is close to the continuous optimum.
              |MLRM.Oracle.discreteProfit m a b c (N : Real) nStar -
                  MLRM.Oracle.oracleContinuousProfit m a b c (N : Real) t₀| ≤ M * a + |Einf| + c + m 0 := by
  exact MLRM.Oracle.eventually_exists_discrete_argmax_with_pointwise_valueGap_of_modelRegular hreg hconcave

/--
TeX label: `prop_tc_asymptotics`.
-/
theorem oracleContinuousProfit_optimizer_firstOrderAsymptotics
    {m : Real → Real} {a b c : Real}
    (hreg : MLRM.ModelRegular a b c m)
    (hconcave : MLRM.RevenueConcaveInData a b m) :
    ∃ t : Real → Real,
      -- The selected continuous optimizer is eventually interior and satisfies the FOC.
      (∀ᶠ T : Real in Filter.atTop,
        t T ∈ Set.Ioo (1 : Real) T ∧
          IsMaxOn (MLRM.Oracle.oracleContinuousProfit m a b c T) (Set.Icc 1 T) (t T) ∧
          MLRM.Oracle.oracleFOC (deriv m) a b c T (t T) = 0) ∧
        -- First-order growth rate of the continuous optimal stopping time.
        Filter.Tendsto (fun T : Real => t T / T ^ (1 / (b + 1 : Real))) Filter.atTop
          (nhds (((a * b * (-(deriv m 0))) / c) ^ (1 / (b + 1 : Real)))) ∧
        -- The optimizer uses a vanishing fraction of the horizon.
        Filter.Tendsto (fun T : Real => t T / T) Filter.atTop (nhds 0) := by
  exact MLRM.Oracle.oracleContinuousProfit_optimizer_firstOrderAsymptotics hreg hconcave

/--
TeX label: `lem_tc_uniform_lower_bound`.

This is the paper-facing comparison core for the compact-uniform lower-growth
lemma: compactness gives uniform coordinate bounds, right-continuity of
`deriv m` at zero gives a uniform negative derivative bound near zero, and
these together give common constants `cK` and `γK` such that the selected
continuous optimizers lie to the right of `cK * T ^ γK`.
-/
theorem oracleContinuousProfit_optimizer_compactUniformLowerGrowth
    {m : Real → Real} {a b c : Real}
    -- The revenue function satisfies the standing regularity conditions.
    (hrev : MLRM.RevenueRegular m)
    (hc : MLRM.PositiveCost c)
    (hconcave : MLRM.RevenueConcaveInData a b m) :
    -- `RevenueConcaveInData` gives a neighborhood of the true parameter pair.
    ∃ U : Set (Real × Real),
      IsOpen U ∧ (a, b) ∈ U ∧
        ∀ K : Set (Real × Real), IsCompact K → K.Nonempty → K ⊆ U →
          ∃ cK γK : Real,
            -- On every compact subset of this neighborhood, the optimizer grows at a common polynomial rate.
            0 < cK ∧ cK ≤ 1 ∧ 0 < γK ∧ γK < 1 ∧
              ∃ TK : Real,
                ∃ t : (Real × Real) → Real → Real,
                  -- For each parameter pair and horizon, `t` selects the continuous oracle optimizer.
                  (∀ p ∈ K, ∀ T ≥ TK,
                    t p T ∈ Set.Ioo (1 : Real) T ∧
                      IsMaxOn (MLRM.Oracle.oracleContinuousProfit m p.1 p.2 c T) (Set.Icc 1 T) (t p T) ∧
                      MLRM.Oracle.oracleFOC (deriv m) p.1 p.2 c T (t p T) = 0) ∧
                  -- The same lower-growth bound applies throughout the compact set.
                  ∀ p ∈ K, ∀ T ≥ TK, cK * T ^ γK < t p T := by
  exact MLRM.Oracle.exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_localConcavity
    hrev hc hconcave

/--
Asymptotic revenue scaling for the selected discrete oracle optimizer.

TeX label: `cor_profit_scaling`.
-/
theorem discreteProfit_asymptoticRevenue
    {m : Real → Real} {a b c : Real}
    (hreg : MLRM.ModelRegular a b c m)
    (hconcave : MLRM.RevenueConcaveInData a b m) :
    ∃ nStar : ℕ → ℕ,
      -- Eventually, `nStar N` is a discrete optimizer on `{1, ..., N}`.
      (∀ᶠ N : ℕ in Filter.atTop, 1 ≤ nStar N ∧ nStar N ≤ N ∧
        ∀ n : ℕ, 1 ≤ n → n ≤ N →
          MLRM.Oracle.discreteProfit m a b c (N : Real) n ≤
            MLRM.Oracle.discreteProfit m a b c (N : Real) (nStar N)) ∧
      -- The optimal discrete revenue differs from the linear benchmark at order `N^(1/(b+1))`.
      (fun N : ℕ => MLRM.Oracle.discreteProfit m a b c (N : Real) (nStar N) - m 0 * (N : Real))
        =O[Filter.atTop] (fun N : ℕ => (N : Real) ^ (1 / (b + 1 : Real))) := by
  exact MLRM.Oracle.exists_discrete_argmax_selector_profit_scaling_isBigO_of_modelRegular hreg hconcave

end MLRM.Paper
