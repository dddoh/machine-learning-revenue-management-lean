import MLRM.Model.ScalingLaw
import MLRM.Oracle.DiscreteProfit

/-!
# Bounds for the discrete oracle objective

This file contains elementary bounds for the finite-horizon discrete oracle.
-/

noncomputable section

open scoped BigOperators

namespace MLRM.Oracle

/--
If revenue is bounded above by `m0` on nonnegative prediction error, then the
discrete oracle profit is bounded above by `m0 * N`.
-/
theorem discreteProfit_le_revenue_zero_horizon
    {m : Real → Real}
    {a b c m0 : Real}
    {N n : ℕ}
    (hn : 1 ≤ n)
    (hnN : n ≤ N)
    (hc : 0 ≤ c)
    (ha : 0 < a)
    (hm_top : ∀ v, 0 ≤ v → m v ≤ m0) :
    discreteProfit m a b c (N : Real) n ≤ m0 * N := by
  have hterm :
      ((N : Real) - n) * m (MLRM.scalingLaw a b n) ≤ ((N : Real) - n) * m0 := by
    have hnonneg : 0 ≤ (N : Real) - n := by
      have hcast : (n : Real) ≤ N := by exact_mod_cast hnN
      linarith
    gcongr
    exact hm_top (MLRM.scalingLaw a b n) (le_of_lt (MLRM.scalingLaw_pos_of_pos ha (by exact_mod_cast hn)))
  have hsum_le :
      Finset.sum (Finset.Ioc 0 n) (fun k => m (MLRM.scalingLaw a b k)) ≤ n * m0 := by
    have hsum_le' :
        Finset.sum (Finset.Ioc 0 n) (fun k => m (MLRM.scalingLaw a b k)) ≤
          Finset.sum (Finset.Ioc 0 n) (fun _ => m0) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkpos : 0 < k := (Finset.mem_Ioc.mp hk).1
      exact hm_top (MLRM.scalingLaw a b k)
        (le_of_lt (MLRM.scalingLaw_pos_of_pos ha (by exact_mod_cast hkpos)))
    simpa using hsum_le'
  have hcost : -c * (n : Real) ≤ 0 := by nlinarith
  calc
    discreteProfit m a b c (N : Real) n
        ≤ 0 + (((N : Real) - n) * m0 + n * m0) := by
          dsimp [discreteProfit]
          linarith
    _ = m0 * N := by
      ring_nf

end MLRM.Oracle
