import Mathlib.Data.Finset.Interval
import MLRM.Model.Basic

/-!
# Discrete full-information objective

This file contains the discrete profit objective from Section 2.  It is a core
object reused by later continuous-approximation and regret arguments.
-/

noncomputable section

open scoped BigOperators

namespace MLRM.Oracle

/--
The discrete full-information profit from stopping data collection after `n`
periods.

TeX label: `eq_oracle_profit`.
-/
def discreteProfit
    (m : Real → Real)
    (a b c T : Real)
    (n : ℕ) : Real :=
  -c * (n : Real) + (T - (n : Real)) * m (MLRM.scalingLaw a b n) +
    Finset.sum (Finset.Ioc 0 n) (fun k => m (MLRM.scalingLaw a b k))

end MLRM.Oracle
