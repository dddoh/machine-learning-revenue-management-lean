import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MLRM.Model.ScalingLaw

/-!
# Continuous oracle definitions

This file contains only the shared objects used by later proof clusters.  Keep
calculus and optimization lemmas in downstream files so lightweight users do not
need to import the whole continuous-oracle development.
-/

noncomputable section

open MeasureTheory
open scoped Interval

namespace MLRM.Oracle

def oracleContinuousProfit
    (m : Real → Real)
    (a b c T t : Real) : Real :=
  -c * t + (T - t) * m (scalingLaw a b t) + m a +
    ∫ u in (1 : Real)..t, m (scalingLaw a b u)

def oracleFOC
    (m' : Real → Real)
    (a b c T t : Real) : Real :=
  -c - a * b * (T - t) * t ^ (-b - 1) * m' (scalingLaw a b t)

end MLRM.Oracle
