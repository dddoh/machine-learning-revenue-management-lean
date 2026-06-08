import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core model objects

This file contains the bottom-layer objects from Section 1: the revenue
function, the scaling law, and the model assumptions.  Small mathematical
properties are named as predicates; the paper-level assumptions are bundled as
structures with named fields.
-/

noncomputable section

namespace MLRM

/-- Neural scaling law for prediction error as a function of data size. -/
def scalingLaw (a b t : Real) : Real :=
  a * t ^ (-b)

/-- The scaling-law parameters satisfy `a > 0` and `b ∈ (0, 1)`. -/
def ValidScalingParams (a b : Real) : Prop :=
  0 < a ∧ 0 < b ∧ b < 1

/-- Positive normalized per-period data-acquisition cost. -/
def PositiveCost (c : Real) : Prop :=
  0 < c

/-- The revenue function is twice continuously differentiable on `[0, ∞)`. -/
def RevenueC2OnNonnegative (m : Real → Real) : Prop :=
  ContDiffOn ℝ 2 m (Set.Ici 0)

/-- The revenue function is nonnegative on `[0, ∞)`. -/
def RevenueNonnegative (m : Real → Real) : Prop :=
  ∀ v ∈ Set.Ici (0 : Real), 0 ≤ m v

/-- Revenue decreases with prediction error, expressed by a negative derivative. -/
def RevenueMarginalNegative (m : Real → Real) : Prop :=
  ∀ v ∈ Set.Ici (0 : Real), deriv m v < 0

/-- The marginal revenue is uniformly bounded on `[0, ∞)`. -/
def RevenueMarginalBounded (m : Real → Real) : Prop :=
  ∃ M : Real, 0 < M ∧ ∀ v ∈ Set.Ici (0 : Real), |deriv m v| ≤ M

/-- Regularity assumptions on the revenue function alone. -/
structure RevenueRegular (m : Real → Real) where
  c2 : RevenueC2OnNonnegative m
  nonnegative : RevenueNonnegative m
  marginal_negative : RevenueMarginalNegative m
  marginal_bounded : RevenueMarginalBounded m

/--
Section 1 regularity packaged for statements that need the full model-level
assumption.

This is the clean counterpart of the TeX assumption `ass_regularity`; internally
we keep named fields for the smaller mathematical properties it bundles.

TeX label: `ass_regularity`.
-/
structure ModelRegular (a b c : Real) (m : Real → Real) where
  scaling : ValidScalingParams a b
  cost : PositiveCost c
  revenue : RevenueRegular m

/--
Pointwise concavity of revenue after composing with the continuous scaling law.

This is the conclusion proved by the sufficient-condition lemma.
-/
def RevenuePointwiseConcaveInData (a b : Real) (m : Real → Real) : Prop :=
  ConcaveOn ℝ (Set.Ici (1 : Real)) (fun t => m (scalingLaw a b t))

/--
Local-uniform concavity of revenue in data size near the true parameter pair.

TeX label: `ass_mv_concave`.
-/
def RevenueConcaveInData (a b : Real) (m : Real → Real) : Prop :=
  ∃ U : Set (Real × Real),
    IsOpen U ∧
      (a, b) ∈ U ∧
        U ⊆ {p | ValidScalingParams p.1 p.2} ∧
          ∀ p ∈ U, RevenuePointwiseConcaveInData p.1 p.2 m

theorem RevenueConcaveInData.pointwise
    {a b : Real}
    {m : Real → Real}
    (h : RevenueConcaveInData a b m) :
    RevenuePointwiseConcaveInData a b m := by
  rcases h with ⟨U, _hU_open, hab, _hU_valid, hU⟩
  exact hU (a, b) hab

/--
Compact-uniform pointwise concavity in data size.

This is a proof-internal compact-set form used by the lower-growth argument.
-/
def RevenueCompactUniformConcaveInData (K : Set (Real × Real)) (m : Real → Real) : Prop :=
  ∀ p ∈ K, RevenuePointwiseConcaveInData p.1 p.2 m

end MLRM
