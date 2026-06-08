import MLRM.Model.Basic
import MLRM.Model.Revenue.Concavity
import MLRM.Model.Revenue.Exponential

/-!
# Paper-facing Section 1 API

This file re-exports the Section 1 assumptions and statements in the order used
by the paper.  Proofs and reusable mathematical facts live in the structured
`MLRM.Model.*` files; this layer is intentionally thin.
-/

noncomputable section

namespace MLRM.Paper

/--
TeX label: `ass_regularity`.
-/
abbrev ModelRegular (a b c : Real) (m : Real → Real) : Prop :=
  MLRM.ModelRegular a b c m

/--
TeX label: `ass_mv_concave`.
-/
abbrev RevenueConcaveInData (a b : Real) (m : Real → Real) : Prop :=
  MLRM.RevenueConcaveInData a b m

/-- Pointwise concavity conclusion used by the sufficient-condition lemma. -/
abbrev RevenuePointwiseConcaveInData (a b : Real) (m : Real → Real) : Prop :=
  MLRM.RevenuePointwiseConcaveInData a b m

/--
TeX label: `lemma_sufficient_condition`.
-/
theorem revenueConcaveInData_of_curvature_nonpos
    {a b c : Real}
    {m : Real → Real}
    (hreg : ModelRegular a b c m)
    (hsign :
      ∀ v ∈ Set.Ioc 0 a,
        b * v * deriv (deriv m) v + (b + 1) * deriv m v ≤ 0) :
    RevenuePointwiseConcaveInData a b m := by
  exact
    MLRM.revenueConcaveInData_of_modelRegular_curvature_nonpos
      hreg hsign

/--
TeX label: `rem_exp_remark_concavity_on_Ici`.
-/
theorem revenueConcaveInData_exp
    {a b c θ : Real}
    (hreg : ModelRegular a b c (fun v => Real.exp (-θ * v)))
    (hθ : 0 < θ)
    (ha_bound : a ≤ (b + 1) / (b * θ)) :
    RevenuePointwiseConcaveInData a b (fun v => Real.exp (-θ * v)) := by
  exact MLRM.revenueConcaveInData_exp_of_modelRegular hreg hθ ha_bound

end MLRM.Paper
