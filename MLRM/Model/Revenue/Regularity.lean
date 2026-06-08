import Mathlib.Analysis.Calculus.ContDiff.Deriv
import MLRM.Model.Basic

/-!
# Consequences of revenue regularity assumptions

This file contains reusable analytic facts derived from `RevenueRegular` and
`ModelRegular`.  The assumption packages themselves stay in `Model.Basic`.
-/

noncomputable section

namespace MLRM

theorem RevenueRegular.continuousOn_nonnegative
    {m : Real → Real}
    (h : RevenueRegular m) :
    ContinuousOn m (Set.Ici (0 : Real)) :=
  h.c2.continuousOn

theorem ModelRegular.continuousOn_revenue
    {m : Real → Real}
    {a b c : Real}
    (h : ModelRegular a b c m) :
    ContinuousOn m (Set.Ici (0 : Real)) :=
  h.revenue.continuousOn_nonnegative

theorem RevenueRegular.differentiableOn_nonnegative
    {m : Real → Real}
    (h : RevenueRegular m) :
    DifferentiableOn ℝ m (Set.Ici (0 : Real)) :=
  h.c2.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)

theorem RevenueRegular.hasDerivAt_of_pos
    {m : Real → Real}
    (h : RevenueRegular m)
    {v : Real}
    (hv : 0 < v) :
    HasDerivAt m (deriv m v) v :=
  h.differentiableOn_nonnegative.hasDerivAt (Ici_mem_nhds hv)

theorem RevenueRegular.continuousAt_of_pos
    {m : Real → Real}
    (h : RevenueRegular m)
    {v : Real}
    (hv : 0 < v) :
    ContinuousAt m v :=
  h.continuousOn_nonnegative.continuousAt (Ici_mem_nhds hv)

theorem RevenueRegular.continuousAt_deriv_of_pos
    {m : Real → Real}
    (h : RevenueRegular m)
    {v : Real}
    (hv : 0 < v) :
    ContinuousAt (deriv m) v :=
  ((h.c2.contDiffAt (Ici_mem_nhds hv)).derivWithin (m := 1) (by norm_num)).continuousAt

theorem RevenueRegular.derivWithin_nonnegative_eq_deriv
    {m : Real → Real}
    (h : RevenueRegular m)
    {v : Real}
    (hv : v ∈ Set.Ici (0 : Real)) :
    derivWithin m (Set.Ici (0 : Real)) v = deriv m v := by
  by_cases hv0 : v = 0
  · subst v
    have hderiv_neg : deriv m 0 < 0 :=
      h.marginal_negative 0 Set.self_mem_Ici
    have hdiff : DifferentiableAt ℝ m 0 :=
      differentiableAt_of_deriv_ne_zero (by linarith)
    exact hdiff.derivWithin (uniqueDiffWithinAt_Ici 0)
  · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    exact
      (h.hasDerivAt_of_pos hv_pos).hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_Ici 0) v hv)

theorem RevenueRegular.continuousOn_deriv_nonnegative
    {m : Real → Real}
    (h : RevenueRegular m) :
    ContinuousOn (deriv m) (Set.Ici (0 : Real)) := by
  have hcont :
      ContinuousOn (derivWithin m (Set.Ici (0 : Real))) (Set.Ici (0 : Real)) :=
    h.c2.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  exact hcont.congr fun v hv => (h.derivWithin_nonnegative_eq_deriv hv).symm

theorem RevenueRegular.continuousWithinAt_deriv_zero
    {m : Real → Real}
    (h : RevenueRegular m) :
    ContinuousWithinAt (deriv m) (Set.Ici (0 : Real)) 0 :=
  h.continuousOn_deriv_nonnegative.continuousWithinAt Set.self_mem_Ici

/--
At every positive performance level, `C²` regularity makes `deriv m`
differentiable with derivative `deriv (deriv m)`.
-/
theorem RevenueRegular.hasDerivAt_deriv_of_pos
    {m : Real → Real}
    (h : RevenueRegular m)
    {v : Real}
    (hv : 0 < v) :
    HasDerivAt (deriv m) (deriv (deriv m) v) v := by
  have hcd : ContDiffAt ℝ 1 (deriv m) v :=
    (h.c2.contDiffAt (Ici_mem_nhds hv)).derivWithin (m := 1) (by norm_num)
  exact hcd.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0) |>.hasDerivAt

theorem ModelRegular.hasDerivAt_revenue_of_pos
    {m : Real → Real}
    {a b c v : Real}
    (h : ModelRegular a b c m)
    (hv : 0 < v) :
    HasDerivAt m (deriv m v) v :=
  h.revenue.hasDerivAt_of_pos hv

theorem ModelRegular.continuousAt_revenue_of_pos
    {m : Real → Real}
    {a b c v : Real}
    (h : ModelRegular a b c m)
    (hv : 0 < v) :
    ContinuousAt m v :=
  h.revenue.continuousAt_of_pos hv

theorem ModelRegular.continuousAt_revenue_deriv_of_pos
    {m : Real → Real}
    {a b c v : Real}
    (h : ModelRegular a b c m)
    (hv : 0 < v) :
    ContinuousAt (deriv m) v :=
  h.revenue.continuousAt_deriv_of_pos hv

theorem ModelRegular.continuousWithinAt_revenue_deriv_zero
    {m : Real → Real}
    {a b c : Real}
    (h : ModelRegular a b c m) :
    ContinuousWithinAt (deriv m) (Set.Ici (0 : Real)) 0 :=
  h.revenue.continuousWithinAt_deriv_zero

/--
At every positive performance level, `ModelRegular` supplies the derivative of
the marginal revenue function.
-/
theorem ModelRegular.hasDerivAt_revenue_deriv_of_pos
    {m : Real → Real}
    {a b c v : Real}
    (h : ModelRegular a b c m)
    (hv : 0 < v) :
    HasDerivAt (deriv m) (deriv (deriv m) v) v :=
  h.revenue.hasDerivAt_deriv_of_pos hv

end MLRM
