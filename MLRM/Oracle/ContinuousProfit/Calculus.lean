import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.Extr
import Mathlib.Tactic
import MLRM.Model.Revenue.AtDataSize
import MLRM.Oracle.ContinuousProfit

noncomputable section

open MeasureTheory Filter Topology
open scoped Interval

namespace MLRM.Oracle


/-! ## Continuous relaxation / FOC -/

theorem hasDerivAt_oracleContinuousProfit
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    {a b c T t : Real}
    (ht : 1 ≤ t)
    (hm_deriv : HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t)) :
    HasDerivAt
      (oracleContinuousProfit m a b c T)
      (oracleFOC m' a b c T t) t := by
  have ht_ne : t ≠ 0 := by linarith
  have h_scaling : HasDerivAt (scalingLaw a b) (a * ((-b) * t ^ (-b - 1))) t :=
    MLRM.hasDerivAt_scalingLaw (a := a) (b := b) (t := t) ht_ne
  have h_comp : HasDerivAt
      (fun t => m (scalingLaw a b t))
      (m' (scalingLaw a b t) * (a * ((-b) * t ^ (-b - 1)))) t := by
    exact hm_deriv.comp t h_scaling
  have h_linear : HasDerivAt (fun t => -c * t) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  have h_prefactor : HasDerivAt (fun t => T - t) (-1) t := by
    simpa using (hasDerivAt_const t T).sub (hasDerivAt_id t)
  have h_product : HasDerivAt
      (fun t => (T - t) * m (scalingLaw a b t))
      (-m (scalingLaw a b t) + (T - t) * (m' (scalingLaw a b t) * (a * ((-b) * t ^ (-b - 1))))) t := by
    simpa using h_prefactor.mul h_comp
  have h_constant : HasDerivAt (fun _ => m a) 0 t := by
    simpa using hasDerivAt_const t (m a)
  have h_integral : HasDerivAt
      (fun t => ∫ u in (1 : Real)..t, m (scalingLaw a b u))
      (m (scalingLaw a b t)) t :=
    by
      simpa [MLRM.revenueAtDataSize] using
        MLRM.hasDerivAt_integral_revenueAtDataSize hm_cont (a := a) (b := b) ht
  have h_total := h_linear.add (h_product.add (h_constant.add h_integral))
  convert h_total using 1
  · ext x
    simp [oracleContinuousProfit]
    ring
  · simp [oracleFOC, scalingLaw]
    ring

theorem deriv_oracleContinuousProfit
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    {a b c T t : Real}
    (ht : 1 ≤ t)
    (hm_deriv : HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t)) :
    deriv (oracleContinuousProfit m a b c T) t = oracleFOC m' a b c T t := by
  exact (hasDerivAt_oracleContinuousProfit hm_cont (a := a) (b := b) (c := c) (T := T) ht hm_deriv).deriv

theorem hasDerivAt_oracleContinuousProfit_of_continuousOn
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b c T t : Real}
    (ha : 0 < a)
    (ht : 1 ≤ t)
    (hm_deriv : HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t)) :
    HasDerivAt
      (oracleContinuousProfit m a b c T)
      (oracleFOC m' a b c T t) t := by
  have ht_ne : t ≠ 0 := by linarith
  have h_scaling : HasDerivAt (scalingLaw a b) (a * ((-b) * t ^ (-b - 1))) t :=
    MLRM.hasDerivAt_scalingLaw (a := a) (b := b) (t := t) ht_ne
  have h_comp : HasDerivAt
      (fun t => m (scalingLaw a b t))
      (m' (scalingLaw a b t) * (a * ((-b) * t ^ (-b - 1)))) t := by
    exact hm_deriv.comp t h_scaling
  have h_linear : HasDerivAt (fun t => -c * t) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  have h_prefactor : HasDerivAt (fun t => T - t) (-1) t := by
    simpa using (hasDerivAt_const t T).sub (hasDerivAt_id t)
  have h_product : HasDerivAt
      (fun t => (T - t) * m (scalingLaw a b t))
      (-m (scalingLaw a b t) + (T - t) *
        (m' (scalingLaw a b t) * (a * ((-b) * t ^ (-b - 1))))) t := by
    simpa using h_prefactor.mul h_comp
  have h_constant : HasDerivAt (fun _ => m a) 0 t := by
    simpa using hasDerivAt_const t (m a)
  have h_integral : HasDerivAt
      (fun t => ∫ u in (1 : Real)..t, m (scalingLaw a b u))
      (m (scalingLaw a b t)) t :=
    by
      simpa [MLRM.revenueAtDataSize] using
        MLRM.hasDerivAt_integral_revenueAtDataSize_of_continuousOn
          hm_cont_on (a := a) (b := b) ha ht
  have h_total := h_linear.add (h_product.add (h_constant.add h_integral))
  convert h_total using 1
  · ext x
    simp [oracleContinuousProfit]
    ring
  · simp [oracleFOC, scalingLaw]
    ring

theorem deriv_oracleContinuousProfit_of_continuousOn
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b c T t : Real}
    (ha : 0 < a)
    (ht : 1 ≤ t)
    (hm_deriv : HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t)) :
    deriv (oracleContinuousProfit m a b c T) t = oracleFOC m' a b c T t := by
  exact
    (hasDerivAt_oracleContinuousProfit_of_continuousOn
      hm_cont_on (a := a) (b := b) (c := c) (T := T) ha ht hm_deriv).deriv

/-! ## Supporting lemmas -/

theorem strictAntiOn_mul_tail_of_pos_of_antitoneOn
    {φ : Real → Real}
    {τ T : Real}
    (hpos : ∀ x ∈ Set.Ioo τ T, 0 < φ x)
    (hanti : AntitoneOn φ (Set.Ioo τ T)) :
    StrictAntiOn (fun t => (T - t) * φ t) (Set.Ioo τ T) := by
  intro x hx y hy hxy
  have hTx_pos : 0 < T - x := sub_pos.mpr hx.2
  have hTy_pos : 0 < T - y := sub_pos.mpr hy.2
  have hTy_lt_hTx : T - y < T - x := sub_lt_sub_left hxy T
  have hφy_le_hφx : φ y ≤ φ x := hanti hx hy hxy.le
  have h_step1 : (T - y) * φ y < (T - x) * φ y := by
    exact mul_lt_mul_of_pos_right hTy_lt_hTx (hpos y hy)
  have h_step2 : (T - x) * φ y ≤ (T - x) * φ x := by
    exact mul_le_mul_of_nonneg_left hφy_le_hφx (le_of_lt hTx_pos)
  exact lt_of_lt_of_le h_step1 h_step2

theorem continuousOn_oracleContinuousProfit
    {m : Real → Real}
    (hm_cont : Continuous m)
    {a b c T : Real}
    (hT : 1 ≤ T) :
    ContinuousOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) := by
  have h_comp : ContinuousOn (fun t => m (scalingLaw a b t)) (Set.Icc 1 T) := by
    intro x hx
    have hx_pos : 0 < x := by
      have hx_one : 1 ≤ x := hx.1
      linarith
    exact (continuousAt_comp_scalingLaw hm_cont (a := a) (b := b) (t := x) hx_pos).continuousWithinAt
  have h_integrable : MeasureTheory.IntegrableOn (fun t => m (scalingLaw a b t)) (Set.uIcc 1 T) volume := by
    rw [Set.uIcc_of_le hT]
    exact h_comp.integrableOn_Icc
  have h_integral : ContinuousOn
      (fun t => ∫ u in (1 : Real)..t, m (scalingLaw a b u))
      (Set.Icc 1 T) := by
    simpa [Set.uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval h_integrable
  have h_linear : ContinuousOn (fun t => -c * t) (Set.Icc 1 T) := by
    simpa [neg_mul] using
      ((continuous_const.mul continuous_id).neg.continuousOn :
        ContinuousOn (fun t : Real => -(c * t)) (Set.Icc 1 T))
  have h_prefactor : ContinuousOn (fun t => T - t) (Set.Icc 1 T) := by
    exact (continuous_const.sub continuous_id).continuousOn
  have h_constant : ContinuousOn (fun _ => m a) (Set.Icc 1 T) := continuousOn_const
  have h_total : ContinuousOn
      (fun t =>
        (-c * t + (T - t) * m (scalingLaw a b t)) +
          (m a + ∫ u in (1 : Real)..t, m (scalingLaw a b u)))
      (Set.Icc 1 T) := by
    exact (h_linear.add (h_prefactor.mul h_comp)).add (h_constant.add h_integral)
  convert h_total using 1
  ext t
  simp [oracleContinuousProfit]
  abel_nf

theorem continuousOn_oracleContinuousProfit_of_continuousOn
    {m : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b c T : Real}
    (ha : 0 < a)
    (hT : 1 ≤ T) :
    ContinuousOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) := by
  have h_comp : ContinuousOn (fun t => m (scalingLaw a b t)) (Set.Icc 1 T) :=
    MLRM.continuousOn_revenueAtDataSize_Icc_of_continuousOn hm_cont_on (a := a) (b := b) ha
  have h_integrable : MeasureTheory.IntegrableOn (fun t => m (scalingLaw a b t)) (Set.uIcc 1 T) volume := by
    rw [Set.uIcc_of_le hT]
    exact h_comp.integrableOn_Icc
  have h_integral : ContinuousOn
      (fun t => ∫ u in (1 : Real)..t, m (scalingLaw a b u))
      (Set.Icc 1 T) := by
    simpa [Set.uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval h_integrable
  have h_linear : ContinuousOn (fun t => -c * t) (Set.Icc 1 T) := by
    simpa [neg_mul] using
      ((continuous_const.mul continuous_id).neg.continuousOn :
        ContinuousOn (fun t : Real => -(c * t)) (Set.Icc 1 T))
  have h_prefactor : ContinuousOn (fun t => T - t) (Set.Icc 1 T) := by
    exact (continuous_const.sub continuous_id).continuousOn
  have h_constant : ContinuousOn (fun _ => m a) (Set.Icc 1 T) := continuousOn_const
  have h_total : ContinuousOn
      (fun t =>
        (-c * t + (T - t) * m (scalingLaw a b t)) +
          (m a + ∫ u in (1 : Real)..t, m (scalingLaw a b u)))
      (Set.Icc 1 T) := by
    exact (h_linear.add (h_prefactor.mul h_comp)).add (h_constant.add h_integral)
  convert h_total using 1
  ext t
  simp [oracleContinuousProfit]
  abel_nf


end MLRM.Oracle
