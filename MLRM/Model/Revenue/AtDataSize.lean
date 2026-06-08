import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MLRM.Model.ScalingLaw

/-!
# Revenue as a function of data size

This file contains reusable analytic facts for `m (scalingLaw a b t)`, the
revenue obtained when the effective valuation is determined by data size `t`.
-/

noncomputable section

open MeasureTheory
open scoped Interval

namespace MLRM

def revenueAtDataSize
    (m : Real → Real)
    (a b t : Real) : Real :=
  m (scalingLaw a b t)

theorem intervalIntegrable_revenueAtDataSize
    {m : Real → Real}
    (hm_cont : Continuous m)
    {a b t : Real}
    (ht : 1 ≤ t) :
    IntervalIntegrable (revenueAtDataSize m a b) volume 1 t := by
  have h_cont_on :
      ContinuousOn (revenueAtDataSize m a b) (Set.uIcc (1 : Real) t) := by
    rw [Set.uIcc_of_le ht]
    intro x hx
    have hx_pos : 0 < x := by
      have hx_one : 1 ≤ x := hx.1
      linarith
    exact
      (continuousAt_comp_scalingLaw hm_cont (a := a) (b := b) (t := x) hx_pos).continuousWithinAt
  exact h_cont_on.intervalIntegrable

theorem continuousOn_revenueAtDataSize_Icc_of_continuousOn
    {m : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b T : Real}
    (ha : 0 < a) :
    ContinuousOn (fun t => m (scalingLaw a b t)) (Set.Icc 1 T) := by
  have h_scaling : ContinuousOn (fun t => scalingLaw a b t) (Set.Icc 1 T) := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    exact (hasDerivAt_scalingLaw (a := a) (b := b) (t := x) (ne_of_gt hx_pos)).continuousAt.continuousWithinAt
  exact
    hm_cont_on.comp' h_scaling
      (fun x hx =>
        Set.mem_Ici.mpr (scalingLaw_pos_of_pos ha (lt_of_lt_of_le zero_lt_one hx.1)).le)

theorem intervalIntegrable_revenueAtDataSize_of_continuousOn
    {m : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b t : Real}
    (ha : 0 < a)
    (ht : 1 ≤ t) :
    IntervalIntegrable (revenueAtDataSize m a b) volume 1 t := by
  have h_cont_on :
      ContinuousOn (revenueAtDataSize m a b) (Set.uIcc (1 : Real) t) := by
    rw [Set.uIcc_of_le ht]
    exact continuousOn_revenueAtDataSize_Icc_of_continuousOn hm_cont_on (a := a) (b := b) ha
  exact h_cont_on.intervalIntegrable

theorem hasDerivAt_integral_revenueAtDataSize
    {m : Real → Real}
    (hm_cont : Continuous m)
    {a b t : Real}
    (ht : 1 ≤ t) :
    HasDerivAt
      (fun t => ∫ u in (1 : Real)..t, revenueAtDataSize m a b u)
      (revenueAtDataSize m a b t) t := by
  have ht_pos : 0 < t := by linarith
  apply intervalIntegral.integral_hasDerivAt_right
  · exact intervalIntegrable_revenueAtDataSize hm_cont (a := a) (b := b) ht
  · exact
      ContinuousAt.stronglyMeasurableAtFilter
        (s := Set.Ioi (0 : Real))
        isOpen_Ioi
        (fun x hx => continuousAt_comp_scalingLaw hm_cont (a := a) (b := b) (t := x) hx)
        t
        ht_pos
  · exact continuousAt_comp_scalingLaw hm_cont (a := a) (b := b) (t := t) ht_pos

theorem continuousAt_revenueAtDataSize_of_continuousOn
    {m : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b t : Real}
    (ha : 0 < a)
    (ht : 0 < t) :
    ContinuousAt (revenueAtDataSize m a b) t := by
  have hscale_pos : 0 < scalingLaw a b t := scalingLaw_pos_of_pos ha ht
  exact
    (hm_cont_on.continuousAt (Ici_mem_nhds hscale_pos)).comp
      (hasDerivAt_scalingLaw (a := a) (b := b) (t := t) (ne_of_gt ht)).continuousAt

theorem hasDerivAt_integral_revenueAtDataSize_of_continuousOn
    {m : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b t : Real}
    (ha : 0 < a)
    (ht : 1 ≤ t) :
    HasDerivAt
      (fun t => ∫ u in (1 : Real)..t, revenueAtDataSize m a b u)
      (revenueAtDataSize m a b t) t := by
  have ht_pos : 0 < t := by linarith
  apply intervalIntegral.integral_hasDerivAt_right
  · exact intervalIntegrable_revenueAtDataSize_of_continuousOn hm_cont_on (a := a) (b := b) ha ht
  · exact
      ContinuousAt.stronglyMeasurableAtFilter
        (s := Set.Ioi (0 : Real))
        isOpen_Ioi
        (fun x hx => continuousAt_revenueAtDataSize_of_continuousOn
          hm_cont_on (a := a) (b := b) ha hx)
        t
        ht_pos
  · exact continuousAt_revenueAtDataSize_of_continuousOn hm_cont_on (a := a) (b := b) ha ht_pos

theorem deriv_revenueAtDataSize_pos
    {m m' : Real → Real}
    {a b t : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (ht : 0 < t)
    (hm_deriv : HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg : m' (scalingLaw a b t) < 0) :
    0 < deriv (fun u => m (scalingLaw a b u)) t := by
  have hcomp : HasDerivAt
      (fun u => m (scalingLaw a b u))
      (m' (scalingLaw a b t) * (a * ((-b) * t ^ (-b - 1)))) t := by
    exact hm_deriv.comp t
      (hasDerivAt_scalingLaw (a := a) (b := b) (t := t) (ne_of_gt ht))
  rw [hcomp.deriv]
  have hpow_pos : 0 < t ^ (-b - 1) := by
    positivity
  have hneg_bpow : (-b) * t ^ (-b - 1) < 0 := by
    nlinarith
  have hscale_neg : a * ((-b) * t ^ (-b - 1)) < 0 := by
    exact mul_neg_of_pos_of_neg ha hneg_bpow
  exact mul_pos_of_neg_of_neg hm'_neg hscale_neg

theorem continuousOn_revenueAtDataSize_Icc
    {m : Real → Real}
    (hm_cont : Continuous m)
    {a b T : Real} :
    ContinuousOn (fun t => m (scalingLaw a b t)) (Set.Icc 1 T) := by
  intro x hx
  have hx_pos : 0 < x := by
    linarith [hx.1]
  exact (continuousAt_comp_scalingLaw hm_cont (a := a) (b := b) (t := x) hx_pos).continuousWithinAt

theorem strictMonoOn_revenueAtDataSize_of_mDeriv_neg
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    {a b T : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (_hT : 1 < T)
    (hm_deriv :
      ∀ t ∈ Set.Icc (1 : Real) T,
        HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg : ∀ t ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b t) < 0) :
    StrictMonoOn (fun t => m (scalingLaw a b t)) (Set.Icc 1 T) := by
  apply strictMonoOn_of_deriv_pos (D := Set.Icc (1 : Real) T) (convex_Icc 1 T)
  · exact continuousOn_revenueAtDataSize_Icc hm_cont (a := a) (b := b) (T := T)
  · intro t ht
    have ht' : t ∈ Set.Ioo (1 : Real) T := by
      simpa [interior_Icc] using ht
    exact
      deriv_revenueAtDataSize_pos ha hb (lt_trans zero_lt_one ht'.1)
        (hm_deriv t ⟨le_of_lt ht'.1, ht'.2.le⟩) (hm'_neg t ht')

theorem strictMonoOn_revenueAtDataSize_of_mDeriv_neg_of_continuousOn
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b T : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (_hT : 1 < T)
    (hm_deriv :
      ∀ t ∈ Set.Icc (1 : Real) T,
        HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg : ∀ t ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b t) < 0) :
    StrictMonoOn (fun t => m (scalingLaw a b t)) (Set.Icc 1 T) := by
  apply strictMonoOn_of_deriv_pos (D := Set.Icc (1 : Real) T) (convex_Icc 1 T)
  · exact continuousOn_revenueAtDataSize_Icc_of_continuousOn hm_cont_on (a := a) (b := b) ha
  · intro t ht
    have ht' : t ∈ Set.Ioo (1 : Real) T := by
      simpa [interior_Icc] using ht
    exact
      deriv_revenueAtDataSize_pos ha hb (lt_trans zero_lt_one ht'.1)
        (hm_deriv t ⟨le_of_lt ht'.1, ht'.2.le⟩) (hm'_neg t ht')

theorem strictAntiOn_of_mDeriv_neg
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    (hm_deriv : ∀ v, 0 ≤ v → HasDerivAt m (m' v) v)
    (hm'_neg : ∀ v, 0 < v → m' v < 0) :
    StrictAntiOn m (Set.Ici (0 : Real)) := by
  apply strictAntiOn_of_deriv_neg (D := Set.Ici (0 : Real)) (convex_Ici 0)
  · exact hm_cont.continuousOn
  · intro v hv
    have hv' : v ∈ Set.Ioi (0 : Real) := by
      simpa [interior_Ici] using hv
    rw [(hm_deriv v hv'.le).deriv]
    exact hm'_neg v hv'

theorem strictAntiOn_of_mDeriv_neg_of_continuousOn
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    (hm_deriv : ∀ v, 0 < v → HasDerivAt m (m' v) v)
    (hm'_neg : ∀ v, 0 < v → m' v < 0) :
    StrictAntiOn m (Set.Ici (0 : Real)) := by
  apply strictAntiOn_of_deriv_neg (D := Set.Ici (0 : Real)) (convex_Ici 0)
  · exact hm_cont_on
  · intro v hv
    have hv' : v ∈ Set.Ioi (0 : Real) := by
      simpa [interior_Ici] using hv
    rw [(hm_deriv v hv').deriv]
    exact hm'_neg v hv'

end MLRM
