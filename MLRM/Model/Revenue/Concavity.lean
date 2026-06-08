import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic
import MLRM.Model.Revenue.Regularity
import MLRM.Model.ScalingLaw

/-!
# Concavity of revenue in data size

This file formalizes the Section 1 sufficient condition for concavity of
`t ↦ m (scalingLaw a b t)`.
-/

noncomputable section

namespace MLRM

/--
If the revenue curvature satisfies
`b * v * m'' v + (b + 1) * m' v ≤ 0` on `v ∈ (0, a]`, then revenue composed
with the scaling law is concave in continuous data size on `[1, ∞)`.

TeX label: `lemma_sufficient_condition`.
-/
theorem revenueConcaveInData_of_curvature_nonpos
    {a b : Real}
    {m m' m'' : Real → Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (_hb1 : b < 1)
    (hm_cont : ContinuousOn m (Set.Icc 0 a))
    (hm_deriv : ∀ v ∈ Set.Ioc 0 a, HasDerivAt m (m' v) v)
    (hm_deriv2 : ∀ v ∈ Set.Ioc 0 a, HasDerivAt m' (m'' v) v)
    (hsign : ∀ v ∈ Set.Ioc 0 a, b * v * m'' v + (b + 1) * m' v ≤ 0) :
    RevenuePointwiseConcaveInData a b m := by
  unfold RevenuePointwiseConcaveInData scalingLaw
  refine
    concaveOn_of_hasDerivWithinAt2_nonpos
      (D := Set.Ici (1 : Real))
      (f' := fun t => m' (a * t ^ (-b)) * (a * ((-b) * t ^ (-b - 1))))
      (f'' := fun t =>
        (m'' (a * t ^ (-b)) * (a * ((-b) * t ^ (-b - 1)))) *
            (a * ((-b) * t ^ (-b - 1))) +
          m' (a * t ^ (-b)) * (a * ((-b) * ((-b - 1) * t ^ (-b - 2)))))
      (f := fun t => m (a * t ^ (-b)))
      (convex_Ici (1 : Real))
      ?_ ?_ ?_ ?_
  · have hv_cont : ContinuousOn (fun t => a * t ^ (-b)) (Set.Ici (1 : Real)) := by
      intro x hx
      have hx1 : 1 ≤ x := by simpa using hx
      have hx_ne : x ≠ 0 := by linarith
      exact (hasDerivAt_scalingLaw (a := a) (b := b) hx_ne).continuousAt.continuousWithinAt
    have hv_maps :
        Set.MapsTo (fun t => a * t ^ (-b)) (Set.Ici (1 : Real)) (Set.Icc 0 a) := by
      intro x hx
      exact scalingLaw_mem_Icc ha hb hx
    exact hm_cont.comp hv_cont hv_maps
  · intro x hx
    have hx1 : 1 < x := by simpa using hx
    have hx_ne : x ≠ 0 := by linarith
    have hv_mem : a * x ^ (-b) ∈ Set.Ioc 0 a := by
      have hmem := scalingLaw_mem_Ioo ha hb hx1
      exact ⟨hmem.1, le_of_lt hmem.2⟩
    exact
      (hasDerivAt_comp_scalingLaw (a := a) (b := b) hx_ne
        (hm_deriv _ hv_mem)).hasDerivWithinAt
  · intro x hx
    have hx1 : 1 < x := by simpa using hx
    have hx_ne : x ≠ 0 := by linarith
    have hv_mem : a * x ^ (-b) ∈ Set.Ioc 0 a := by
      have hmem := scalingLaw_mem_Ioo ha hb hx1
      exact ⟨hmem.1, le_of_lt hmem.2⟩
    exact
      (hasDerivAt_comp_scalingLaw_deriv (a := a) (b := b) hx_ne
        (hm_deriv2 _ hv_mem)).hasDerivWithinAt
  · intro x hx
    have hx1 : 1 < x := by simpa using hx
    have hx_pos : 0 < x := by linarith
    have hv_mem_ioc : a * x ^ (-b) ∈ Set.Ioc 0 a := by
      have hmem := scalingLaw_mem_Ioo ha hb hx1
      exact ⟨hmem.1, le_of_lt hmem.2⟩
    have h_inner :
        b * (a * x ^ (-b)) * m'' (a * x ^ (-b)) +
            (b + 1) * m' (a * x ^ (-b)) ≤ 0 :=
      hsign _ hv_mem_ioc
    have h_prefactor_nonneg : 0 ≤ a * b * x ^ (-b - 2) := by
      positivity
    change
      ((m'' (a * x ^ (-b)) * (a * ((-b) * x ^ (-b - 1)))) *
          (a * ((-b) * x ^ (-b - 1))) +
        m' (a * x ^ (-b)) * (a * ((-b) * ((-b - 1) * x ^ (-b - 2))))) ≤ 0
    rw [scalingLaw_secondDeriv_factor (a := a) (b := b) (x := x)
      (M1 := m' (a * x ^ (-b))) (M2 := m'' (a * x ^ (-b))) hx_pos]
    exact mul_nonpos_of_nonneg_of_nonpos h_prefactor_nonneg h_inner

/--
Under `ModelRegular`, the only extra mathematical input needed for concavity in
data size is the curvature sign condition with the actual first and second
derivatives of revenue.
-/
theorem revenueConcaveInData_of_modelRegular_curvature_nonpos
    {a b c : Real}
    {m : Real → Real}
    (hreg : ModelRegular a b c m)
    (hsign :
      ∀ v ∈ Set.Ioc 0 a,
        b * v * deriv (deriv m) v + (b + 1) * deriv m v ≤ 0) :
    RevenuePointwiseConcaveInData a b m := by
  obtain ⟨ha, hb, hb1⟩ := hreg.scaling
  exact
    revenueConcaveInData_of_curvature_nonpos
      (a := a) (b := b) (m := m) (m' := deriv m) (m'' := deriv (deriv m))
      ha hb hb1
      (hreg.continuousOn_revenue.mono (fun x hx => Set.mem_Ici.mpr hx.1))
      (fun v hv => hreg.hasDerivAt_revenue_of_pos hv.1)
      (fun v hv => hreg.hasDerivAt_revenue_deriv_of_pos hv.1)
      hsign

end MLRM
