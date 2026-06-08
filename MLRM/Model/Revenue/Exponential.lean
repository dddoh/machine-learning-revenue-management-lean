import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import MLRM.Model.Revenue.Concavity

/-!
# Exponential revenue

This file formalizes the Section 1 exponential-revenue remark.
-/

noncomputable section

namespace MLRM

theorem exp_condition_nonpos
    {b θ v : Real}
    (hb : 0 < b)
    (hθ : 0 < θ)
    (hv : v ≤ (b + 1) / (b * θ)) :
    θ * Real.exp (-θ * v) * (b * θ * v - (b + 1)) ≤ 0 := by
  have h_prefactor_nonneg : 0 ≤ θ * Real.exp (-θ * v) := by
    positivity
  have h_inner_nonpos : b * θ * v - (b + 1) ≤ 0 := by
    have hbθ : 0 < b * θ := mul_pos hb hθ
    have hmul := mul_le_mul_of_nonneg_left hv (le_of_lt hbθ)
    have hbθ_ne : b * θ ≠ 0 := ne_of_gt hbθ
    field_simp [hbθ_ne] at hmul
    nlinarith [hmul]
  exact mul_nonpos_of_nonneg_of_nonpos h_prefactor_nonneg h_inner_nonpos

theorem exp_remark_condition
    {b θ v : Real}
    (hb : 0 < b)
    (hθ : 0 < θ)
    (hv : v ≤ (b + 1) / (b * θ)) :
    b * v * (θ ^ 2 * Real.exp (-θ * v)) +
        (b + 1) * (-θ * Real.exp (-θ * v)) ≤ 0 := by
  rw [show
      b * v * (θ ^ 2 * Real.exp (-θ * v)) +
          (b + 1) * (-θ * Real.exp (-θ * v)) =
        θ * Real.exp (-θ * v) * (b * θ * v - (b + 1)) by ring]
  exact exp_condition_nonpos hb hθ hv

/--
For exponential revenue `m v = exp (-θ * v)`, the curvature condition of
`revenueConcaveInData_of_curvature_nonpos` holds on the scaling-law range as
soon as `a ≤ (b + 1) / (b * θ)`.

TeX label: `rem_exp_remark_concavity_on_Ici`.
-/
theorem revenueConcaveInData_exp
    {a b θ : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hb1 : b < 1)
    (hθ : 0 < θ)
    (ha_bound : a ≤ (b + 1) / (b * θ)) :
    RevenuePointwiseConcaveInData a b (fun v => Real.exp (-θ * v)) := by
  simpa using
    (revenueConcaveInData_of_curvature_nonpos
      (a := a) (b := b)
      (m := fun v => Real.exp (-θ * v))
      (m' := fun v => -θ * Real.exp (-θ * v))
      (m'' := fun v => θ ^ 2 * Real.exp (-θ * v))
      ha hb hb1
      (by
        have hm_cont : Continuous (fun v : Real => Real.exp (-θ * v)) := by
          continuity
        exact hm_cont.continuousOn)
      (by
        intro v hv
        have h_linear : HasDerivAt (fun y : Real => -θ * y) (-θ) v := by
          simpa using (hasDerivAt_id v).const_mul (-θ)
        have h_exp :
            HasDerivAt (fun x : Real => Real.exp ((fun y : Real => -θ * y) x))
              (Real.exp (-θ * v) * (-θ)) v := by
          exact (Real.hasDerivAt_exp ((fun y : Real => -θ * y) v)).comp v h_linear
        simpa [mul_comm, mul_left_comm, mul_assoc] using h_exp)
      (by
        intro v hv
        have h_linear : HasDerivAt (fun y : Real => -θ * y) (-θ) v := by
          simpa using (hasDerivAt_id v).const_mul (-θ)
        have h_exp :
            HasDerivAt (fun x : Real => Real.exp (-θ * x))
              (Real.exp (-θ * v) * (-θ)) v := by
          have h_exp' :
              HasDerivAt (fun x : Real => Real.exp ((fun y : Real => -θ * y) x))
                (Real.exp (-θ * v) * (-θ)) v := by
            exact (Real.hasDerivAt_exp ((fun y : Real => -θ * y) v)).comp v h_linear
          simpa [mul_comm, mul_left_comm, mul_assoc] using h_exp'
        simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using h_exp.const_mul (-θ))
      (by
        intro v hv
        have hv_bound : v ≤ (b + 1) / (b * θ) := le_trans hv.2 ha_bound
        simpa using exp_remark_condition (b := b) (θ := θ) (v := v) hb hθ hv_bound))

/--
If exponential revenue is already part of a regular model, then the same
threshold condition on `a` implies concavity in data size.
-/
theorem revenueConcaveInData_exp_of_modelRegular
    {a b c θ : Real}
    (hreg : ModelRegular a b c (fun v => Real.exp (-θ * v)))
    (hθ : 0 < θ)
    (ha_bound : a ≤ (b + 1) / (b * θ)) :
    RevenuePointwiseConcaveInData a b (fun v => Real.exp (-θ * v)) := by
  obtain ⟨ha, hb, hb1⟩ := hreg.scaling
  exact revenueConcaveInData_exp ha hb hb1 hθ ha_bound

end MLRM
