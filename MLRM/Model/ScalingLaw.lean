import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
import MLRM.Model.Basic

/-!
# Scaling-law calculus

This file contains reusable derivative, range, and algebraic facts for the
neural scaling law `scalingLaw a b t = a * t ^ (-b)`.
-/

noncomputable section

namespace MLRM

theorem hasDerivAt_scalingLaw
    {a b t : Real}
    (ht : t ≠ 0) :
    HasDerivAt (fun t => scalingLaw a b t) (a * ((-b) * t ^ (-b - 1))) t := by
  simpa [scalingLaw, mul_assoc] using
    (Real.hasStrictDerivAt_rpow_const_of_ne ht (-b)).hasDerivAt.const_mul a

theorem hasDerivAt_scalingLaw_in_a
    {a b t : Real} :
    HasDerivAt (fun x => scalingLaw x b t) (t ^ (-b)) a := by
  simpa [scalingLaw, mul_comm, mul_left_comm, mul_assoc] using
    (hasDerivAt_id a).mul_const (t ^ (-b))

theorem hasDerivAt_scalingLaw_in_b
    {a b t : Real}
    (ht : 0 < t) :
    HasDerivAt (fun x => scalingLaw a x t) (a * (-(Real.log t) * t ^ (-b))) b := by
  have h1 : HasDerivAt (fun x => -x * Real.log t) (-Real.log t) b := by
    simpa [neg_mul] using ((hasDerivAt_id b).neg.mul_const (Real.log t))
  have h2 : HasDerivAt (fun x => Real.exp (-x * Real.log t))
      (Real.exp (-b * Real.log t) * (-Real.log t)) b := by
    exact (Real.hasDerivAt_exp (-b * Real.log t)).comp b h1
  have hpow : HasDerivAt (fun x => t ^ (-x)) (t ^ (-b) * (-Real.log t)) b := by
    have hexp : (fun x => t ^ (-x)) = fun x => Real.exp (-x * Real.log t) := by
      ext x
      rw [Real.rpow_def_of_pos ht]
      congr 1
      ring
    rw [hexp]
    simpa [Real.rpow_def_of_pos ht, mul_assoc, mul_left_comm, mul_comm] using h2
  simpa [scalingLaw, mul_assoc, mul_left_comm, mul_comm] using (hasDerivAt_const b a).mul hpow

theorem continuousAt_comp_scalingLaw
    {m : Real → Real}
    (hm_cont : Continuous m)
    {a b t : Real}
    (ht : 0 < t) :
    ContinuousAt (fun u => m (scalingLaw a b u)) t := by
  exact
    (hm_cont.continuousAt : ContinuousAt m (scalingLaw a b t)).comp
      (hasDerivAt_scalingLaw (a := a) (b := b) (t := t) (ne_of_gt ht)).continuousAt

theorem hasDerivAt_comp_scalingLaw
    {a b t : Real}
    {m : Real → Real}
    {m' : Real}
    (ht : t ≠ 0)
    (hm : HasDerivAt m m' (scalingLaw a b t)) :
    HasDerivAt (fun t => m (scalingLaw a b t))
      (m' * (a * ((-b) * t ^ (-b - 1)))) t := by
  exact hm.comp t (hasDerivAt_scalingLaw ht)

theorem hasDerivAt_scalingLaw_deriv
    {a b t : Real}
    (ht : t ≠ 0) :
    HasDerivAt
      (fun t => a * ((-b) * t ^ (-b - 1)))
      (a * ((-b) * ((-b - 1) * t ^ (-b - 2)))) t := by
  have h :=
    (((Real.hasStrictDerivAt_rpow_const_of_ne ht (-b - 1)).hasDerivAt.const_mul (-b)).const_mul a)
  convert h using 1
  all_goals ring_nf

theorem hasDerivAt_comp_scalingLaw_deriv
    {a b t : Real}
    {m' m'' : Real → Real}
    (ht : t ≠ 0)
    (hm : HasDerivAt m' (m'' (scalingLaw a b t)) (scalingLaw a b t)) :
    HasDerivAt
      (fun t => m' (scalingLaw a b t) * (a * ((-b) * t ^ (-b - 1))))
      ((m'' (scalingLaw a b t) * (a * ((-b) * t ^ (-b - 1)))) *
          (a * ((-b) * t ^ (-b - 1))) +
        m' (scalingLaw a b t) * (a * ((-b) * ((-b - 1) * t ^ (-b - 2))))) t := by
  exact (hm.comp t (hasDerivAt_scalingLaw ht)).mul (hasDerivAt_scalingLaw_deriv ht)

theorem scalingLaw_pos_of_pos
    {a b t : Real}
    (ha : 0 < a)
    (ht : 0 < t) :
    0 < scalingLaw a b t := by
  rw [scalingLaw]
  exact mul_pos ha (Real.rpow_pos_of_pos ht (-b))

theorem scalingLaw_mem_Icc
    {a b t : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (ht : 1 ≤ t) :
    scalingLaw a b t ∈ Set.Icc 0 a := by
  constructor
  · have ht_pos : 0 < t := by linarith
    rw [scalingLaw]
    positivity
  · have hpow_le_one : t ^ (-b) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos ht
      linarith
    simp [scalingLaw]
    nlinarith

theorem scalingLaw_mem_Ioo
    {a b t : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (ht : 1 < t) :
    scalingLaw a b t ∈ Set.Ioo 0 a := by
  constructor
  · have ht_pos : 0 < t := by linarith
    rw [scalingLaw]
    positivity
  · have hpow_lt_one : t ^ (-b) < 1 := by
      apply Real.rpow_lt_one_of_one_lt_of_neg ht
      linarith
    simp [scalingLaw]
    nlinarith

theorem scalingLaw_le_a_of_one_le
    {a b t : Real}
    (ha : 0 ≤ a)
    (hb : 0 < b)
    (ht : 1 ≤ t) :
    scalingLaw a b t ≤ a := by
  rw [scalingLaw]
  have hpow_le : t ^ (-b) ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
  have hpow_nonneg : 0 ≤ t ^ (-b) := by
    positivity
  nlinarith

theorem scalingLaw_secondDeriv_factor
    {a b x M1 M2 : Real}
    (hx : 0 < x) :
    ((M2 * (a * ((-b) * x ^ (-b - 1)))) * (a * ((-b) * x ^ (-b - 1))) +
      M1 * (a * ((-b) * ((-b - 1) * x ^ (-b - 2))))) =
      a * b * x ^ (-b - 2) * (b * (a * x ^ (-b)) * M2 + (b + 1) * M1) := by
  have hpow : x ^ (-b - 1) = x ^ (-b - 2) * x := by
    rw [show -b - 1 = (-b - 2) + 1 by ring]
    rw [Real.rpow_add hx (-b - 2) 1]
    simp
  repeat rw [hpow]
  have hpow2 : x ^ (-b) = x ^ (-b - 2) * x ^ (2 : Real) := by
    rw [show -b = (-b - 2) + 2 by ring]
    rw [Real.rpow_add hx (-b - 2) 2]
    norm_num
  rw [hpow2]
  ring_nf
  norm_num

/--
A nonempty compact set of valid scaling-law parameters admits uniform coordinate
bounds with positive lower bounds for `a` and `b`, and an upper bound for `b`
strictly below one.
-/
theorem exists_scaling_param_bounds_of_isCompact
    {K : Set (Real × Real)}
    (hK : IsCompact K)
    (hne : K.Nonempty)
    (hvalid : K ⊆ {p | ValidScalingParams p.1 p.2}) :
    ∃ aMin aMax bMin bMax : Real,
      0 < aMin ∧ 0 < bMin ∧ bMax < 1 ∧
        ∀ p ∈ K, aMin ≤ p.1 ∧ p.1 ≤ aMax ∧ bMin ≤ p.2 ∧ p.2 ≤ bMax := by
  obtain ⟨paMin, hpaMin_mem, hpaMin⟩ :=
    hK.exists_isMinOn hne (continuous_fst.continuousOn : ContinuousOn Prod.fst K)
  obtain ⟨paMax, hpaMax_mem, hpaMax⟩ :=
    hK.exists_isMaxOn hne (continuous_fst.continuousOn : ContinuousOn Prod.fst K)
  obtain ⟨pbMin, hpbMin_mem, hpbMin⟩ :=
    hK.exists_isMinOn hne (continuous_snd.continuousOn : ContinuousOn Prod.snd K)
  obtain ⟨pbMax, hpbMax_mem, hpbMax⟩ :=
    hK.exists_isMaxOn hne (continuous_snd.continuousOn : ContinuousOn Prod.snd K)
  refine ⟨paMin.1, paMax.1, pbMin.2, pbMax.2, ?_, ?_, ?_, ?_⟩
  · exact (hvalid hpaMin_mem).1
  · exact (hvalid hpbMin_mem).2.1
  · exact (hvalid hpbMax_mem).2.2
  · intro p hp
    exact ⟨isMinOn_iff.mp hpaMin p hp, isMaxOn_iff.mp hpaMax p hp,
      isMinOn_iff.mp hpbMin p hp, isMaxOn_iff.mp hpbMax p hp⟩

/--
If `γ = 1 / (bMax + 1)` and `b ≤ bMax`, then the exponent
`1 - γ * (b + 1)` used in the compact-uniform lower-growth proof is
nonnegative.
-/
theorem trial_exponent_nonneg_of_le_bMax
    {b bMax γ : Real}
    (hb : b ≤ bMax)
    (hbMax : -1 < bMax)
    (hγ : γ = 1 / (bMax + 1)) :
    0 ≤ 1 - γ * (b + 1) := by
  subst γ
  have hden : 0 < bMax + 1 := by linarith
  rw [show 1 - (1 / (bMax + 1)) * (b + 1) = (bMax - b) / (bMax + 1) by
    field_simp [ne_of_gt hden]
    ring]
  exact div_nonneg (sub_nonneg.mpr hb) hden.le

end MLRM
