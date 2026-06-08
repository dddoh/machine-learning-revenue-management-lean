import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import MLRM.Oracle.ContinuousProfit.Optimizers

/-!
# Trial points for continuous oracle asymptotics
-/

noncomputable section

open Filter Topology

namespace MLRM.Oracle

/-! ## Trial-point algebra -/

theorem trial_power_main_term
    {b C T : Real}
    (hC : 0 ≤ C)
    (hT : 0 < T)
    (hb : b ≠ -1) :
    T * (C * T ^ (1 / (b + 1 : Real))) ^ (-b - 1) = C ^ (-b - 1) := by
  have hb1 : b + 1 ≠ 0 := by
    simpa [sub_eq_add_neg] using sub_ne_zero.mpr hb
  have hpow :
      (C * T ^ (1 / (b + 1 : Real))) ^ (-b - 1) =
        C ^ (-b - 1) * (T ^ (1 / (b + 1 : Real))) ^ (-b - 1) := by
    rw [Real.mul_rpow hC (Real.rpow_nonneg (le_of_lt hT) _)]
  rw [hpow]
  have hTpow :
      (T ^ (1 / (b + 1 : Real))) ^ (-b - 1) = T⁻¹ := by
    rw [← Real.rpow_mul (le_of_lt hT) (1 / (b + 1 : Real)) (-b - 1)]
    have hcoef : (1 / (b + 1 : Real)) * (-b - 1) = -1 := by
      have : -b - 1 = -(b + 1) := by ring
      rw [this]
      field_simp [hb1]
    rw [hcoef, Real.rpow_neg (le_of_lt hT) 1, Real.rpow_one]
  rw [hTpow]
  field_simp [ne_of_gt hT]

/--
Generic power identity for a sublinear trial point.  The fixed-parameter
asymptotic identity `trial_power_main_term` is the special case
`γ = 1 / (b + 1)`.
-/
theorem trial_power_main_term_general
    {b C γ T : Real}
    (hC : 0 ≤ C)
    (hT : 0 < T) :
    T * (C * T ^ γ) ^ (-b - 1) =
      C ^ (-b - 1) * T ^ (1 - γ * (b + 1)) := by
  have hTpow_nonneg : 0 ≤ T ^ γ := Real.rpow_nonneg hT.le _
  calc
    T * (C * T ^ γ) ^ (-b - 1)
        = T * (C ^ (-b - 1) * (T ^ γ) ^ (-b - 1)) := by
          rw [Real.mul_rpow hC hTpow_nonneg]
    _ = C ^ (-b - 1) * (T * (T ^ γ) ^ (-b - 1)) := by ring
    _ = C ^ (-b - 1) * (T * T ^ (γ * (-b - 1))) := by
          rw [← Real.rpow_mul hT.le γ (-b - 1)]
    _ = C ^ (-b - 1) * (T ^ (1 : Real) * T ^ (γ * (-b - 1))) := by
          rw [Real.rpow_one]
    _ = C ^ (-b - 1) * T ^ ((1 : Real) + γ * (-b - 1)) := by
          rw [← Real.rpow_add hT 1 (γ * (-b - 1))]
    _ = C ^ (-b - 1) * T ^ (1 - γ * (b + 1)) := by
          ring_nf

theorem trial_ratio_term
    {b C T : Real}
    (hT : 0 < T)
    (hb : b ≠ -1) :
    (C * T ^ (1 / (b + 1 : Real))) / T = C * T ^ (-b / (b + 1 : Real)) := by
  have hb1 : b + 1 ≠ 0 := by
    simpa [sub_eq_add_neg] using sub_ne_zero.mpr hb
  have hneg1 : T⁻¹ = T ^ (-1 : Real) := by
    rw [Real.rpow_neg (le_of_lt hT) (1 : Real), Real.rpow_one]
  calc
    (C * T ^ (1 / (b + 1 : Real))) / T = C * T ^ (1 / (b + 1 : Real)) * T⁻¹ := by
      ring
    _ = C * (T ^ (1 / (b + 1 : Real)) * T ^ (-1 : Real)) := by
      rw [hneg1]
      ring
    _ = C * T ^ ((1 / (b + 1 : Real)) + (-1 : Real)) := by
      rw [← Real.rpow_add hT (1 / (b + 1 : Real)) (-1)]
    _ = C * T ^ (-b / (b + 1 : Real)) := by
      congr 1
      field_simp [hb1]
      ring_nf

theorem trial_scaling_term
    {b C T : Real}
    (hC : 0 < C)
    (hT : 0 < T)
    (hb : b ≠ -1) :
    T * (C * T ^ (1 / (b + 1 : Real))) ^ (-b) =
      C ^ (-b) * T ^ (1 / (b + 1 : Real)) := by
  have hmain := trial_power_main_term (b := b) (C := C) (T := T) (show 0 ≤ C by linarith) hT hb
  have hsplit :
      T * (C * T ^ (1 / (b + 1 : Real))) ^ (-b) =
        (C * T ^ (1 / (b + 1 : Real))) *
          (T * (C * T ^ (1 / (b + 1 : Real))) ^ (-b - 1)) := by
    have hpow :
        (C * T ^ (1 / (b + 1 : Real))) ^ (-b) =
          (C * T ^ (1 / (b + 1 : Real))) *
            (C * T ^ (1 / (b + 1 : Real))) ^ (-b - 1) := by
      have htrial_pos : 0 < C * T ^ (1 / (b + 1 : Real)) := by positivity
      rw [show -b = 1 + (-b - 1) by ring, Real.rpow_add htrial_pos]
      simp
    rw [hpow]
    ring
  rw [hsplit, hmain]
  have hCpow : C * C ^ (-b - 1) = C ^ (-b) := by
    simpa using (Real.rpow_add hC 1 (-b - 1)).symm
  calc
    C * T ^ (1 / (b + 1 : Real)) * C ^ (-b - 1)
        = (C * C ^ (-b - 1)) * T ^ (1 / (b + 1 : Real)) := by ring
    _ = C ^ (-b) * T ^ (1 / (b + 1 : Real)) := by rw [hCpow]

theorem scalingLaw_trial_eq
    {a b C T : Real}
    (hC : 0 < C)
    (hT : 0 < T)
    (hb : b ≠ -1) :
    scalingLaw a b (C * T ^ (1 / (b + 1 : Real))) =
      a * C ^ (-b : Real) * T ^ (-b / (b + 1 : Real)) := by
  have hmain := trial_scaling_term (b := b) (C := C) (T := T) hC hT hb
  have hTne : T ≠ 0 := ne_of_gt hT
  calc
    scalingLaw a b (C * T ^ (1 / (b + 1 : Real)))
        = (a * (T * (C * T ^ (1 / (b + 1 : Real))) ^ (-b : Real))) / T := by
          simp [scalingLaw]
          field_simp [hTne]
    _ = (a * (C ^ (-b : Real) * T ^ (1 / (b + 1 : Real)))) / T := by rw [hmain]
    _ = (a * C ^ (-b : Real) * T ^ (1 / (b + 1 : Real))) / T := by ring
    _ = a * C ^ (-b : Real) * T ^ (-b / (b + 1 : Real)) := by
      rw [trial_ratio_term (b := b) (C := a * C ^ (-b : Real)) (T := T) hT hb]

/-- A sublinear power trial point uses a vanishing fraction of the horizon. -/
theorem tendsto_power_trial_point_div_horizon_zero
    {C γ : Real}
    (hγlt : γ < 1) :
    Tendsto (fun T : Real => (C * T ^ γ) / T) atTop (𝓝 0) := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγlt
  have hsmall : Tendsto (fun T : Real => C * T ^ (γ - 1)) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg, add_comm] using (tendsto_rpow_neg_atTop hpos).const_mul C
  have hEq :
      (fun T : Real => (C * T ^ γ) / T) =ᶠ[atTop] fun T : Real => C * T ^ (γ - 1) := by
    filter_upwards [Ioi_mem_atTop (0 : Real)] with T hT
    have hTne : T ≠ 0 := ne_of_gt hT
    calc
      (C * T ^ γ) / T = C * (T ^ γ * T⁻¹) := by field_simp [hTne]
      _ = C * (T ^ γ * T ^ (-1 : Real)) := by
        rw [Real.rpow_neg (le_of_lt hT) (1 : Real), Real.rpow_one]
      _ = C * T ^ (γ - 1) := by
        rw [← Real.rpow_add hT γ (-1)]
        ring_nf
  exact hsmall.congr' hEq.symm

theorem oracleFOC_trial_eq
    {m' : Real → Real}
    {a b c C T : Real}
    (hC : 0 ≤ C)
    (hT : 0 < T)
    (hb : 0 < b) :
    oracleFOC m' a b c T (C * T ^ (1 / (b + 1 : Real))) =
      -c +
        a * b * (1 - C * T ^ (-(b / (b + 1 : Real)))) * C ^ (-b - 1) *
          (-m' (scalingLaw a b (C * T ^ (1 / (b + 1 : Real))))) := by
  have hb_ne : b ≠ -1 := by linarith
  have hmain :
      T * (C * T ^ (1 / (b + 1 : Real))) ^ (-b - 1) = C ^ (-b - 1) := by
    exact trial_power_main_term (b := b) (C := C) (T := T) hC hT hb_ne
  have hratio :
      (C * T ^ (1 / (b + 1 : Real))) / T = C * T ^ (-b / (b + 1 : Real)) := by
    exact trial_ratio_term (b := b) (C := C) (T := T) hT hb_ne
  have hTne : T ≠ 0 := ne_of_gt hT
  calc
    oracleFOC m' a b c T (C * T ^ (1 / (b + 1 : Real)))
        = -c + a * b * (T - C * T ^ (1 / (b + 1 : Real))) *
            (C * T ^ (1 / (b + 1 : Real))) ^ (-b - 1) *
            (-m' (scalingLaw a b (C * T ^ (1 / (b + 1 : Real))))) := by
          simp [oracleFOC]
          ring
    _ = -c + a * b *
          (((T - C * T ^ (1 / (b + 1 : Real))) / T) *
            (T * (C * T ^ (1 / (b + 1 : Real))) ^ (-b - 1))) *
          (-m' (scalingLaw a b (C * T ^ (1 / (b + 1 : Real))))) := by
          congr 2
          field_simp [hTne]
    _ = -c + a * b *
          (((T - C * T ^ (1 / (b + 1 : Real))) / T) * C ^ (-b - 1)) *
          (-m' (scalingLaw a b (C * T ^ (1 / (b + 1 : Real))))) := by
          rw [hmain]
    _ = -c + a * b * (1 - C * T ^ (-(b / (b + 1 : Real)))) * C ^ (-b - 1) *
          (-m' (scalingLaw a b (C * T ^ (1 / (b + 1 : Real))))) := by
          have hsplit :
              ((T - C * T ^ (1 / (b + 1 : Real))) / T) =
                1 - C * T ^ (-b / (b + 1 : Real)) := by
            rw [sub_div, div_self hTne, hratio]
          rw [hsplit]
          simp [neg_div, mul_assoc, mul_left_comm, mul_comm]

theorem eventually_trial_point_mem_Ioo
    {b C : Real}
    (hC : 0 < C)
    (hb : 0 < b) :
    ∀ᶠ T : Real in atTop,
      C * T ^ (1 / (b + 1 : Real)) ∈ Set.Ioo (1 : Real) T := by
  have hγpos : 0 < 1 / (b + 1 : Real) := by positivity
  have htrial_atTop :
      Tendsto (fun T : Real => C * T ^ (1 / (b + 1 : Real))) atTop atTop := by
    exact (tendsto_rpow_atTop hγpos).const_mul_atTop hC
  have hleft :
      ∀ᶠ T : Real in atTop, 1 < C * T ^ (1 / (b + 1 : Real)) :=
    htrial_atTop.eventually (eventually_gt_atTop (1 : Real))
  have hratio :
      Tendsto (fun T : Real => (C * T ^ (1 / (b + 1 : Real))) / T) atTop (𝓝 0) := by
    have hγlt : 1 / (b + 1 : Real) < 1 := by
      have hden : 0 < b + 1 := by linarith
      rw [div_lt_iff₀ hden]
      linarith
    exact tendsto_power_trial_point_div_horizon_zero (C := C) hγlt
  have hratio_lt :
      ∀ᶠ T : Real in atTop, (C * T ^ (1 / (b + 1 : Real))) / T < 1 :=
    Filter.Tendsto.eventually_lt_const zero_lt_one hratio
  filter_upwards [hleft, hratio_lt, Ioi_mem_atTop (0 : Real)] with T hleftT hratioT hT
  constructor
  · exact hleftT
  · simpa using (div_lt_iff₀ hT).mp hratioT

/--
A sublinear positive power trial point eventually lies inside the continuous
horizon interval.
-/
theorem eventually_power_trial_point_mem_Ioo
    {C γ : Real}
    (hC : 0 < C)
    (hγpos : 0 < γ)
    (hγlt : γ < 1) :
    ∀ᶠ T : Real in atTop, C * T ^ γ ∈ Set.Ioo (1 : Real) T := by
  have htrial_atTop : Tendsto (fun T : Real => C * T ^ γ) atTop atTop := by
    exact (tendsto_rpow_atTop hγpos).const_mul_atTop hC
  have hleft : ∀ᶠ T : Real in atTop, 1 < C * T ^ γ :=
    htrial_atTop.eventually (eventually_gt_atTop (1 : Real))
  have hratio : Tendsto (fun T : Real => (C * T ^ γ) / T) atTop (𝓝 0) :=
    tendsto_power_trial_point_div_horizon_zero (C := C) hγlt
  have hratio_lt : ∀ᶠ T : Real in atTop, (C * T ^ γ) / T < 1 :=
    Filter.Tendsto.eventually_lt_const zero_lt_one hratio
  filter_upwards [hleft, hratio_lt, Ioi_mem_atTop (0 : Real)] with T hleftT hratioT hT
  exact ⟨hleftT, by simpa using (div_lt_iff₀ hT).mp hratioT⟩

/--
Threshold form of `eventually_power_trial_point_mem_Ioo`, convenient for
uniform-parameter statements where the trial point does not depend on the
parameter itself.
-/
theorem exists_threshold_power_trial_point_mem_Ioo
    {K : Set (Real × Real)}
    {C γ : Real}
    (hC : 0 < C)
    (hγpos : 0 < γ)
    (hγlt : γ < 1) :
    ∃ T0 : Real,
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K → T0 ≤ T →
        C * T ^ γ ∈ Set.Ioo (1 : Real) T := by
  rcases Filter.eventually_atTop.mp
      (eventually_power_trial_point_mem_Ioo (C := C) (γ := γ) hC hγpos hγlt) with
    ⟨T0, hT0⟩
  exact ⟨T0, by intro a b T _hp hT; exact hT0 T hT⟩

/-- A sublinear positive power trial point is eventually at most half the horizon. -/
theorem exists_threshold_power_trial_point_le_half_horizon
    {K : Set (Real × Real)}
    {C γ : Real}
    (_hC : 0 < C)
    (_hγpos : 0 < γ)
    (hγlt : γ < 1) :
    ∃ T0 : Real,
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K → T0 ≤ T →
        C * T ^ γ ≤ T / 2 := by
  have hratio : Tendsto (fun T : Real => (C * T ^ γ) / T) atTop (𝓝 0) :=
    tendsto_power_trial_point_div_horizon_zero (C := C) hγlt
  have hratio_lt :
      ∀ᶠ T : Real in atTop, (C * T ^ γ) / T < (1 / 2 : Real) :=
    Filter.Tendsto.eventually_lt_const (by norm_num) hratio
  rcases Filter.eventually_atTop.mp hratio_lt with ⟨T0, hT0⟩
  refine ⟨max 1 T0, ?_⟩
  intro a b T _hp hT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left (1 : Real) T0) hT)
  have hT0_le : T0 ≤ T := le_trans (le_max_right (1 : Real) T0) hT
  have hlt := hT0 T hT0_le
  have hmul : C * T ^ γ < T * (1 / 2 : Real) := by
    simpa [mul_comm] using (div_lt_iff₀ hT_pos).mp hlt
  linarith

theorem eventually_one_term_trial_points_mem_Ioo
    {m' : Real → Real}
    {a b c ε : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hc : 0 < c)
    (hm0 : m' 0 < 0)
    (hε : 0 < ε)
    (hεltA : ε < ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real))) :
    ∀ᶠ T : Real in atTop,
      (((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) - ε) *
          T ^ (1 / (b + 1 : Real)) ∈ Set.Ioo (1 : Real) T ∧
        (((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) + ε) *
          T ^ (1 / (b + 1 : Real)) ∈ Set.Ioo (1 : Real) T := by
  let A : Real := ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real))
  have hApos : 0 < A := by
    dsimp [A]
    have hm0pos : 0 < -m' 0 := by linarith
    positivity
  have hlow_pos : 0 < A - ε := by linarith
  have hup_pos : 0 < A + ε := by linarith
  exact
    (eventually_trial_point_mem_Ioo (b := b) (C := A - ε) hlow_pos hb).and
      (eventually_trial_point_mem_Ioo (b := b) (C := A + ε) hup_pos hb)

/-! ## Trial-point FOC signs -/

theorem trial_limit_pos_of_lt_asymptoticConstant
    {m' : Real → Real}
    {a b c C : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hc : 0 < c)
    (hm0 : m' 0 < 0)
    (hC : 0 < C)
    (hCA : C < ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real))) :
    0 < -c + a * b * C ^ (-b - 1) * (-m' 0) := by
  let A : Real := ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real))
  have hb1 : b + 1 ≠ 0 := by linarith
  have hm0pos : 0 < -m' 0 := by linarith
  have hpowlt : C ^ (b + 1) < A ^ (b + 1) := by
    exact Real.rpow_lt_rpow (le_of_lt hC) hCA (by linarith)
  have hAeq : A ^ (b + 1) = (a * b * (-m' 0)) / c := by
    dsimp [A]
    rw [← Real.rpow_mul
      (show 0 ≤ (a * b * (-m' 0)) / c by positivity) (1 / (b + 1 : Real)) (b + 1)]
    have hcoef : (1 / (b + 1 : Real)) * (b + 1) = 1 := by
      field_simp [hb1]
    rw [hcoef, Real.rpow_one]
  have hpowlt' : C ^ (b + 1) < (a * b * (-m' 0)) / c := by
    simpa [hAeq] using hpowlt
  have hmul : c * C ^ (b + 1) < a * b * (-m' 0) := by
    have htmp := mul_lt_mul_of_pos_left hpowlt' hc
    have hrhs : c * ((a * b * (-m' 0)) / c) = a * b * (-m' 0) := by
      field_simp [hc.ne']
    calc
      c * C ^ (b + 1) < c * ((a * b * (-m' 0)) / c) := htmp
      _ = a * b * (-m' 0) := hrhs
  have hCpow_pos : 0 < C ^ (b + 1) := by positivity
  have hdiv : c < (a * b * (-m' 0)) / (C ^ (b + 1)) := by
    exact (lt_div_iff₀ hCpow_pos).2 hmul
  have hpow_neg : C ^ (-b - 1 : Real) = (C ^ (b + 1))⁻¹ := by
    rw [show -b - 1 = -(b + 1 : Real) by ring, Real.rpow_neg (le_of_lt hC)]
  have hmain : c < a * b * C ^ (-b - 1) * (-m' 0) := by
    calc
      c < a * b * (-m' 0) * (C ^ (b + 1))⁻¹ := by
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
      _ = a * b * C ^ (-b - 1) * (-m' 0) := by
        rw [hpow_neg]
        ring
  nlinarith

theorem trial_limit_neg_of_gt_asymptoticConstant
    {m' : Real → Real}
    {a b c C : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hc : 0 < c)
    (hm0 : m' 0 < 0)
    (hC : 0 < C)
    (hAC : ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) < C) :
    -c + a * b * C ^ (-b - 1) * (-m' 0) < 0 := by
  let A : Real := ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real))
  have hb1 : b + 1 ≠ 0 := by linarith
  have hm0pos : 0 < -m' 0 := by linarith
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  have hpowlt : A ^ (b + 1) < C ^ (b + 1) := by
    exact Real.rpow_lt_rpow hA_nonneg hAC (by linarith)
  have hAeq : A ^ (b + 1) = (a * b * (-m' 0)) / c := by
    dsimp [A]
    rw [← Real.rpow_mul
      (show 0 ≤ (a * b * (-m' 0)) / c by positivity) (1 / (b + 1 : Real)) (b + 1)]
    have hcoef : (1 / (b + 1 : Real)) * (b + 1) = 1 := by
      field_simp [hb1]
    rw [hcoef, Real.rpow_one]
  have hpowlt' : (a * b * (-m' 0)) / c < C ^ (b + 1) := by
    simpa [hAeq] using hpowlt
  have hmul : a * b * (-m' 0) < c * C ^ (b + 1) := by
    have htmp := mul_lt_mul_of_pos_left hpowlt' hc
    have hlhs : c * ((a * b * (-m' 0)) / c) = a * b * (-m' 0) := by
      field_simp [hc.ne']
    calc
      a * b * (-m' 0) = c * ((a * b * (-m' 0)) / c) := by
        symm
        exact hlhs
      _ < c * C ^ (b + 1) := htmp
  have hCpow_pos : 0 < C ^ (b + 1) := by positivity
  have hdiv : (a * b * (-m' 0)) / (C ^ (b + 1)) < c := by
    exact (div_lt_iff₀ hCpow_pos).2 hmul
  have hpow_neg : C ^ (-b - 1 : Real) = (C ^ (b + 1))⁻¹ := by
    rw [show -b - 1 = -(b + 1 : Real) by ring, Real.rpow_neg (le_of_lt hC)]
  have hmain : a * b * C ^ (-b - 1) * (-m' 0) < c := by
    calc
      a * b * C ^ (-b - 1) * (-m' 0)
          = a * b * (-m' 0) * (C ^ (b + 1))⁻¹ := by
            rw [hpow_neg]
            ring
      _ < c := by
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  nlinarith

theorem tendsto_oracleFOC_trial_atTop
    {m' : Real → Real}
    {a b c C : Real}
    (hm'_cont_zero : ContinuousWithinAt m' (Set.Ici (0 : Real)) 0)
    (ha : 0 < a)
    (hC : 0 < C)
    (hb : 0 < b) :
    Tendsto (fun T : Real => oracleFOC m' a b c T (C * T ^ (1 / (b + 1 : Real))))
      atTop (𝓝 (-c + a * b * C ^ (-b - 1) * (-m' 0))) := by
  have hβ : 0 < b / (b + 1 : Real) := by positivity
  have hpow :
      Tendsto (fun T : Real => T ^ (-b / (b + 1 : Real))) atTop (𝓝 0) := by
    simpa [neg_div] using tendsto_rpow_neg_atTop hβ
  have hone_minus :
      Tendsto (fun T : Real => 1 - C * T ^ (-b / (b + 1 : Real))) atTop (𝓝 1) := by
    have hmul0 : Tendsto (fun T : Real => C * T ^ (-b / (b + 1 : Real))) atTop (𝓝 0) := by
      simpa using hpow.const_mul C
    simpa using (tendsto_const_nhds.sub hmul0)
  have hscale :
      Tendsto (fun T : Real => scalingLaw a b (C * T ^ (1 / (b + 1 : Real)))) atTop (𝓝 0) := by
    have hb_ne : b ≠ -1 := by linarith
    have hscale_eq :
        (fun T : Real => scalingLaw a b (C * T ^ (1 / (b + 1 : Real)))) =ᶠ[atTop]
          fun T : Real => a * C ^ (-b : Real) * T ^ (-b / (b + 1 : Real)) := by
      filter_upwards [Ioi_mem_atTop (0 : Real)] with T hT
      exact scalingLaw_trial_eq (a := a) (b := b) (C := C) (T := T) hC hT hb_ne
    have hmul :
        Tendsto
          (fun T : Real => a * C ^ (-b : Real) * T ^ (-b / (b + 1 : Real)))
          atTop (𝓝 0) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hpow.mul_const (a * C ^ (-b : Real))
    exact hmul.congr' hscale_eq.symm
  have hscale_within :
      Tendsto (fun T : Real => scalingLaw a b (C * T ^ (1 / (b + 1 : Real))))
        atTop (𝓝[Set.Ici (0 : Real)] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hscale, ?_⟩
    filter_upwards [Ioi_mem_atTop (0 : Real)] with T hT
    have htrial_pos : 0 < C * T ^ (1 / (b + 1 : Real)) := by
      exact mul_pos hC (Real.rpow_pos_of_pos hT _)
    exact Set.mem_Ici.mpr
      (le_of_lt (scalingLaw_pos_of_pos ha htrial_pos))
  have hmtrial :
      Tendsto (fun T : Real => -m' (scalingLaw a b (C * T ^ (1 / (b + 1 : Real)))))
        atTop (𝓝 (-m' 0)) := by
    exact ((hm'_cont_zero.tendsto.comp hscale_within).neg)
  have hprod :
      Tendsto
          (fun T : Real =>
            (1 - C * T ^ (-b / (b + 1 : Real))) *
              (-m' (scalingLaw a b (C * T ^ (1 / (b + 1 : Real)))))) atTop
          (𝓝 (1 * (-m' 0))) := by
    exact hone_minus.mul hmtrial
  have hscaled :
      Tendsto
          (fun T : Real =>
            (a * b * C ^ (-b - 1)) *
              ((1 - C * T ^ (-b / (b + 1 : Real))) *
                (-m' (scalingLaw a b (C * T ^ (1 / (b + 1 : Real))))))) atTop
          (𝓝 ((a * b * C ^ (-b - 1)) * (1 * (-m' 0)))) := by
    exact hprod.const_mul (a * b * C ^ (-b - 1))
  have hsum :
      Tendsto
          (fun T : Real =>
            -c +
              (a * b * C ^ (-b - 1)) *
                ((1 - C * T ^ (-b / (b + 1 : Real))) *
                  (-m' (scalingLaw a b (C * T ^ (1 / (b + 1 : Real))))))) atTop
          (𝓝 (-c + (a * b * C ^ (-b - 1)) * (1 * (-m' 0)))) := by
    exact tendsto_const_nhds.add hscaled
  have hEq :
      (fun T : Real =>
        -c +
          (a * b * C ^ (-b - 1)) *
            ((1 - C * T ^ (-b / (b + 1 : Real))) *
              (-m' (scalingLaw a b (C * T ^ (1 / (b + 1 : Real))))))) =ᶠ[atTop]
        fun T : Real => oracleFOC m' a b c T (C * T ^ (1 / (b + 1 : Real))) := by
    filter_upwards [Ioi_mem_atTop (0 : Real)] with T hT
    rw [oracleFOC_trial_eq (a := a) (b := b) (c := c) (C := C) (T := T) (m' := m')
      (show 0 ≤ C by linarith) hT hb]
    ring_nf
  exact Filter.Tendsto.congr' hEq (by simpa [mul_assoc, mul_left_comm, mul_comm] using hsum)

theorem eventually_oracleFOC_trial_pos_of_lt_asymptoticConstant
    {m' : Real → Real}
    {a b c C : Real}
    (hm'_cont_zero : ContinuousWithinAt m' (Set.Ici (0 : Real)) 0)
    (ha : 0 < a)
    (hb : 0 < b)
    (hc : 0 < c)
    (hm0 : m' 0 < 0)
    (hC : 0 < C)
    (hCA : C < ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real))) :
    ∀ᶠ T : Real in atTop, 0 < oracleFOC m' a b c T (C * T ^ (1 / (b + 1 : Real))) := by
  have hlimit :
      0 < -c + a * b * C ^ (-b - 1) * (-m' 0) := by
    exact trial_limit_pos_of_lt_asymptoticConstant (a := a) (b := b) (c := c) (C := C)
      ha hb hc hm0 hC hCA
  exact Filter.Tendsto.eventually_const_lt hlimit
    (tendsto_oracleFOC_trial_atTop (m' := m') (a := a) (b := b) (c := c) (C := C)
      hm'_cont_zero ha hC hb)

theorem eventually_oracleFOC_trial_neg_of_gt_asymptoticConstant
    {m' : Real → Real}
    {a b c C : Real}
    (hm'_cont_zero : ContinuousWithinAt m' (Set.Ici (0 : Real)) 0)
    (ha : 0 < a)
    (hb : 0 < b)
    (hc : 0 < c)
    (hm0 : m' 0 < 0)
    (hC : 0 < C)
    (hAC : ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) < C) :
    ∀ᶠ T : Real in atTop, oracleFOC m' a b c T (C * T ^ (1 / (b + 1 : Real))) < 0 := by
  have hlimit :
      -c + a * b * C ^ (-b - 1) * (-m' 0) < 0 := by
    exact trial_limit_neg_of_gt_asymptoticConstant (a := a) (b := b) (c := c) (C := C)
      ha hb hc hm0 hC hAC
  exact Filter.Tendsto.eventually_lt_const hlimit
    (tendsto_oracleFOC_trial_atTop (m' := m') (a := a) (b := b) (c := c) (C := C)
      hm'_cont_zero ha hC hb)

end MLRM.Oracle
