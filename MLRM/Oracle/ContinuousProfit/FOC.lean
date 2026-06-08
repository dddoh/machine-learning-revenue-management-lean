import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic
import MLRM.Oracle.ContinuousProfit.Calculus

/-!
# First-order condition calculus

This file contains algebraic, parameter-derivative, and local-smoothness facts
for the continuous oracle first-order condition.
-/

noncomputable section

open Filter Topology

namespace MLRM.Oracle

/-! ## FOC algebra -/

theorem oracleFOC_eq_neg_cost_add_deriv_comp
    {m m' : Real → Real}
    {a b c T t : Real}
    (ht : 1 ≤ t)
    (hm_deriv : HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t)) :
    oracleFOC m' a b c T t =
      -c + (T - t) * deriv (fun u => m (scalingLaw a b u)) t := by
  have ht_ne : t ≠ 0 := by linarith
  have h_comp : HasDerivAt
      (fun u => m (scalingLaw a b u))
      (m' (scalingLaw a b t) * (a * ((-b) * t ^ (-b - 1)))) t := by
    exact hm_deriv.comp t (MLRM.hasDerivAt_scalingLaw (a := a) (b := b) (t := t) ht_ne)
  rw [h_comp.deriv]
  simp [oracleFOC, scalingLaw]
  ring

theorem oracleFOC_right
    {m' : Real → Real}
    {a b c T : Real} :
    oracleFOC m' a b c T T = -c := by
  simp [oracleFOC]

theorem oracleFOC_left
    {m' : Real → Real}
    {a b c T : Real} :
    oracleFOC m' a b c T 1 = -c - a * b * (T - 1) * m' a := by
  simp [oracleFOC, scalingLaw]

theorem continuousOn_oracleFOC
    {m' : Real → Real}
    (hm'_cont : Continuous m')
    {a b c T : Real}
    (_hT : 1 ≤ T) :
    ContinuousOn (oracleFOC m' a b c T) (Set.Icc 1 T) := by
  have h_scaling : ContinuousOn (fun t => scalingLaw a b t) (Set.Icc 1 T) := by
    intro x hx
    have hx_pos : 0 < x := by
      linarith [hx.1]
    exact
      (MLRM.hasDerivAt_scalingLaw (a := a) (b := b) (t := x)
        (ne_of_gt hx_pos)).continuousAt.continuousWithinAt
  have h_tpow : ContinuousOn (fun t => t ^ (-b - 1)) (Set.Icc 1 T) := by
    intro x hx
    have hx_pos : 0 < x := by
      linarith [hx.1]
    exact (Real.continuousAt_rpow_const x (-b - 1) (Or.inl (ne_of_gt hx_pos))).continuousWithinAt
  have h_linear : ContinuousOn (fun t => T - t) (Set.Icc 1 T) := by
    exact (continuous_const.sub continuous_id).continuousOn
  have h_m' : ContinuousOn (fun t => m' (scalingLaw a b t)) (Set.Icc 1 T) := by
    intro x hx
    have hx_pos : 0 < x := by
      linarith [hx.1]
    exact (continuousAt_comp_scalingLaw hm'_cont (a := a) (b := b) (t := x) hx_pos).continuousWithinAt
  have h_prod : ContinuousOn (fun t => a * b * (T - t) * t ^ (-b - 1) * m' (scalingLaw a b t)) (Set.Icc 1 T) := by
    exact (((continuousOn_const.mul continuousOn_const).mul h_linear).mul h_tpow).mul h_m'
  have h_total : ContinuousOn
      (fun t => -c - a * b * (T - t) * t ^ (-b - 1) * m' (scalingLaw a b t))
      (Set.Icc 1 T) := by
    exact continuousOn_const.sub h_prod
  simpa [oracleFOC] using h_total

theorem continuousOn_oracleFOC_of_continuousAt_pos
    {m' : Real → Real}
    (hm'_cont_at : ∀ v, 0 < v → ContinuousAt m' v)
    {a b c T : Real}
    (ha : 0 < a)
    (_hT : 1 ≤ T) :
    ContinuousOn (oracleFOC m' a b c T) (Set.Icc 1 T) := by
  have h_scaling : ContinuousOn (fun t => scalingLaw a b t) (Set.Icc 1 T) := by
    intro x hx
    have hx_pos : 0 < x := by
      linarith [hx.1]
    exact
      (MLRM.hasDerivAt_scalingLaw (a := a) (b := b) (t := x)
        (ne_of_gt hx_pos)).continuousAt.continuousWithinAt
  have h_tpow : ContinuousOn (fun t => t ^ (-b - 1)) (Set.Icc 1 T) := by
    intro x hx
    have hx_pos : 0 < x := by
      linarith [hx.1]
    exact (Real.continuousAt_rpow_const x (-b - 1) (Or.inl (ne_of_gt hx_pos))).continuousWithinAt
  have h_linear : ContinuousOn (fun t => T - t) (Set.Icc 1 T) := by
    exact (continuous_const.sub continuous_id).continuousOn
  have h_m' : ContinuousOn (fun t => m' (scalingLaw a b t)) (Set.Icc 1 T) := by
    intro x hx
    have hx_pos : 0 < x := by
      linarith [hx.1]
    exact
      ((hm'_cont_at (scalingLaw a b x) (scalingLaw_pos_of_pos ha hx_pos)).comp
        (MLRM.hasDerivAt_scalingLaw (a := a) (b := b) (t := x)
          (ne_of_gt hx_pos)).continuousAt).continuousWithinAt
  have h_prod : ContinuousOn
      (fun t => a * b * (T - t) * t ^ (-b - 1) * m' (scalingLaw a b t))
      (Set.Icc 1 T) := by
    exact (((continuousOn_const.mul continuousOn_const).mul h_linear).mul h_tpow).mul h_m'
  have h_total : ContinuousOn
      (fun t => -c - a * b * (T - t) * t ^ (-b - 1) * m' (scalingLaw a b t))
      (Set.Icc 1 T) := by
    exact continuousOn_const.sub h_prod
  simpa [oracleFOC] using h_total

/-! ## Parameter derivatives -/

theorem hasDerivAt_oracleFOC_in_b
    {m' m'' : Real → Real}
    {a b c T t : Real}
    (ht : 0 < t)
    (hm_deriv2 : HasDerivAt m' (m'' (scalingLaw a b t)) (scalingLaw a b t)) :
    HasDerivAt (fun x => oracleFOC m' a x c T t)
      (-(a * (T - t) *
          (((t ^ (-b - 1) + b * (((-Real.log t) * t ^ (-b - 1)))) * m' (scalingLaw a b t)) +
            (b * t ^ (-b - 1)) * (m'' (scalingLaw a b t) * (a * (-(Real.log t) * t ^ (-b))))))) b := by
  have hpow : HasDerivAt (fun x => t ^ (-x - 1)) ((-Real.log t) * t ^ (-b - 1)) b := by
    have h1 : HasDerivAt (fun x => -(x + 1) * Real.log t) (-Real.log t) b := by
      convert (((hasDerivAt_id b).add_const 1).neg.mul_const (Real.log t)) using 1
      ring
    have h2 : HasDerivAt (fun x => Real.exp (-(x + 1) * Real.log t))
      (Real.exp (-(b + 1) * Real.log t) * (-Real.log t)) b := by
      exact (Real.hasDerivAt_exp (-(b + 1) * Real.log t)).comp b h1
    have hexp : (fun x => t ^ (-x - 1)) = fun x => Real.exp (-(x + 1) * Real.log t) := by
      ext x
      rw [Real.rpow_def_of_pos ht]
      congr 1
      ring
    rw [hexp]
    have hrepr : Real.exp (-(b + 1) * Real.log t) = t ^ (-b - 1) := by
      rw [Real.rpow_def_of_pos ht]
      congr 1
      ring
    rw [hrepr] at h2
    simpa [mul_assoc, mul_left_comm, mul_comm] using h2
  have hsc : HasDerivAt (fun x => scalingLaw a x t) (a * (-(Real.log t) * t ^ (-b))) b :=
    hasDerivAt_scalingLaw_in_b (a := a) (b := b) (t := t) ht
  have hmcomp : HasDerivAt (fun x => m' (scalingLaw a x t))
      (m'' (scalingLaw a b t) * (a * (-(Real.log t) * t ^ (-b)))) b := by
    exact hm_deriv2.comp b hsc
  have hbpow : HasDerivAt (fun x => x * t ^ (-x - 1))
      (t ^ (-b - 1) + b * (((-Real.log t) * t ^ (-b - 1)))) b := by
    simpa [mul_assoc] using (hasDerivAt_id b).mul hpow
  have hcore : HasDerivAt (fun x => x * t ^ (-x - 1) * m' (scalingLaw a x t))
      (((t ^ (-b - 1) + b * (((-Real.log t) * t ^ (-b - 1)))) * m' (scalingLaw a b t)) +
        (b * t ^ (-b - 1)) * (m'' (scalingLaw a b t) * (a * (-(Real.log t) * t ^ (-b))))) b := by
    convert hbpow.mul hmcomp using 1
  have hcoef : HasDerivAt (fun _ => (a * (T - t) : ℝ)) 0 b := by
    simpa using hasDerivAt_const b (a * (T - t) : ℝ)
  have hmul : HasDerivAt (fun x => -(a * (T - t) * (x * t ^ (-x - 1) * m' (scalingLaw a x t))))
      (-(a * (T - t) *
        (((t ^ (-b - 1) + b * (((-Real.log t) * t ^ (-b - 1)))) * m' (scalingLaw a b t)) +
          (b * t ^ (-b - 1)) * (m'' (scalingLaw a b t) * (a * (-(Real.log t) * t ^ (-b))))))) b := by
    simpa using (hcoef.mul hcore).neg
  convert (hasDerivAt_const b (-(c : ℝ))).add hmul using 1
  · ext x
    simp [oracleFOC, scalingLaw]
    ring
  · ring

theorem deriv_oracleFOC_in_b_eq_c_mul_log_correction_of_root
    {m' m'' : Real → Real}
    {a b c T t : Real}
    (hb : 0 < b)
    (ht : 1 < t)
    (ht_zero : oracleFOC m' a b c T t = 0)
    (hm'_neg : m' (scalingLaw a b t) < 0)
    (hm_deriv2 : HasDerivAt m' (m'' (scalingLaw a b t)) (scalingLaw a b t)) :
    deriv (fun x => oracleFOC m' a x c T t) b =
      c * ((1 / b : Real) - Real.log t -
        Real.log t * ((scalingLaw a b t * m'' (scalingLaw a b t)) / m' (scalingLaw a b t))) := by
  have ht_pos : 0 < t := lt_trans zero_lt_one ht
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hm'_ne : m' (scalingLaw a b t) ≠ 0 := ne_of_lt hm'_neg
  have hzero :
      a * b * (T - t) * t ^ (-b - 1) * m' (scalingLaw a b t) = -c := by
    dsimp [oracleFOC] at ht_zero
    linarith
  rw [(hasDerivAt_oracleFOC_in_b (a := a) (b := b) (c := c) (T := T) (t := t) ht_pos
    hm_deriv2).deriv]
  calc
    -(a * (T - t) *
        (((t ^ (-b - 1) + b * (((-Real.log t) * t ^ (-b - 1)))) * m' (scalingLaw a b t)) +
          (b * t ^ (-b - 1)) * (m'' (scalingLaw a b t) * (a * (-(Real.log t) * t ^ (-b)))))) =
      -(a * b * (T - t) * t ^ (-b - 1) * m' (scalingLaw a b t)) *
        (((1 / b : Real) - Real.log t) -
          Real.log t * ((scalingLaw a b t * m'' (scalingLaw a b t)) / m' (scalingLaw a b t))) := by
            have hs :
                a * (-(Real.log t) * t ^ (-b)) * m'' (scalingLaw a b t) =
                  -(Real.log t) * (scalingLaw a b t * m'' (scalingLaw a b t)) := by
              simp [scalingLaw, mul_assoc, mul_comm, mul_left_comm]
            have hs' :
                m'' (scalingLaw a b t) * (a * (-(Real.log t) * t ^ (-b))) =
                  -(Real.log t) * (scalingLaw a b t * m'' (scalingLaw a b t)) := by
              calc
                m'' (scalingLaw a b t) * (a * (-(Real.log t) * t ^ (-b)))
                    = a * (-(Real.log t) * t ^ (-b)) * m'' (scalingLaw a b t) := by ring
                _ = -(Real.log t) * (scalingLaw a b t * m'' (scalingLaw a b t)) := hs
            rw [hs']
            field_simp [hb_ne, hm'_ne]
            ring
    _ = -(a * b * (T - t) * t ^ (-b - 1) * m' (scalingLaw a b t)) *
        ((1 / b : Real) - Real.log t -
          Real.log t * ((scalingLaw a b t * m'' (scalingLaw a b t)) / m' (scalingLaw a b t))) := by
            ring
    _ = c * ((1 / b : Real) - Real.log t -
          Real.log t * ((scalingLaw a b t * m'' (scalingLaw a b t)) / m' (scalingLaw a b t))) := by
            rw [hzero]
            ring

theorem hasDerivAt_oracleFOC_in_a
    {m' m'' : Real → Real}
    {a b c T t : Real}
    (hm_deriv2 : HasDerivAt m' (m'' (scalingLaw a b t)) (scalingLaw a b t)) :
    HasDerivAt
      (fun x => oracleFOC m' x b c T t)
      (-(b * (T - t) * t ^ (-b - 1) *
          (m' (scalingLaw a b t) + a * (m'' (scalingLaw a b t) * t ^ (-b))))) a := by
  have h_scaling : HasDerivAt (fun x => scalingLaw x b t) (t ^ (-b)) a :=
    hasDerivAt_scalingLaw_in_a (a := a) (b := b) (t := t)
  have h_comp :
      HasDerivAt (fun x => m' (scalingLaw x b t)) (m'' (scalingLaw a b t) * t ^ (-b)) a := by
    exact hm_deriv2.comp a h_scaling
  have h_prod :
      HasDerivAt
        (fun x => x * m' (scalingLaw x b t))
        (m' (scalingLaw a b t) + a * (m'' (scalingLaw a b t) * t ^ (-b))) a := by
    simpa using (hasDerivAt_id a).mul h_comp
  have hconst :
      HasDerivAt (fun _ => (b * (T - t) * t ^ (-b - 1) : Real)) 0 a := by
    simpa using hasDerivAt_const a (b * (T - t) * t ^ (-b - 1) : Real)
  have hmul :
      HasDerivAt
        (fun x => (b * (T - t) * t ^ (-b - 1) : Real) * (x * m' (scalingLaw x b t)))
        ((b * (T - t) * t ^ (-b - 1) : Real) *
          (m' (scalingLaw a b t) + a * (m'' (scalingLaw a b t) * t ^ (-b)))) a := by
    simpa using hconst.mul h_prod
  have htotal := (hasDerivAt_const a (-c : Real)).sub hmul
  convert htotal using 1
  · ext x
    simp [oracleFOC, scalingLaw]
    ring
  · ring_nf

theorem deriv_oracleFOC_in_a
    {m' m'' : Real → Real}
    {a b c T t : Real}
    (hm_deriv2 : HasDerivAt m' (m'' (scalingLaw a b t)) (scalingLaw a b t)) :
    deriv (fun x => oracleFOC m' x b c T t) a =
      -(b * (T - t) * t ^ (-b - 1) *
          (m' (scalingLaw a b t) + a * (m'' (scalingLaw a b t) * t ^ (-b)))) := by
  exact (hasDerivAt_oracleFOC_in_a (a := a) (b := b) (c := c) (T := T) (t := t) hm_deriv2).deriv

theorem deriv_oracleFOC_in_a_pos_of_inner_neg
    {m' m'' : Real → Real}
    {a b c T t : Real}
    (hb : 0 < b)
    (ht : t ∈ Set.Ioo (1 : Real) T)
    (hm_deriv2 : HasDerivAt m' (m'' (scalingLaw a b t)) (scalingLaw a b t))
    (hinner :
      m' (scalingLaw a b t) + scalingLaw a b t * m'' (scalingLaw a b t) < 0) :
    0 < deriv (fun x => oracleFOC m' x b c T t) a := by
  rw [deriv_oracleFOC_in_a (a := a) (b := b) (c := c) (T := T) (t := t) hm_deriv2]
  have ht_pos : 0 < t := lt_trans zero_lt_one ht.1
  have hcoef_pos : 0 < b * (T - t) * t ^ (-b - 1) := by
    have hTt_pos : 0 < T - t := sub_pos.mpr ht.2
    have hpow_pos : 0 < t ^ (-b - 1) := by positivity
    positivity
  have hinner' :
      m' (scalingLaw a b t) + a * (m'' (scalingLaw a b t) * t ^ (-b)) < 0 := by
    simpa [scalingLaw, mul_assoc, mul_left_comm, mul_comm] using hinner
  exact neg_pos.mpr (mul_neg_of_pos_of_neg hcoef_pos hinner')

/-! ## Local smoothness -/

theorem contDiffAt_m'_of_hasDerivAt_nonneg
    {m' m'' : Real → Real}
    {x : Real}
    (hm''_cont : Continuous m'')
    (hm_deriv2 : ∀ v, 0 ≤ v → HasDerivAt m' (m'' v) v)
    (hx : 0 < x) :
    ContDiffAt ℝ 1 m' x := by
  rw [contDiffAt_one_iff]
  refine
    ⟨fun y => ContinuousLinearMap.smulRight (1 : Real →L[Real] Real) (m'' y), Set.Ioi 0,
      Ioi_mem_nhds hx, ?_, ?_⟩
  · simpa using
      (show Continuous fun y => ContinuousLinearMap.smulRight (1 : Real →L[Real] Real) (m'' y) from by
        fun_prop).continuousOn
  · intro y hy
    simpa using (hm_deriv2 y hy.le).hasFDerivAt

theorem contDiffAt_oracleFOC_in_ab_of_contDiffAt_m'_at_scalingLaw
    {m' : Real → Real}
    {a b c T t : Real}
    (ht : 0 < t)
    (hm'cd : ContDiffAt ℝ 1 m' (scalingLaw a b t)) :
    ContDiffAt ℝ 1 (fun p : (Real × Real) × Real => oracleFOC m' p.1.1 p.1.2 c T p.2) ((a, b), t) := by
  let fa : ((Real × Real) × Real) → Real := fun p => p.1.1
  let fb : ((Real × Real) × Real) → Real := fun p => p.1.2
  let ft : ((Real × Real) × Real) → Real := fun p => p.2
  let fe : ((Real × Real) × Real) → Real := fun p => -p.1.2 - 1
  have hfa : ContDiffAt ℝ 1 fa ((a, b), t) := by
    fun_prop
  have hfb : ContDiffAt ℝ 1 fb ((a, b), t) := by
    fun_prop
  have hft : ContDiffAt ℝ 1 ft ((a, b), t) := by
    fun_prop
  have hfe : ContDiffAt ℝ 1 fe ((a, b), t) := by
    fun_prop
  have hpowScale : ContDiffAt ℝ 1 (fun p : (Real × Real) × Real => ft p ^ (-fb p)) ((a, b), t) := by
    apply ContDiffAt.rpow
    · exact hft
    · simpa [fb] using hfb.neg
    · simp [ft, ht.ne']
  have hpowFOC : ContDiffAt ℝ 1 (fun p : (Real × Real) × Real => ft p ^ fe p) ((a, b), t) := by
    apply ContDiffAt.rpow
    · exact hft
    · exact hfe
    · simp [ft, ht.ne']
  have hscale :
      ContDiffAt ℝ 1 (fun p : (Real × Real) × Real => scalingLaw p.1.1 p.1.2 p.2) ((a, b), t) := by
    simpa [scalingLaw, fa, ft, fb, mul_assoc, mul_left_comm, mul_comm] using hfa.mul hpowScale
  have hmcomp :
      ContDiffAt ℝ 1 (fun p : (Real × Real) × Real => m' (scalingLaw p.1.1 p.1.2 p.2)) ((a, b), t) := by
    simpa using hm'cd.comp ((a, b), t) hscale
  simpa [oracleFOC, fa, fb, ft, fe, mul_assoc, mul_left_comm, mul_comm] using
    contDiffAt_const.sub (((hfa.mul hfb).mul ((contDiffAt_const.sub hft).mul hpowFOC)).mul hmcomp)

theorem contDiffAt_oracleFOC_in_ab_of_hasDerivAt_nonneg
    {m' m'' : Real → Real}
    {a b c T t : Real}
    (hm''_cont : Continuous m'')
    (hm_deriv2 : ∀ v, 0 ≤ v → HasDerivAt m' (m'' v) v)
    (ha : 0 < a)
    (ht : 0 < t) :
    ContDiffAt ℝ 1 (fun p : (Real × Real) × Real => oracleFOC m' p.1.1 p.1.2 c T p.2) ((a, b), t) := by
  have hscale_pos : 0 < scalingLaw a b t := scalingLaw_pos_of_pos ha ht
  have hm'cd : ContDiffAt ℝ 1 m' (scalingLaw a b t) := by
    exact contDiffAt_m'_of_hasDerivAt_nonneg hm''_cont hm_deriv2 hscale_pos
  exact contDiffAt_oracleFOC_in_ab_of_contDiffAt_m'_at_scalingLaw ht hm'cd

end MLRM.Oracle
