import MLRM.Oracle.ContinuousProfit.Asymptotics.OptimizerWindows

/-!
# Compact-uniform lower growth for continuous oracle optimizers
-/

noncomputable section

open Filter Topology

namespace MLRM.Oracle

/--
Right-continuity of the marginal revenue at zero and strict negativity at zero
give a uniform negative upper bound on a small nonnegative interval.
-/
theorem exists_deriv_upper_negative_near_zero
    {m' : Real → Real}
    (hm'_cont_zero : ContinuousWithinAt m' (Set.Ici (0 : Real)) 0)
    (hm0 : m' 0 < 0) :
    ∃ δ η : Real,
      0 < δ ∧ 0 < η ∧
        ∀ v ∈ Set.Icc (0 : Real) δ, m' v ≤ -η := by
  let η : Real := -(m' 0) / 2
  have hη : 0 < η := by
    dsimp [η]
    linarith
  have htarget : Set.Iio (-η) ∈ 𝓝 (m' 0) := by
    apply Iio_mem_nhds
    dsimp [η]
    linarith
  have hnear : {v : Real | m' v < -η} ∈ 𝓝[Set.Ici (0 : Real)] 0 := by
    simpa [Set.mem_Iio] using hm'_cont_zero htarget
  rcases Metric.mem_nhdsWithin_iff.mp hnear with ⟨ε, hε, hε_subset⟩
  refine ⟨ε / 2, η, half_pos hε, hη, ?_⟩
  intro v hv
  have hv_ball : v ∈ Metric.ball (0 : Real) ε := by
    have hv_lt : v < ε := lt_of_le_of_lt hv.2 (half_lt_self hε)
    simpa [Real.dist_eq, abs_of_nonneg hv.1] using hv_lt
  have hv_nonneg : v ∈ Set.Ici (0 : Real) := hv.1
  exact le_of_lt (hε_subset ⟨hv_ball, hv_nonneg⟩)

/--
FOC positivity from a local negative bound on marginal revenue and a gain term
that dominates the cost.
-/
theorem oracleFOC_pos_of_deriv_upper_negative_of_gain
    {m' : Real → Real}
    {a b c T t η : Real}
    (hcoef_nonneg : 0 ≤ a * b * (T - t) * t ^ (-b - 1))
    (hm'_upper : m' (scalingLaw a b t) ≤ -η)
    (hgain : c < a * b * (T - t) * t ^ (-b - 1) * η) :
    0 < oracleFOC m' a b c T t := by
  let q : Real := a * b * (T - t) * t ^ (-b - 1)
  have hη_le : η ≤ -m' (scalingLaw a b t) := by
    linarith
  have hqη_le : q * η ≤ q * (-m' (scalingLaw a b t)) := by
    exact mul_le_mul_of_nonneg_left hη_le hcoef_nonneg
  have hcost_lt : c < q * (-m' (scalingLaw a b t)) := by
    exact lt_of_lt_of_le (by simpa [q] using hgain) hqη_le
  have hpos : 0 < -c + q * (-m' (scalingLaw a b t)) := by
    linarith
  simpa [oracleFOC, q] using hpos

/-- Positive parameters and an interior point make the FOC gain coefficient nonnegative. -/
theorem oracleFOC_gain_coefficient_nonneg
    {a b T t : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (ht_pos : 0 < t)
    (ht_le_T : t ≤ T) :
    0 ≤ a * b * (T - t) * t ^ (-b - 1) := by
  have hTsub : 0 ≤ T - t := sub_nonneg.mpr ht_le_T
  have hpow : 0 ≤ t ^ (-b - 1) := Real.rpow_nonneg (le_of_lt ht_pos) _
  exact mul_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) hTsub) hpow

/--
The trial-point gain dominates the cost once the common trial coefficient is
chosen small enough and the trial point is at most half the horizon.
-/
theorem trial_gain_dominates_cost_of_uniform_bounds
    {a b c aMin bMin C γ T η : Real}
    (haMin : 0 < aMin)
    (hbMin : 0 < bMin)
    (hη : 0 < η)
    (ha : aMin ≤ a)
    (hb : bMin ≤ b)
    (hCpos : 0 < C)
    (hCle1 : C ≤ 1)
    (hT : 1 ≤ T)
    (hhalf : C * T ^ γ ≤ T / 2)
    (hexp : 0 ≤ 1 - γ * (b + 1))
    (hchoice : c < (1 / 2 : Real) * aMin * bMin * η * C ^ (-(bMin + 1))) :
    c < a * b * (T - C * T ^ γ) * (C * T ^ γ) ^ (-b - 1) * η := by
  let t : Real := C * T ^ γ
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have ht_nonneg : 0 ≤ t := by
    exact mul_nonneg hCpos.le (Real.rpow_nonneg hTpos.le _)
  have hpow_nonneg : 0 ≤ t ^ (-b - 1) := Real.rpow_nonneg ht_nonneg _
  have ha_nonneg : 0 ≤ a := haMin.le.trans ha
  have hb_nonneg : 0 ≤ b := hbMin.le.trans hb
  have hab :
      aMin * bMin ≤ a * b := by
    exact mul_le_mul ha hb hbMin.le ha_nonneg
  have htail : T / 2 ≤ T - t := by
    change T / 2 ≤ T - C * T ^ γ
    linarith
  have hT_half_nonneg : 0 ≤ T / 2 := by positivity
  have hcoef_core :
      aMin * bMin * (T / 2) ≤ a * b * (T - t) := by
    exact mul_le_mul hab htail hT_half_nonneg (mul_nonneg ha_nonneg hb_nonneg)
  have hcoef_with_power :
      aMin * bMin * (T / 2) * t ^ (-b - 1) ≤
        a * b * (T - t) * t ^ (-b - 1) := by
    exact mul_le_mul_of_nonneg_right hcoef_core hpow_nonneg
  have hcoef_with_eta :
      aMin * bMin * (T / 2) * t ^ (-b - 1) * η ≤
        a * b * (T - t) * t ^ (-b - 1) * η := by
    exact mul_le_mul_of_nonneg_right hcoef_with_power hη.le
  have hCpow :
      C ^ (-(bMin + 1)) ≤ C ^ (-b - 1) := by
    apply Real.rpow_le_rpow_of_exponent_ge hCpos hCle1
    linarith
  have hTpow :
      1 ≤ T ^ (1 - γ * (b + 1)) := by
    calc
      (1 : Real) = T ^ (0 : Real) := by rw [Real.rpow_zero]
      _ ≤ T ^ (1 - γ * (b + 1)) := by
        exact Real.rpow_le_rpow_of_exponent_le hT hexp
  have hmain_lower :
      (1 / 2 : Real) * aMin * bMin * η * C ^ (-(bMin + 1)) ≤
        aMin * bMin * (T / 2) * t ^ (-b - 1) * η := by
    have hpow_main :
        C ^ (-(bMin + 1)) ≤ T * t ^ (-b - 1) := by
      calc
        C ^ (-(bMin + 1)) ≤ C ^ (-b - 1) * T ^ (1 - γ * (b + 1)) := by
          calc
            C ^ (-(bMin + 1)) = C ^ (-(bMin + 1)) * 1 := by ring
            _ ≤ C ^ (-b - 1) * T ^ (1 - γ * (b + 1)) := by
              exact mul_le_mul hCpow hTpow zero_le_one (Real.rpow_nonneg hCpos.le _)
        _ = T * t ^ (-b - 1) := by
          rw [trial_power_main_term_general (b := b) (C := C) (γ := γ) (T := T)
            hCpos.le hTpos]
    have hconst_nonneg : 0 ≤ (1 / 2 : Real) * aMin * bMin * η := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpow_main hconst_nonneg
    calc
      (1 / 2 : Real) * aMin * bMin * η * C ^ (-(bMin + 1))
          ≤ (1 / 2 : Real) * aMin * bMin * η * (T * t ^ (-b - 1)) := hmul
    _ = aMin * bMin * (T / 2) * t ^ (-b - 1) * η := by ring
  exact lt_of_lt_of_le hchoice (hmain_lower.trans hcoef_with_eta)

/--
Threshold form of the uniform trial-gain estimate.
-/
theorem exists_threshold_trial_gain_dominates_cost_of_uniform_bounds
    {K : Set (Real × Real)}
    {c aMin bMin C γ η : Real}
    (haMin : 0 < aMin)
    (hbMin : 0 < bMin)
    (hη : 0 < η)
    (hCpos : 0 < C)
    (hCle1 : C ≤ 1)
    (hγpos : 0 < γ)
    (hγlt : γ < 1)
    (hlower : ∀ p ∈ K, aMin ≤ p.1 ∧ bMin ≤ p.2)
    (hexp : ∀ p ∈ K, 0 ≤ 1 - γ * (p.2 + 1))
    (hchoice : c < (1 / 2 : Real) * aMin * bMin * η * C ^ (-(bMin + 1))) :
    ∃ T0 : Real,
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K → T0 ≤ T →
        c < a * b * (T - C * T ^ γ) * (C * T ^ γ) ^ (-b - 1) * η := by
  rcases exists_threshold_power_trial_point_le_half_horizon
      (K := K) (C := C) (γ := γ) hCpos hγpos hγlt with
    ⟨Thalf, hhalf⟩
  refine ⟨max 1 Thalf, ?_⟩
  intro a b T hp hT
  have hT_one : 1 ≤ T := le_trans (le_max_left (1 : Real) Thalf) hT
  have hThalf : Thalf ≤ T := le_trans (le_max_right (1 : Real) Thalf) hT
  rcases hlower (a, b) hp with ⟨ha, hb⟩
  exact trial_gain_dominates_cost_of_uniform_bounds
    (a := a) (b := b) (c := c) (aMin := aMin) (bMin := bMin) (C := C)
    (γ := γ) (T := T) (η := η) haMin hbMin hη ha hb hCpos hCle1 hT_one
    (hhalf hp hThalf) (hexp (a, b) hp) hchoice

/--
Choose a common trial coefficient small enough that the leading-order gain
dominates the fixed cost.
-/
theorem exists_trial_coefficient_choice
    {c aMin bMin η : Real}
    (haMin : 0 < aMin)
    (hbMin : 0 < bMin)
    (hη : 0 < η) :
    ∃ C : Real,
      0 < C ∧ C ≤ 1 ∧
        c < (1 / 2 : Real) * aMin * bMin * η * C ^ (-(bMin + 1)) := by
  let Q : Real := (1 / 2 : Real) * aMin * bMin * η
  have hQ : 0 < Q := by positivity
  have hβ : 0 < bMin + 1 := by linarith
  have htend : Tendsto (fun x : Real => Q * x ^ (bMin + 1)) atTop atTop := by
    exact (tendsto_rpow_atTop hβ).const_mul_atTop hQ
  rcases ((htend.eventually_gt_atTop c).and (eventually_ge_atTop (1 : Real))).exists with
    ⟨x, hxgain, hxone⟩
  refine ⟨x⁻¹, ?_, ?_, ?_⟩
  · exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one hxone)
  · exact inv_le_one_of_one_le₀ hxone
  · have hpow : (x⁻¹) ^ (-(bMin + 1)) = x ^ (bMin + 1) := by
      rw [Real.rpow_neg_eq_inv_rpow]
      simp
    rw [hpow]
    simpa [Q, mul_assoc] using hxgain

/--
Uniform upper bound for the scaling-law argument at a sublinear trial point,
given coordinate bounds on the parameter set.
-/
theorem scalingLaw_trial_le_uniform_bound
    {a b aMax bMin bMax C γ T : Real}
    (ha_nonneg : 0 ≤ a)
    (ha_le : a ≤ aMax)
    (hb_min : bMin ≤ b)
    (hb_max : b ≤ bMax)
    (hCpos : 0 < C)
    (hCle1 : C ≤ 1)
    (hγpos : 0 < γ)
    (hT : 1 ≤ T) :
    scalingLaw a b (C * T ^ γ) ≤ aMax * C ^ (-bMax) * T ^ (-γ * bMin) := by
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hTγ_nonneg : 0 ≤ T ^ γ := Real.rpow_nonneg hTpos.le _
  have hCpow : C ^ (-b) ≤ C ^ (-bMax) := by
    exact Real.rpow_le_rpow_of_exponent_ge hCpos hCle1 (by linarith)
  have hTexp : -γ * b ≤ -γ * bMin := by
    have hmul : γ * bMin ≤ γ * b := mul_le_mul_of_nonneg_left hb_min hγpos.le
    linarith
  have hTpow : T ^ (-γ * b) ≤ T ^ (-γ * bMin) := by
    exact Real.rpow_le_rpow_of_exponent_le hT hTexp
  have hterm_le :
      C ^ (-b) * T ^ (-γ * b) ≤ C ^ (-bMax) * T ^ (-γ * bMin) := by
    exact mul_le_mul hCpow hTpow (Real.rpow_nonneg hTpos.le _) (Real.rpow_nonneg hCpos.le _)
  have hterm_nonneg : 0 ≤ C ^ (-b) * T ^ (-γ * b) := by
    exact mul_nonneg (Real.rpow_nonneg hCpos.le _) (Real.rpow_nonneg hTpos.le _)
  have haMax_nonneg : 0 ≤ aMax := ha_nonneg.trans ha_le
  calc
    scalingLaw a b (C * T ^ γ)
        = a * (C ^ (-b) * T ^ (-γ * b)) := by
          rw [scalingLaw, Real.mul_rpow hCpos.le hTγ_nonneg]
          rw [← Real.rpow_mul hTpos.le γ (-b)]
          ring_nf
    _ ≤ aMax * (C ^ (-bMax) * T ^ (-γ * bMin)) := by
          exact mul_le_mul ha_le hterm_le hterm_nonneg haMax_nonneg
    _ = aMax * C ^ (-bMax) * T ^ (-γ * bMin) := by ring

/--
Threshold form of the uniform small-argument bound for trial points.
-/
theorem exists_threshold_trial_scalingLaw_le_delta_of_uniform_bounds
    {K : Set (Real × Real)}
    {δ aMax bMin bMax C γ : Real}
    (hδ : 0 < δ)
    (hCpos : 0 < C)
    (hCle1 : C ≤ 1)
    (hγpos : 0 < γ)
    (hbMin : 0 < bMin)
    (hbounds :
      ∀ p ∈ K, 0 ≤ p.1 ∧ p.1 ≤ aMax ∧ bMin ≤ p.2 ∧ p.2 ≤ bMax) :
    ∃ T0 : Real,
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K → T0 ≤ T →
        scalingLaw a b (C * T ^ γ) ≤ δ := by
  have hρ : 0 < γ * bMin := mul_pos hγpos hbMin
  have htend :
      Tendsto (fun T : Real => aMax * C ^ (-bMax) * T ^ (-γ * bMin)) atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_rpow_neg_atTop hρ).const_mul (aMax * C ^ (-bMax))
  have hevent :
      ∀ᶠ T : Real in atTop, aMax * C ^ (-bMax) * T ^ (-γ * bMin) < δ :=
    Filter.Tendsto.eventually_lt_const hδ htend
  rcases Filter.eventually_atTop.mp hevent with ⟨Tδ, hTδ⟩
  refine ⟨max 1 Tδ, ?_⟩
  intro a b T hp hT
  have hT_one : 1 ≤ T := le_trans (le_max_left (1 : Real) Tδ) hT
  have hT_delta : Tδ ≤ T := le_trans (le_max_right (1 : Real) Tδ) hT
  rcases hbounds (a, b) hp with ⟨ha_nonneg, ha_le, hb_min, hb_max⟩
  have hscale_le :
      scalingLaw a b (C * T ^ γ) ≤ aMax * C ^ (-bMax) * T ^ (-γ * bMin) := by
    exact scalingLaw_trial_le_uniform_bound ha_nonneg ha_le hb_min hb_max hCpos hCle1
      hγpos hT_one
  exact hscale_le.trans (le_of_lt (hTδ T hT_delta))

/--
Uniform lower-growth optimizer family from a common trial point.

This packages the comparison theorem with choice: if the same trial point
`cK * T ^ γK` is eventually inside `(1,T)` and has positive oracle FOC for all
parameters in `K`, then one can select continuous optimizers that all lie to the
right of that trial point.
-/
theorem exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_trial_FOC_pos
    {m m' : Real → Real}
    {K : Set (Real × Real)}
    {c cK γK TK : Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    (hm'_cont_at : ∀ v, 0 < v → ContinuousAt m' v)
    (hc : 0 < c)
    (hvalid : K ⊆ {p | MLRM.ValidScalingParams p.1 p.2})
    (hconcaveK : MLRM.RevenueCompactUniformConcaveInData K m)
    (hm_derivK :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K →
        ∀ s ∈ Set.Icc (1 : Real) T,
          HasDerivAt m (m' (MLRM.scalingLaw a b s)) (MLRM.scalingLaw a b s))
    (hm'_negK :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K →
        ∀ s ∈ Set.Ioo (1 : Real) T, m' (MLRM.scalingLaw a b s) < 0)
    (htrial_mem :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K → TK ≤ T →
        cK * T ^ γK ∈ Set.Ioo (1 : Real) T)
    (htrial_pos :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K → TK ≤ T →
        0 < oracleFOC m' a b c T (cK * T ^ γK)) :
    ∃ t : (Real × Real) → Real → Real,
      (∀ p ∈ K, ∀ T ≥ TK,
        t p T ∈ Set.Ioo (1 : Real) T ∧
          IsMaxOn (oracleContinuousProfit m p.1 p.2 c T) (Set.Icc 1 T) (t p T) ∧
          oracleFOC m' p.1 p.2 c T (t p T) = 0) ∧
      ∀ p ∈ K, ∀ T ≥ TK, cK * T ^ γK < t p T := by
  classical
  have hex :
      ∀ p ∈ K, ∀ T ≥ TK,
        ∃ s,
          s ∈ Set.Ioo (1 : Real) T ∧
            IsMaxOn (oracleContinuousProfit m p.1 p.2 c T) (Set.Icc 1 T) s ∧
            oracleFOC m' p.1 p.2 c T s = 0 ∧
            cK * T ^ γK < s := by
    intro p hp T hTK
    obtain ⟨ha, hb, _hb_lt_one⟩ := hvalid hp
    have hlow_mem : cK * T ^ γK ∈ Set.Ioo (1 : Real) T :=
      htrial_mem (a := p.1) (b := p.2) hp hTK
    have hT : 1 < T := lt_trans hlow_mem.1 hlow_mem.2
    have hconcave :
        ConcaveOn ℝ (Set.Icc (1 : Real) T) (fun s => m (MLRM.scalingLaw p.1 p.2 s)) := by
      exact (hconcaveK p hp).subset (s := Set.Icc 1 T)
        (fun _ hx => Set.mem_Ici.mpr hx.1) (convex_Icc 1 T)
    exact
      exists_oracleContinuousProfit_interior_maximizer_above_trial_of_FOC_pos
        (m := m) (m' := m') hm_cont_on hm'_cont_at
        (a := p.1) (b := p.2) (c := c) (T := T) (tlow := cK * T ^ γK)
        ha hb hc hT (hm_derivK (a := p.1) (b := p.2) hp)
        (hm'_negK (a := p.1) (b := p.2) hp) hconcave hlow_mem
        (htrial_pos (a := p.1) (b := p.2) hp hTK)
  let t : (Real × Real) → Real → Real := fun p T =>
    if hpT : p ∈ K ∧ TK ≤ T then Classical.choose (hex p hpT.1 T hpT.2) else 1
  refine ⟨t, ?_, ?_⟩
  · intro p hp T hTK
    have hdata :
        Classical.choose (hex p hp T hTK) ∈ Set.Ioo (1 : Real) T ∧
          IsMaxOn (oracleContinuousProfit m p.1 p.2 c T) (Set.Icc 1 T)
            (Classical.choose (hex p hp T hTK)) ∧
          oracleFOC m' p.1 p.2 c T (Classical.choose (hex p hp T hTK)) = 0 := by
      let hspec := Classical.choose_spec (hex p hp T hTK)
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
    simpa [t, hp, hTK] using hdata
  · intro p hp T hTK
    simpa [t, hp, hTK] using (Classical.choose_spec (hex p hp T hTK)).2.2.2

/--
Uniform lower-growth optimizer family from trial-point gain estimates.

Compared with
`exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_trial_FOC_pos`,
this version proves the two trial-point facts from more primitive estimates:
sublinear growth puts the common trial point inside `(1,T)`, while the local
negative derivative bound and the gain lower bound make the FOC positive there.
-/
theorem exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_trial_gain
    {m m' : Real → Real}
    {K : Set (Real × Real)}
    {c cK γK Tgain η : Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    (hm'_cont_at : ∀ v, 0 < v → ContinuousAt m' v)
    (hc : 0 < c)
    (hvalid : K ⊆ {p | MLRM.ValidScalingParams p.1 p.2})
    (hconcaveK : MLRM.RevenueCompactUniformConcaveInData K m)
    (hm_derivK :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K →
        ∀ s ∈ Set.Icc (1 : Real) T,
          HasDerivAt m (m' (MLRM.scalingLaw a b s)) (MLRM.scalingLaw a b s))
    (hm'_negK :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K →
        ∀ s ∈ Set.Ioo (1 : Real) T, m' (MLRM.scalingLaw a b s) < 0)
    (hcK : 0 < cK)
    (hγpos : 0 < γK)
    (hγlt : γK < 1)
    (hderiv_upper :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K → Tgain ≤ T →
        m' (MLRM.scalingLaw a b (cK * T ^ γK)) ≤ -η)
    (hgain :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K → Tgain ≤ T →
        c < a * b * (T - cK * T ^ γK) * (cK * T ^ γK) ^ (-b - 1) * η) :
    ∃ TK : Real,
      ∃ t : (Real × Real) → Real → Real,
        (∀ p ∈ K, ∀ T ≥ TK,
          t p T ∈ Set.Ioo (1 : Real) T ∧
            IsMaxOn (oracleContinuousProfit m p.1 p.2 c T) (Set.Icc 1 T) (t p T) ∧
            oracleFOC m' p.1 p.2 c T (t p T) = 0) ∧
        ∀ p ∈ K, ∀ T ≥ TK, cK * T ^ γK < t p T := by
  rcases exists_threshold_power_trial_point_mem_Ioo
      (K := K) (C := cK) (γ := γK) hcK hγpos hγlt with
    ⟨Tmem, hmem⟩
  let TK : Real := max Tmem Tgain
  have htrial_mem :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K → TK ≤ T →
        cK * T ^ γK ∈ Set.Ioo (1 : Real) T := by
    intro a b T hp hTK
    exact hmem hp (le_trans (le_max_left Tmem Tgain) hTK)
  have htrial_pos :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K → TK ≤ T →
        0 < oracleFOC m' a b c T (cK * T ^ γK) := by
    intro a b T hp hTK
    obtain ⟨ha, hb, _hb_lt_one⟩ := hvalid hp
    have ht_mem : cK * T ^ γK ∈ Set.Ioo (1 : Real) T := htrial_mem hp hTK
    have hcoef :
        0 ≤ a * b * (T - cK * T ^ γK) * (cK * T ^ γK) ^ (-b - 1) := by
      exact oracleFOC_gain_coefficient_nonneg ha hb (lt_trans zero_lt_one ht_mem.1)
        ht_mem.2.le
    exact oracleFOC_pos_of_deriv_upper_negative_of_gain
      (m' := m') (a := a) (b := b) (c := c) (T := T) (t := cK * T ^ γK)
      (η := η) hcoef (hderiv_upper hp (le_trans (le_max_right Tmem Tgain) hTK))
      (hgain hp (le_trans (le_max_right Tmem Tgain) hTK))
  rcases
      exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_trial_FOC_pos
        (m := m) (m' := m') (K := K) (c := c) (cK := cK) (γK := γK) (TK := TK)
        hm_cont_on hm'_cont_at hc hvalid hconcaveK hm_derivK hm'_negK
        htrial_mem htrial_pos with
    ⟨t, ht, hlower⟩
  exact ⟨TK, t, ht, hlower⟩

/--
Uniform lower-growth optimizer family from compact coordinate bounds, a
near-zero derivative bound, and the smallness choice for the common trial
coefficient.
-/
theorem exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_bounds
    {m m' : Real → Real}
    {K : Set (Real × Real)}
    {c aMin aMax bMin bMax cK γK δ η : Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    (hm'_cont_at : ∀ v, 0 < v → ContinuousAt m' v)
    (hc : 0 < c)
    (hvalid : K ⊆ {p | MLRM.ValidScalingParams p.1 p.2})
    (hconcaveK : MLRM.RevenueCompactUniformConcaveInData K m)
    (hm_derivK :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K →
        ∀ s ∈ Set.Icc (1 : Real) T,
          HasDerivAt m (m' (MLRM.scalingLaw a b s)) (MLRM.scalingLaw a b s))
    (hm'_negK :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K →
        ∀ s ∈ Set.Ioo (1 : Real) T, m' (MLRM.scalingLaw a b s) < 0)
    (hδ : 0 < δ)
    (hη : 0 < η)
    (hnear : ∀ v ∈ Set.Icc (0 : Real) δ, m' v ≤ -η)
    (haMin : 0 < aMin)
    (hbMin : 0 < bMin)
    (hcK : 0 < cK)
    (hcKle : cK ≤ 1)
    (hbMax_pos : 0 < bMax)
    (hγK : γK = 1 / (bMax + 1))
    (hbounds :
      ∀ p ∈ K,
        0 ≤ p.1 ∧ aMin ≤ p.1 ∧ p.1 ≤ aMax ∧ bMin ≤ p.2 ∧ p.2 ≤ bMax)
    (hchoice : c < (1 / 2 : Real) * aMin * bMin * η * cK ^ (-(bMin + 1))) :
    ∃ TK : Real,
      ∃ t : (Real × Real) → Real → Real,
        (∀ p ∈ K, ∀ T ≥ TK,
          t p T ∈ Set.Ioo (1 : Real) T ∧
            IsMaxOn (oracleContinuousProfit m p.1 p.2 c T) (Set.Icc 1 T) (t p T) ∧
            oracleFOC m' p.1 p.2 c T (t p T) = 0) ∧
        ∀ p ∈ K, ∀ T ≥ TK, cK * T ^ γK < t p T := by
  have hbounds_small :
      ∀ p ∈ K, 0 ≤ p.1 ∧ p.1 ≤ aMax ∧ bMin ≤ p.2 ∧ p.2 ≤ bMax := by
    intro p hp
    rcases hbounds p hp with ⟨ha_nonneg, _haMin, haMax, hbMin', hbMax⟩
    exact ⟨ha_nonneg, haMax, hbMin', hbMax⟩
  have hbMax_gt : -1 < bMax := by linarith
  have hγpos : 0 < γK := by
    have hbden : 0 < bMax + 1 := by linarith
    rw [hγK]
    exact one_div_pos.mpr hbden
  have hγlt : γK < 1 := by
    have hbden : 0 < bMax + 1 := by linarith
    rw [hγK]
    rw [div_lt_iff₀ hbden]
    linarith
  rcases exists_threshold_trial_scalingLaw_le_delta_of_uniform_bounds
      (K := K) (δ := δ) (aMax := aMax) (bMin := bMin) (bMax := bMax)
      (C := cK) (γ := γK) hδ hcK hcKle hγpos hbMin hbounds_small with
    ⟨Tsmall, hsmall⟩
  let Tderiv : Real := max 1 Tsmall
  have hderiv_upper :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K → Tderiv ≤ T →
        m' (MLRM.scalingLaw a b (cK * T ^ γK)) ≤ -η := by
    intro a b T hp hT
    rcases hbounds (a, b) hp with ⟨ha_nonneg, _haMin, _haMax, _hbMin, _hbMax⟩
    have hT_one : 1 ≤ T := le_trans (le_max_left (1 : Real) Tsmall) hT
    have hT_small : Tsmall ≤ T := le_trans (le_max_right (1 : Real) Tsmall) hT
    have htrial_nonneg : 0 ≤ cK * T ^ γK := by
      exact mul_nonneg hcK.le (Real.rpow_nonneg (le_trans zero_le_one hT_one) _)
    have harg_nonneg : 0 ≤ scalingLaw a b (cK * T ^ γK) := by
      exact mul_nonneg ha_nonneg (Real.rpow_nonneg htrial_nonneg _)
    exact hnear (scalingLaw a b (cK * T ^ γK))
      ⟨harg_nonneg, hsmall hp hT_small⟩
  have hlower : ∀ p ∈ K, aMin ≤ p.1 ∧ bMin ≤ p.2 := by
    intro p hp
    rcases hbounds p hp with ⟨_ha_nonneg, haMin', _haMax, hbMin', _hbMax⟩
    exact ⟨haMin', hbMin'⟩
  have hexp : ∀ p ∈ K, 0 ≤ 1 - γK * (p.2 + 1) := by
    intro p hp
    rcases hbounds p hp with ⟨_ha_nonneg, _haMin, _haMax, _hbMin, hbMax⟩
    exact MLRM.trial_exponent_nonneg_of_le_bMax hbMax hbMax_gt hγK
  rcases exists_threshold_trial_gain_dominates_cost_of_uniform_bounds
      (K := K) (c := c) (aMin := aMin) (bMin := bMin) (C := cK) (γ := γK)
      (η := η) haMin hbMin hη hcK hcKle hγpos hγlt hlower hexp hchoice with
    ⟨Tgain, hgain⟩
  let Tbase : Real := max Tderiv Tgain
  exact
    exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_trial_gain
      (m := m) (m' := m') (K := K) (c := c) (cK := cK) (γK := γK)
      (Tgain := Tbase) (η := η) hm_cont_on hm'_cont_at hc hvalid hconcaveK
      hm_derivK hm'_negK hcK hγpos hγlt
      (by
        intro a b T hp hT
        exact hderiv_upper hp (le_trans (le_max_left Tderiv Tgain) hT))
      (by
        intro a b T hp hT
        exact hgain hp (le_trans (le_max_right Tderiv Tgain) hT))

/--
Version of the compact-coordinate lower-growth comparison that chooses the
common trial coefficient internally.
-/
theorem exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_bounds_choose_cK
    {m m' : Real → Real}
    {K : Set (Real × Real)}
    {c aMin aMax bMin bMax γK δ η : Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    (hm'_cont_at : ∀ v, 0 < v → ContinuousAt m' v)
    (hc : 0 < c)
    (hvalid : K ⊆ {p | MLRM.ValidScalingParams p.1 p.2})
    (hconcaveK : MLRM.RevenueCompactUniformConcaveInData K m)
    (hm_derivK :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K →
        ∀ s ∈ Set.Icc (1 : Real) T,
          HasDerivAt m (m' (MLRM.scalingLaw a b s)) (MLRM.scalingLaw a b s))
    (hm'_negK :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K →
        ∀ s ∈ Set.Ioo (1 : Real) T, m' (MLRM.scalingLaw a b s) < 0)
    (hδ : 0 < δ)
    (hη : 0 < η)
    (hnear : ∀ v ∈ Set.Icc (0 : Real) δ, m' v ≤ -η)
    (haMin : 0 < aMin)
    (hbMin : 0 < bMin)
    (hbMax_pos : 0 < bMax)
    (hγK : γK = 1 / (bMax + 1))
    (hbounds :
      ∀ p ∈ K,
        0 ≤ p.1 ∧ aMin ≤ p.1 ∧ p.1 ≤ aMax ∧ bMin ≤ p.2 ∧ p.2 ≤ bMax) :
    ∃ cK : Real,
      0 < cK ∧ cK ≤ 1 ∧
        ∃ TK : Real,
          ∃ t : (Real × Real) → Real → Real,
            (∀ p ∈ K, ∀ T ≥ TK,
              t p T ∈ Set.Ioo (1 : Real) T ∧
                IsMaxOn (oracleContinuousProfit m p.1 p.2 c T) (Set.Icc 1 T) (t p T) ∧
                oracleFOC m' p.1 p.2 c T (t p T) = 0) ∧
            ∀ p ∈ K, ∀ T ≥ TK, cK * T ^ γK < t p T := by
  rcases exists_trial_coefficient_choice (c := c) haMin hbMin hη with
    ⟨cK, hcK, hcKle, hchoice⟩
  rcases exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_bounds
      (m := m) (m' := m') (K := K) (c := c) (aMin := aMin) (aMax := aMax)
      (bMin := bMin) (bMax := bMax) (cK := cK) (γK := γK) (δ := δ) (η := η)
      hm_cont_on hm'_cont_at hc hvalid hconcaveK hm_derivK hm'_negK hδ hη hnear
      haMin hbMin hcK hcKle hbMax_pos hγK hbounds hchoice with
    ⟨TK, t, ht, hlower⟩
  exact ⟨cK, hcK, hcKle, TK, t, ht, hlower⟩

/--
Version of the compact-coordinate lower-growth comparison that chooses both
the common trial coefficient and exponent internally.
-/
theorem exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_bounds_choose_consts
    {m m' : Real → Real}
    {K : Set (Real × Real)}
    {c aMin aMax bMin bMax δ η : Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    (hm'_cont_at : ∀ v, 0 < v → ContinuousAt m' v)
    (hc : 0 < c)
    (hvalid : K ⊆ {p | MLRM.ValidScalingParams p.1 p.2})
    (hconcaveK : MLRM.RevenueCompactUniformConcaveInData K m)
    (hm_derivK :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K →
        ∀ s ∈ Set.Icc (1 : Real) T,
          HasDerivAt m (m' (MLRM.scalingLaw a b s)) (MLRM.scalingLaw a b s))
    (hm'_negK :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K →
        ∀ s ∈ Set.Ioo (1 : Real) T, m' (MLRM.scalingLaw a b s) < 0)
    (hδ : 0 < δ)
    (hη : 0 < η)
    (hnear : ∀ v ∈ Set.Icc (0 : Real) δ, m' v ≤ -η)
    (haMin : 0 < aMin)
    (hbMin : 0 < bMin)
    (hbMax_pos : 0 < bMax)
    (hbounds :
      ∀ p ∈ K,
        0 ≤ p.1 ∧ aMin ≤ p.1 ∧ p.1 ≤ aMax ∧ bMin ≤ p.2 ∧ p.2 ≤ bMax) :
    ∃ cK γK : Real,
      0 < cK ∧ cK ≤ 1 ∧ 0 < γK ∧ γK < 1 ∧
        ∃ TK : Real,
          ∃ t : (Real × Real) → Real → Real,
            (∀ p ∈ K, ∀ T ≥ TK,
              t p T ∈ Set.Ioo (1 : Real) T ∧
                IsMaxOn (oracleContinuousProfit m p.1 p.2 c T) (Set.Icc 1 T) (t p T) ∧
                oracleFOC m' p.1 p.2 c T (t p T) = 0) ∧
            ∀ p ∈ K, ∀ T ≥ TK, cK * T ^ γK < t p T := by
  let γK : Real := 1 / (bMax + 1)
  have hγK : γK = 1 / (bMax + 1) := rfl
  have hγpos : 0 < γK := by
    have hbden : 0 < bMax + 1 := by linarith
    rw [hγK]
    exact one_div_pos.mpr hbden
  have hγlt : γK < 1 := by
    have hbden : 0 < bMax + 1 := by linarith
    rw [hγK]
    rw [div_lt_iff₀ hbden]
    linarith
  rcases exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_bounds_choose_cK
      (m := m) (m' := m') (K := K) (c := c) (aMin := aMin) (aMax := aMax)
      (bMin := bMin) (bMax := bMax) (γK := γK) (δ := δ) (η := η)
      hm_cont_on hm'_cont_at hc hvalid hconcaveK hm_derivK hm'_negK hδ hη hnear
      haMin hbMin hbMax_pos hγK hbounds with
    ⟨cK, hcK, hcKle, TK, t, ht, hlower⟩
  exact ⟨cK, γK, hcK, hcKle, hγpos, hγlt, TK, t, ht, hlower⟩

/--
Compact-set version: coordinate bounds are extracted from compactness and the
valid scaling-parameter condition.
-/
theorem exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_compact_bounds
    {m m' : Real → Real}
    {K : Set (Real × Real)}
    {c δ η : Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    (hm'_cont_at : ∀ v, 0 < v → ContinuousAt m' v)
    (hc : 0 < c)
    (hK : IsCompact K)
    (hne : K.Nonempty)
    (hvalid : K ⊆ {p | MLRM.ValidScalingParams p.1 p.2})
    (hconcaveK : MLRM.RevenueCompactUniformConcaveInData K m)
    (hm_derivK :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K →
        ∀ s ∈ Set.Icc (1 : Real) T,
          HasDerivAt m (m' (MLRM.scalingLaw a b s)) (MLRM.scalingLaw a b s))
    (hm'_negK :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K →
        ∀ s ∈ Set.Ioo (1 : Real) T, m' (MLRM.scalingLaw a b s) < 0)
    (hδ : 0 < δ)
    (hη : 0 < η)
    (hnear : ∀ v ∈ Set.Icc (0 : Real) δ, m' v ≤ -η) :
    ∃ cK γK : Real,
      0 < cK ∧ cK ≤ 1 ∧ 0 < γK ∧ γK < 1 ∧
        ∃ TK : Real,
          ∃ t : (Real × Real) → Real → Real,
            (∀ p ∈ K, ∀ T ≥ TK,
              t p T ∈ Set.Ioo (1 : Real) T ∧
                IsMaxOn (oracleContinuousProfit m p.1 p.2 c T) (Set.Icc 1 T) (t p T) ∧
                oracleFOC m' p.1 p.2 c T (t p T) = 0) ∧
            ∀ p ∈ K, ∀ T ≥ TK, cK * T ^ γK < t p T := by
  rcases MLRM.exists_scaling_param_bounds_of_isCompact hK hne hvalid with
    ⟨aMin, aMax, bMin, bMax, haMin, hbMin, _hbMax_lt, hbounds⟩
  obtain ⟨p0, hp0⟩ := hne
  have hbMax_pos : 0 < bMax := by
    exact lt_of_lt_of_le (hvalid hp0).2.1 (hbounds p0 hp0).2.2.2
  have hbounds' :
      ∀ p ∈ K,
        0 ≤ p.1 ∧ aMin ≤ p.1 ∧ p.1 ≤ aMax ∧ bMin ≤ p.2 ∧ p.2 ≤ bMax := by
    intro p hp
    rcases hbounds p hp with ⟨haMin', haMax, hbMin', hbMax⟩
    exact ⟨(hvalid hp).1.le, haMin', haMax, hbMin', hbMax⟩
  exact
    exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_bounds_choose_consts
      (m := m) (m' := m') (K := K) (c := c) (aMin := aMin) (aMax := aMax)
      (bMin := bMin) (bMax := bMax) (δ := δ) (η := η)
      hm_cont_on hm'_cont_at hc hvalid hconcaveK hm_derivK hm'_negK hδ hη hnear
      haMin hbMin hbMax_pos hbounds'

/--
Compact-uniform lower-growth comparison from the compact-uniform assumptions
and the right-continuity/negativity of the marginal revenue at zero.
-/
theorem exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_compact
    {m m' : Real → Real}
    {K : Set (Real × Real)}
    {c : Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    (hm'_cont_at : ∀ v, 0 < v → ContinuousAt m' v)
    (hm'_cont_zero : ContinuousWithinAt m' (Set.Ici (0 : Real)) 0)
    (hm0 : m' 0 < 0)
    (hc : 0 < c)
    (hK : IsCompact K)
    (hne : K.Nonempty)
    (hvalid : K ⊆ {p | MLRM.ValidScalingParams p.1 p.2})
    (hconcaveK : MLRM.RevenueCompactUniformConcaveInData K m)
    (hm_derivK :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K →
        ∀ s ∈ Set.Icc (1 : Real) T,
          HasDerivAt m (m' (MLRM.scalingLaw a b s)) (MLRM.scalingLaw a b s))
    (hm'_negK :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K →
        ∀ s ∈ Set.Ioo (1 : Real) T, m' (MLRM.scalingLaw a b s) < 0) :
    ∃ cK γK : Real,
      0 < cK ∧ cK ≤ 1 ∧ 0 < γK ∧ γK < 1 ∧
        ∃ TK : Real,
          ∃ t : (Real × Real) → Real → Real,
            (∀ p ∈ K, ∀ T ≥ TK,
              t p T ∈ Set.Ioo (1 : Real) T ∧
                IsMaxOn (oracleContinuousProfit m p.1 p.2 c T) (Set.Icc 1 T) (t p T) ∧
                oracleFOC m' p.1 p.2 c T (t p T) = 0) ∧
            ∀ p ∈ K, ∀ T ≥ TK, cK * T ^ γK < t p T := by
  rcases exists_deriv_upper_negative_near_zero hm'_cont_zero hm0 with
    ⟨δ, η, hδ, hη, hnear⟩
  exact
    exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_compact_bounds
      (m := m) (m' := m') (K := K) (c := c) (δ := δ) (η := η)
      hm_cont_on hm'_cont_at hc hK hne hvalid hconcaveK hm_derivK hm'_negK hδ hη hnear

/--
Compact-uniform lower-growth comparison from the bundled revenue regularity and
the compact-uniform assumptions.
-/
theorem exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_revenueRegular
    {m : Real → Real}
    {K : Set (Real × Real)}
    {c : Real}
    (hrev : MLRM.RevenueRegular m)
    (hc : MLRM.PositiveCost c)
    (hK : IsCompact K)
    (hne : K.Nonempty)
    (hvalid : K ⊆ {p | MLRM.ValidScalingParams p.1 p.2})
    (hconcaveK : MLRM.RevenueCompactUniformConcaveInData K m) :
    ∃ cK γK : Real,
      0 < cK ∧ cK ≤ 1 ∧ 0 < γK ∧ γK < 1 ∧
        ∃ TK : Real,
          ∃ t : (Real × Real) → Real → Real,
            (∀ p ∈ K, ∀ T ≥ TK,
              t p T ∈ Set.Ioo (1 : Real) T ∧
                IsMaxOn (oracleContinuousProfit m p.1 p.2 c T) (Set.Icc 1 T) (t p T) ∧
                oracleFOC (deriv m) p.1 p.2 c T (t p T) = 0) ∧
            ∀ p ∈ K, ∀ T ≥ TK, cK * T ^ γK < t p T := by
  have hm_derivK :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K →
        ∀ s ∈ Set.Icc (1 : Real) T,
          HasDerivAt m (deriv m (MLRM.scalingLaw a b s)) (MLRM.scalingLaw a b s) := by
    intro a b T hp s hs
    exact hrev.hasDerivAt_of_pos
      (MLRM.scalingLaw_pos_of_pos (hvalid hp).1 (lt_of_lt_of_le zero_lt_one hs.1))
  have hm'_negK :
      ∀ ⦃a b T : Real⦄, (a, b) ∈ K →
        ∀ s ∈ Set.Ioo (1 : Real) T, deriv m (MLRM.scalingLaw a b s) < 0 := by
    intro a b T hp s hs
    have harg_pos : 0 < MLRM.scalingLaw a b s :=
      MLRM.scalingLaw_pos_of_pos (hvalid hp).1 (lt_trans zero_lt_one hs.1)
    exact hrev.marginal_negative (MLRM.scalingLaw a b s) (Set.mem_Ici.mpr harg_pos.le)
  exact
    exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_compact
      hrev.continuousOn_nonnegative (fun v hv => hrev.continuousAt_deriv_of_pos hv)
      hrev.continuousWithinAt_deriv_zero
      (hrev.marginal_negative 0 (Set.mem_Ici.mpr le_rfl)) hc hK hne hvalid hconcaveK
      hm_derivK hm'_negK

/--
Local-uniform lower-growth comparison from the local-uniform concavity assumption.

The local assumption supplies an open parameter neighborhood.  Every nonempty
compact set inside that neighborhood satisfies the compact-uniform concavity
premise used by the lower-growth theorem above.
-/
theorem exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_localConcavity
    {m : Real → Real}
    {a b c : Real}
    (hrev : MLRM.RevenueRegular m)
    (hc : MLRM.PositiveCost c)
    (hconcave : MLRM.RevenueConcaveInData a b m) :
    ∃ U : Set (Real × Real),
      IsOpen U ∧
        (a, b) ∈ U ∧
          ∀ K : Set (Real × Real),
            IsCompact K →
              K.Nonempty →
                K ⊆ U →
                  ∃ cK γK : Real,
                    0 < cK ∧ cK ≤ 1 ∧ 0 < γK ∧ γK < 1 ∧
                      ∃ TK : Real,
                        ∃ t : (Real × Real) → Real → Real,
                          (∀ p ∈ K, ∀ T ≥ TK,
                            t p T ∈ Set.Ioo (1 : Real) T ∧
                              IsMaxOn
                                (oracleContinuousProfit m p.1 p.2 c T)
                                (Set.Icc 1 T)
                                (t p T) ∧
                              oracleFOC (deriv m) p.1 p.2 c T (t p T) = 0) ∧
                          ∀ p ∈ K, ∀ T ≥ TK, cK * T ^ γK < t p T := by
  rcases hconcave with ⟨U, hU_open, hab, hU_valid, hU_concave⟩
  refine ⟨U, hU_open, hab, ?_⟩
  intro K hK hne hKU
  exact
    exists_oracleContinuousProfit_optimizer_family_uniform_lower_growth_of_revenueRegular
      hrev hc hK hne (fun p hp => hU_valid (hKU hp)) (fun p hp => hU_concave p (hKU hp))

end MLRM.Oracle
