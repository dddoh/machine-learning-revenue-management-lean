import MLRM.Oracle.ContinuousProfit.Asymptotics.TrialPoints

/-!
# Optimizer windows for continuous oracle asymptotics
-/

noncomputable section

open Filter Topology

namespace MLRM.Oracle

theorem oracle_maximizer_between_trial_points_of_FOC_sign
    {m m' : Real → Real}
    {a b c T t₀ tlow tup : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (_hT : 1 < T)
    (hm_deriv :
      ∀ t ∈ Set.Icc (1 : Real) T,
        HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg : ∀ t ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b t) < 0)
    (hconcave : ConcaveOn ℝ (Set.Icc 1 T) (fun t => m (scalingLaw a b t)))
    (ht₀ : t₀ ∈ Set.Ioo (1 : Real) T)
    (ht₀_zero : oracleFOC m' a b c T t₀ = 0)
    (hlow_mem : tlow ∈ Set.Ioo (1 : Real) T)
    (hup_mem : tup ∈ Set.Ioo (1 : Real) T)
    (hlow_pos : 0 < oracleFOC m' a b c T tlow)
    (hup_neg : oracleFOC m' a b c T tup < 0) :
    tlow < t₀ ∧ t₀ < tup := by
  have hanti : StrictAntiOn (oracleFOC m' a b c T) (Set.Ioo (1 : Real) T) := by
    exact strictAntiOn_oracleFOC_of_concaveOn_of_mDeriv_neg ha hb hconcave hm_deriv hm'_neg
  constructor
  · by_contra hnot
    have hle : t₀ ≤ tlow := by linarith
    have hlt : t₀ < tlow := by
      have hneq : t₀ ≠ tlow := by
        intro heq
        rw [← heq] at hlow_pos
        linarith [ht₀_zero]
      exact lt_of_le_of_ne hle hneq
    have hanti' := hanti ht₀ hlow_mem hlt
    rw [ht₀_zero] at hanti'
    linarith
  · by_contra hnot
    have hge : tup ≤ t₀ := by linarith
    have hlt : tup < t₀ := by
      have hneq : tup ≠ t₀ := by
        intro heq
        rw [heq] at hup_neg
        linarith [ht₀_zero]
      exact lt_of_le_of_ne hge hneq
    have hanti' := hanti hup_mem ht₀ hlt
    rw [ht₀_zero] at hanti'
    linarith

/--
Existence of an interior continuous optimizer to the right of a trial point.

This is the pointwise comparison step used by the compact-uniform lower-growth
argument: a positive FOC value at an interior trial point and the negative
right-endpoint FOC force an FOC root, hence the strict-concavity maximizer, to
lie to the right of the trial point.
-/
theorem exists_oracleContinuousProfit_interior_maximizer_above_trial_of_FOC_pos
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    (hm'_cont_at : ∀ v, 0 < v → ContinuousAt m' v)
    {a b c T tlow : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hc : 0 < c)
    (hT : 1 < T)
    (hm_deriv :
      ∀ t ∈ Set.Icc (1 : Real) T,
        HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg : ∀ t ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b t) < 0)
    (hconcave : ConcaveOn ℝ (Set.Icc 1 T) (fun t => m (scalingLaw a b t)))
    (hlow_mem : tlow ∈ Set.Ioo (1 : Real) T)
    (hlow_pos : 0 < oracleFOC m' a b c T tlow) :
    ∃ t,
      t ∈ Set.Ioo (1 : Real) T ∧
        IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t ∧
        oracleFOC m' a b c T t = 0 ∧
        tlow < t := by
  have hright : oracleFOC m' a b c T T < 0 := by
    rw [oracleFOC_right]
    linarith
  have hcont_Icc :
      ContinuousOn (oracleFOC m' a b c T) (Set.Icc (1 : Real) T) := by
    exact continuousOn_oracleFOC_of_continuousAt_pos hm'_cont_at ha hT.le
  have hcont_trial :
      ContinuousOn (oracleFOC m' a b c T) (Set.Icc tlow T) := by
    exact hcont_Icc.mono fun x hx => ⟨le_trans hlow_mem.1.le hx.1, hx.2⟩
  have hzero_mem :
      (0 : Real) ∈ Set.Ioo (oracleFOC m' a b c T T) (oracleFOC m' a b c T tlow) :=
    ⟨hright, hlow_pos⟩
  have himage :
      (0 : Real) ∈ oracleFOC m' a b c T '' Set.Ioo tlow T := by
    exact (intermediate_value_Ioo' hlow_mem.2.le hcont_trial) hzero_mem
  rcases himage with ⟨t, ht_trial, ht_zero⟩
  have ht : t ∈ Set.Ioo (1 : Real) T := ⟨lt_trans hlow_mem.1 ht_trial.1, ht_trial.2⟩
  have hanti : StrictAntiOn (oracleFOC m' a b c T) (Set.Ioo (1 : Real) T) := by
    exact strictAntiOn_oracleFOC_of_concaveOn_of_mDeriv_neg ha hb hconcave hm_deriv hm'_neg
  have hmax : IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t := by
    exact
      isMaxOn_oracleContinuousProfit_of_oracleFOC_zero_of_continuousOn
        hm_cont_on (a := a) (b := b) (c := c) (T := T) (t₀ := t) ha
        ht.2 ht.1 hm_deriv hanti ht_zero
  exact ⟨t, ht, hmax, ht_zero, ht_trial.1⟩

theorem exists_threshold_oracle_maximizer_one_term_window
    {m m' : Real → Real}
    (hm'_cont_zero : ContinuousWithinAt m' (Set.Ici (0 : Real)) 0)
    {a b c ε : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hc : 0 < c)
    (hm0 : m' 0 < 0)
    (hε : 0 < ε)
    (hεltA : ε < ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real))) :
    ∃ T0 : Real,
      ∀ ⦃T t₀ : Real⦄,
        T0 ≤ T →
        1 < T →
        (∀ t ∈ Set.Icc (1 : Real) T,
          HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t)) →
        (∀ t ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b t) < 0) →
        ConcaveOn ℝ (Set.Icc 1 T) (fun t => m (scalingLaw a b t)) →
        t₀ ∈ Set.Ioo (1 : Real) T →
        oracleFOC m' a b c T t₀ = 0 →
        (((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) - ε) *
            T ^ (1 / (b + 1 : Real)) ∈ Set.Ioo (1 : Real) T →
        (((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) + ε) *
            T ^ (1 / (b + 1 : Real)) ∈ Set.Ioo (1 : Real) T →
        (((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) - ε) *
            T ^ (1 / (b + 1 : Real)) < t₀ ∧
          t₀ < (((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) + ε) *
            T ^ (1 / (b + 1 : Real)) := by
  let A : Real := ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real))
  let Clow : Real := A - ε
  let Cup : Real := A + ε
  have hApos : 0 < A := by
    dsimp [A]
    have hm0pos : 0 < -m' 0 := by linarith
    positivity
  have hClow_pos : 0 < Clow := by
    dsimp [Clow, A]
    linarith
  have hCup_pos : 0 < Cup := by
    dsimp [Cup]
    linarith
  have hlow_event :
      ∀ᶠ T : Real in atTop, 0 < oracleFOC m' a b c T (Clow * T ^ (1 / (b + 1 : Real))) := by
    apply eventually_oracleFOC_trial_pos_of_lt_asymptoticConstant
      (m' := m') (a := a) (b := b) (c := c) (C := Clow) hm'_cont_zero ha hb hc
        hm0 hClow_pos
    dsimp [Clow]
    linarith
  have hup_event :
      ∀ᶠ T : Real in atTop, oracleFOC m' a b c T (Cup * T ^ (1 / (b + 1 : Real))) < 0 := by
    apply eventually_oracleFOC_trial_neg_of_gt_asymptoticConstant
      (m' := m') (a := a) (b := b) (c := c) (C := Cup) hm'_cont_zero ha hb hc
        hm0 hCup_pos
    dsimp [Cup]
    linarith
  have hboth :
      ∀ᶠ T : Real in atTop,
        0 < oracleFOC m' a b c T (Clow * T ^ (1 / (b + 1 : Real))) ∧
          oracleFOC m' a b c T (Cup * T ^ (1 / (b + 1 : Real))) < 0 := by
    exact hlow_event.and hup_event
  rcases Filter.eventually_atTop.mp hboth with ⟨T0, hT0⟩
  refine ⟨T0, ?_⟩
  intro T t₀ hT0_le hT hm_deriv hm'_neg hconcave ht₀ ht₀_zero hlow_mem hup_mem
  have hsign := hT0 T hT0_le
  simpa [A, Clow, Cup] using
    oracle_maximizer_between_trial_points_of_FOC_sign
      (m := m) (m' := m') (a := a) (b := b) (c := c) (T := T) (t₀ := t₀)
      (tlow := Clow * T ^ (1 / (b + 1 : Real)))
      (tup := Cup * T ^ (1 / (b + 1 : Real))) ha hb hT hm_deriv hm'_neg hconcave
      ht₀ ht₀_zero hlow_mem hup_mem hsign.1 hsign.2

theorem exists_threshold_oracle_maximizer_one_term_ratio_window
    {m m' : Real → Real}
    (hm'_cont_zero : ContinuousWithinAt m' (Set.Ici (0 : Real)) 0)
    {a b c ε : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hc : 0 < c)
    (hm0 : m' 0 < 0)
    (hε : 0 < ε)
    (hεltA : ε < ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real))) :
    ∃ T0 : Real,
      ∀ ⦃T t₀ : Real⦄,
        T0 ≤ T →
        1 < T →
        (∀ t ∈ Set.Icc (1 : Real) T,
          HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t)) →
        (∀ t ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b t) < 0) →
        ConcaveOn ℝ (Set.Icc 1 T) (fun t => m (scalingLaw a b t)) →
        t₀ ∈ Set.Ioo (1 : Real) T →
        oracleFOC m' a b c T t₀ = 0 →
        (((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) - ε) *
            T ^ (1 / (b + 1 : Real)) ∈ Set.Ioo (1 : Real) T →
        (((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) + ε) *
            T ^ (1 / (b + 1 : Real)) ∈ Set.Ioo (1 : Real) T →
        ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) - ε <
            t₀ / T ^ (1 / (b + 1 : Real)) ∧
          t₀ / T ^ (1 / (b + 1 : Real)) <
            ((a * b * (-m' 0)) / c) ^ (1 / (b + 1 : Real)) + ε := by
  rcases
      exists_threshold_oracle_maximizer_one_term_window
        (m := m) (m' := m') hm'_cont_zero (a := a) (b := b) (c := c) (ε := ε)
        ha hb hc hm0 hε hεltA with
    ⟨T0, hT0⟩
  refine ⟨T0, ?_⟩
  intro T t₀ hT0_le hT hm_deriv hm'_neg hconcave ht₀ ht₀_zero hlow_mem hup_mem
  have hwindow := hT0 hT0_le hT hm_deriv hm'_neg hconcave ht₀ ht₀_zero hlow_mem hup_mem
  have hpow_pos : 0 < T ^ (1 / (b + 1 : Real)) := by
    positivity
  constructor
  · exact (lt_div_iff₀ hpow_pos).2 hwindow.1
  · exact (div_lt_iff₀ hpow_pos).2 hwindow.2

end MLRM.Oracle
