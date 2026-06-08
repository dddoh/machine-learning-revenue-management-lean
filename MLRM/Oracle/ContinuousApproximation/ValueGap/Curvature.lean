import MLRM.Oracle.ContinuousApproximation.PointwiseError.Bounds
import MLRM.Oracle.ContinuousApproximation.Rounding
import MLRM.Oracle.DiscreteProfit.Argmax

/-!
# Value-gap bounds from curvature

The older continuous-to-discrete value-gap route: combine pointwise error
nonnegativity, discrete optimality, and a local curvature lower bound.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped Interval

namespace MLRM.Oracle

/--
At any feasible integer `n`, discrete profit is at most the continuous optimum
plus the crude revenue range `m(0)-m(a)`.
-/
theorem discreteProfit_sub_le_of_isMaxOn
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    {a b c T t₀ : Real}
    {n : ℕ}
    (hn : 1 ≤ n)
    (hnT : (n : Real) ≤ T)
    (ha : 0 < a)
    (hb : 0 < b)
    (hm_deriv_scaling : ∀ t, 1 ≤ t → HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg_scaling : ∀ t, 1 < t → m' (scalingLaw a b t) < 0)
    (hm_deriv : ∀ v, 0 ≤ v → HasDerivAt m (m' v) v)
    (hm'_neg : ∀ v, 0 < v → m' v < 0)
    (hmax : IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t₀) :
    discreteProfit m a b c T n - oracleContinuousProfit m a b c T t₀ ≤ m 0 - m a := by
  rw [isMaxOn_iff] at hmax
  have hn_mem : (n : Real) ∈ Set.Icc (1 : Real) T := by
    constructor
    · exact_mod_cast hn
    · exact hnT
  have hcont_le :
      oracleContinuousProfit m a b c T n ≤ oracleContinuousProfit m a b c T t₀ :=
    hmax n hn_mem
  have herr_le :
      pointwiseErrorNat m a b c T n ≤ m 0 - m a := by
    exact
      pointwiseErrorNat_uniform_upper_bound_of_one_le
        (m := m) (m' := m') hm_cont.continuousOn (a := a) (b := b) (c := c) (T := T)
        ha hb hm_deriv_scaling hm'_neg_scaling hm_deriv hm'_neg hn
  calc
    discreteProfit m a b c T n - oracleContinuousProfit m a b c T t₀
        =
      pointwiseErrorNat m a b c T n +
        (oracleContinuousProfit m a b c T n - oracleContinuousProfit m a b c T t₀) := by
          rw [pointwiseErrorNat]
          ring
    _ ≤ pointwiseErrorNat m a b c T n := by linarith
    _ ≤ m 0 - m a := herr_le

/--
If the pointwise error at grid point `k` is nonnegative, discrete optimality
transfers the continuous-profit gap at `k` to the selected discrete optimizer.
-/
theorem oracleContinuousProfit_sub_le_discreteProfit_sub_of_pointwiseError_nonneg
    {m : Real → Real}
    {a b c T t₀ : Real}
    {k nStar : ℕ}
    (hk_nonneg : 0 ≤ pointwiseErrorNat m a b c T k)
    (hdisc : discreteProfit m a b c T k ≤ discreteProfit m a b c T nStar) :
    oracleContinuousProfit m a b c T k - oracleContinuousProfit m a b c T t₀ ≤
      discreteProfit m a b c T nStar - oracleContinuousProfit m a b c T t₀ := by
  have hk_le : oracleContinuousProfit m a b c T k ≤ discreteProfit m a b c T k := by
    rw [pointwiseErrorNat] at hk_nonneg
    linarith
  linarith

/--
A curvature lower bound at a grid point `k` and the crude upper bound together
sandwich the discrete-continuous value gap.
-/
theorem valueGap_bounds_of_curvatureBound
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    {a b c T t₀ K : Real}
    {nStar k : ℕ}
    (hnStar : 1 ≤ nStar)
    (hnStarT : (nStar : Real) ≤ T)
    (ha : 0 < a)
    (hb : 0 < b)
    (hm_deriv_scaling : ∀ t, 1 ≤ t → HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg_scaling : ∀ t, 1 < t → m' (scalingLaw a b t) < 0)
    (hm_deriv : ∀ v, 0 ≤ v → HasDerivAt m (m' v) v)
    (hm'_neg : ∀ v, 0 < v → m' v < 0)
    (hmax_cont : IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t₀)
    (hk_nonneg : 0 ≤ pointwiseErrorNat m a b c T k)
    (hdisc : discreteProfit m a b c T k ≤ discreteProfit m a b c T nStar)
    (hcurv : -K ≤ oracleContinuousProfit m a b c T k - oracleContinuousProfit m a b c T t₀) :
    -K ≤ discreteProfit m a b c T nStar - oracleContinuousProfit m a b c T t₀ ∧
      discreteProfit m a b c T nStar - oracleContinuousProfit m a b c T t₀ ≤ m 0 - m a := by
  constructor
  · have hlower :
        oracleContinuousProfit m a b c T k - oracleContinuousProfit m a b c T t₀ ≤
          discreteProfit m a b c T nStar - oracleContinuousProfit m a b c T t₀ := by
      exact
        oracleContinuousProfit_sub_le_discreteProfit_sub_of_pointwiseError_nonneg
          (m := m) (a := a) (b := b) (c := c) (T := T) (t₀ := t₀)
          (k := k) (nStar := nStar) hk_nonneg hdisc
    linarith
  · exact
      discreteProfit_sub_le_of_isMaxOn
        (m := m) (m' := m') hm_cont (a := a) (b := b) (c := c) (T := T) (t₀ := t₀)
        (n := nStar) hnStar hnStarT ha hb hm_deriv_scaling hm'_neg_scaling
        hm_deriv hm'_neg hmax_cont

/--
The two-sided curvature sandwich yields an absolute value-gap bound by
`max K (m(0)-m(a))`.
-/
theorem abs_valueGap_le_max_of_curvatureBound
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    {a b c T t₀ K : Real}
    {nStar k : ℕ}
    (hnStar : 1 ≤ nStar)
    (hnStarT : (nStar : Real) ≤ T)
    (ha : 0 < a)
    (hb : 0 < b)
    (hm_deriv_scaling : ∀ t, 1 ≤ t → HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg_scaling : ∀ t, 1 < t → m' (scalingLaw a b t) < 0)
    (hm_deriv : ∀ v, 0 ≤ v → HasDerivAt m (m' v) v)
    (hm'_neg : ∀ v, 0 < v → m' v < 0)
    (hmax_cont : IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t₀)
    (hk_nonneg : 0 ≤ pointwiseErrorNat m a b c T k)
    (hdisc : discreteProfit m a b c T k ≤ discreteProfit m a b c T nStar)
    (hcurv : -K ≤ oracleContinuousProfit m a b c T k - oracleContinuousProfit m a b c T t₀) :
    |discreteProfit m a b c T nStar - oracleContinuousProfit m a b c T t₀| ≤
      max K (m 0 - m a) := by
  have hbounds :=
    valueGap_bounds_of_curvatureBound
      (m := m) (m' := m') hm_cont (a := a) (b := b) (c := c) (T := T) (t₀ := t₀)
      (K := K) (nStar := nStar) (k := k) hnStar hnStarT ha hb hm_deriv_scaling
      hm'_neg_scaling hm_deriv hm'_neg hmax_cont hk_nonneg hdisc hcurv
  have hupper_nonneg : 0 ≤ m 0 - m a := by
    have hanti : StrictAntiOn m (Set.Ici (0 : Real)) :=
      strictAntiOn_of_mDeriv_neg hm_cont hm_deriv hm'_neg
    have ha_mem : a ∈ Set.Ici (0 : Real) := ha.le
    have hzero_mem : (0 : Real) ∈ Set.Ici (0 : Real) := by simp
    have hm_le : m a ≤ m 0 := (hanti hzero_mem ha_mem ha).le
    linarith
  refine abs_le.mpr ?_
  constructor
  · have hlower_max : -max K (m 0 - m a) ≤ -K := by
      have hK_le_max : K ≤ max K (m 0 - m a) := le_max_left _ _
      linarith
    linarith [hbounds.1, hlower_max]
  · have hupper_max : m 0 - m a ≤ max K (m 0 - m a) := le_max_right _ _
    linarith [hbounds.2, hupper_max]

/--
For integer horizon `N`, applying the curvature route at `⌈t₀⌉` gives the
finite-grid absolute value-gap bound.
-/
theorem abs_value_gap_le_max_nat_horizon
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    {a b c t₀ K : Real}
    {N nStar : ℕ}
    (hnStar : 1 ≤ nStar)
    (hnStarN : nStar ≤ N)
    (ha : 0 < a)
    (hb : 0 < b)
    (hm_deriv_scaling : ∀ t, 1 ≤ t → HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg_scaling : ∀ t, 1 < t → m' (scalingLaw a b t) < 0)
    (hm_deriv : ∀ v, 0 ≤ v → HasDerivAt m (m' v) v)
    (hm'_neg : ∀ v, 0 < v → m' v < 0)
    (ht₀_mem : t₀ ∈ Set.Icc 1 (N : Real))
    (hmax_disc :
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
        discreteProfit m a b c (N : Real) n ≤
          discreteProfit m a b c (N : Real) nStar)
    (hmax_cont : IsMaxOn (oracleContinuousProfit m a b c (N : Real)) (Set.Icc 1 (N : Real)) t₀)
    (hcurv :
      -K ≤
        oracleContinuousProfit m a b c (N : Real) (Nat.ceil t₀) -
          oracleContinuousProfit m a b c (N : Real) t₀) :
    |discreteProfit m a b c (N : Real) nStar -
        oracleContinuousProfit m a b c (N : Real) t₀| ≤
      max K (m 0 - m a) := by
  have hk_mem : 1 ≤ Nat.ceil t₀ ∧ Nat.ceil t₀ ≤ N := natCeil_mem_Icc_of_mem ht₀_mem
  have hk_nonneg : 0 ≤ pointwiseErrorNat m a b c (N : Real) (Nat.ceil t₀) := by
    exact
      pointwiseErrorNat_nonneg_of_one_le
        (m := m) (m' := m') hm_cont.continuousOn (a := a) (b := b) (c := c)
        (T := (N : Real)) ha hb
        hm_deriv_scaling hm'_neg_scaling hk_mem.1
  have hdisc :
      discreteProfit m a b c (N : Real) (Nat.ceil t₀) ≤
        discreteProfit m a b c (N : Real) nStar := by
    exact hmax_disc (Nat.ceil t₀) hk_mem.1 hk_mem.2
  have hnStarT : (nStar : Real) ≤ (N : Real) := by
    exact_mod_cast hnStarN
  exact
    abs_valueGap_le_max_of_curvatureBound
      (m := m) (m' := m') hm_cont (a := a) (b := b) (c := c) (T := (N : Real))
      (t₀ := t₀) (K := K) (nStar := nStar) (k := Nat.ceil t₀) hnStar hnStarT
      ha hb hm_deriv_scaling hm'_neg_scaling hm_deriv hm'_neg hmax_cont hk_nonneg hdisc hcurv

/--
There exists a discrete maximizer whose value gap to the continuous optimum is
bounded by the curvature-based finite-grid estimate.
-/
theorem exists_discrete_argmax_with_value_gap
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    {a b c t₀ K : Real}
    {N : ℕ}
    (hN : 1 ≤ N)
    (ha : 0 < a)
    (hb : 0 < b)
    (hm_deriv_scaling : ∀ t, 1 ≤ t → HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg_scaling : ∀ t, 1 < t → m' (scalingLaw a b t) < 0)
    (hm_deriv : ∀ v, 0 ≤ v → HasDerivAt m (m' v) v)
    (hm'_neg : ∀ v, 0 < v → m' v < 0)
    (ht₀_mem : t₀ ∈ Set.Icc 1 (N : Real))
    (hmax_cont : IsMaxOn (oracleContinuousProfit m a b c (N : Real)) (Set.Icc 1 (N : Real)) t₀)
    (hcurv :
      -K ≤
        oracleContinuousProfit m a b c (N : Real) (Nat.ceil t₀) -
          oracleContinuousProfit m a b c (N : Real) t₀) :
    ∃ nStar,
      1 ≤ nStar ∧
        nStar ≤ N ∧
        (∀ n : ℕ, 1 ≤ n → n ≤ N →
          discreteProfit m a b c (N : Real) n ≤
            discreteProfit m a b c (N : Real) nStar) ∧
        |discreteProfit m a b c (N : Real) nStar -
            oracleContinuousProfit m a b c (N : Real) t₀| ≤
          max K (m 0 - m a) := by
  rcases
    exists_discrete_argmax_nat_horizon
      (m := m) (a := a) (b := b) (c := c) (N := N) hN with
    ⟨nStar, hnStar, hnStarN, hmax_disc⟩
  refine ⟨nStar, hnStar, hnStarN, hmax_disc, ?_⟩
  exact
    abs_value_gap_le_max_nat_horizon
      (m := m) (m' := m') hm_cont (a := a) (b := b) (c := c) (t₀ := t₀)
      (K := K) (N := N) (nStar := nStar) hnStar hnStarN ha hb
      hm_deriv_scaling hm'_neg_scaling hm_deriv hm'_neg ht₀_mem hmax_disc hmax_cont hcurv

end MLRM.Oracle
