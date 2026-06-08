import MLRM.Oracle.ContinuousProfit.Calculus
import MLRM.Oracle.DiscreteProfit

/-!
# Basic pointwise continuous-approximation error

Definitions and one-step identities for the Riemann-sum error comparing
`discreteProfit` with `oracleContinuousProfit` at the same integer data size.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped Interval

namespace MLRM.Oracle

/-! ## Discrete-continuous error -/

/--
The pointwise approximation error is the gap between the discrete objective at
integer `n` and the continuous relaxation evaluated at the same `n`.
-/
def pointwiseErrorNat
    (m : Real → Real)
    (a b c T : Real)
    (n : ℕ) : Real :=
  discreteProfit m a b c T n - oracleContinuousProfit m a b c T n

/--
For `n ≥ 1`, the pointwise error equals a Riemann-sum revenue term minus the
matching continuous integral.
-/
theorem pointwiseErrorNat_eq
    {m : Real → Real}
    {a b c T : Real}
    {n : ℕ}
    (hn : 1 ≤ n) :
    pointwiseErrorNat m a b c T n =
      Finset.sum (Finset.Ioc 1 n) (fun k => m (scalingLaw a b k)) -
        (∫ u in (1 : Real)..(n : Real), m (scalingLaw a b u)) := by
  have hsplit :
      Finset.sum (Finset.Ioc 0 n) (fun k => m (scalingLaw a b k)) =
        m a + Finset.sum (Finset.Ioc 1 n) (fun k => m (scalingLaw a b k)) := by
    have hIoc : Finset.Ioc 0 n = Finset.Icc 1 n := by
      ext k
      simp [Nat.succ_le_iff]
    rw [hIoc]
    symm
    simpa [scalingLaw] using
      (Finset.add_sum_Ioc_eq_sum_Icc (f := fun k : ℕ => m (scalingLaw a b k)) hn)
  rw [pointwiseErrorNat, discreteProfit, oracleContinuousProfit, hsplit]
  simp
  ring

/--
The increment of the pointwise error from `n` to `n+1` is the right-endpoint
rectangle error over the interval `[n,n+1]`.
-/
theorem pointwiseErrorNat_succ_sub
    {m : Real → Real}
    {a b c T : Real}
    {n : ℕ}
    (hn : 1 ≤ n)
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    (ha : 0 < a) :
    pointwiseErrorNat m a b c T (n + 1) - pointwiseErrorNat m a b c T n =
      m (scalingLaw a b (n + 1)) -
        ∫ u in (n : Real)..((n : Real) + 1), m (scalingLaw a b u) := by
  have hn1 : 1 ≤ n + 1 := by omega
  have hsum :
      Finset.sum (Finset.Ioc 1 (n + 1)) (fun k => m (scalingLaw a b k)) -
        Finset.sum (Finset.Ioc 1 n) (fun k => m (scalingLaw a b k)) =
      m (scalingLaw a b (n + 1)) := by
    have hsum' :
        Finset.sum (Finset.Ioc 1 n) (fun k => m (scalingLaw a b k)) +
          Finset.sum (Finset.Ioc n (n + 1)) (fun k => m (scalingLaw a b k)) =
        Finset.sum (Finset.Ioc 1 (n + 1)) (fun k => m (scalingLaw a b k)) := by
      simpa using
        (Finset.sum_Ioc_consecutive
          (f := fun k => m (scalingLaw a b k))
          (show 1 ≤ n by exact hn)
          (show n ≤ n + 1 by omega))
    have hsingleton :
        Finset.sum (Finset.Ioc n (n + 1)) (fun k => m (scalingLaw a b k)) =
          m (scalingLaw a b (n + 1)) := by
      simp
    linarith [hsum', hsingleton]
  have hint₁ : IntervalIntegrable (fun u => m (scalingLaw a b u)) volume 1 (n : Real) := by
    simpa [MLRM.revenueAtDataSize] using
      MLRM.intervalIntegrable_revenueAtDataSize_of_continuousOn hm_cont_on
        (a := a) (b := b) ha (by exact_mod_cast hn)
  have hint₂ :
      IntervalIntegrable (fun u => m (scalingLaw a b u)) volume 1 (n + 1 : ℝ) := by
    simpa [MLRM.revenueAtDataSize] using
      MLRM.intervalIntegrable_revenueAtDataSize_of_continuousOn hm_cont_on
        (a := a) (b := b) ha (by exact_mod_cast hn1)
  set A : Real := ∫ u in (1 : Real)..((n : Real) + 1), m (scalingLaw a b u)
  set B : Real := ∫ u in (1 : Real)..(n : Real), m (scalingLaw a b u)
  set C : Real := ∫ u in (n : Real)..((n : Real) + 1), m (scalingLaw a b u)
  have hint_diff :
      A - B = C := by
    dsimp [A, B, C]
    simpa using
      (intervalIntegral.integral_interval_sub_left
        (f := fun u => m (scalingLaw a b u)) hint₂ hint₁)
  rw [pointwiseErrorNat_eq (a := a) (b := b) (c := c) (T := T) hn1,
    pointwiseErrorNat_eq (a := a) (b := b) (c := c) (T := T) hn]
  norm_num
  calc
    (Finset.sum (Finset.Ioc 1 (n + 1)) (fun k => m (scalingLaw a b k)) - A) -
      (Finset.sum (Finset.Ioc 1 n) (fun k => m (scalingLaw a b k)) - B)
        =
      (Finset.sum (Finset.Ioc 1 (n + 1)) (fun k => m (scalingLaw a b k)) -
          Finset.sum (Finset.Ioc 1 n) (fun k => m (scalingLaw a b k))) -
        (A - B) := by ring
    _ = m (scalingLaw a b (n + 1)) - (A - B) := by rw [hsum]
    _ = m (scalingLaw a b (n + 1)) - C := by
      exact congrArg (fun z => m (scalingLaw a b (n + 1)) - z) hint_diff
    _ = m (scalingLaw a b (n + 1)) -
        ∫ u in (n : Real)..((n : Real) + 1), m (scalingLaw a b u) := by
      rfl

/--
When revenue as a function of data size is increasing, each one-step
right-endpoint rectangle error lies between `0` and the endpoint revenue gain.
-/
theorem pointwiseErrorNat_succ_sub_bounds
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b c T : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    {n : ℕ}
    (hn : 1 ≤ n)
    (hm_deriv : ∀ t ∈ Set.Icc (1 : Real) ((n : Real) + 1),
      HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg : ∀ t ∈ Set.Ioo (1 : Real) ((n : Real) + 1),
      m' (scalingLaw a b t) < 0) :
    0 ≤ pointwiseErrorNat m a b c T (n + 1) - pointwiseErrorNat m a b c T n ∧
      pointwiseErrorNat m a b c T (n + 1) - pointwiseErrorNat m a b c T n ≤
        m (scalingLaw a b (n + 1)) - m (scalingLaw a b n) := by
  have hn_real : (1 : Real) ≤ n := by
    exact_mod_cast hn
  have hn_lt : (1 : Real) < (n : Real) + 1 := by
    linarith
  have hmono :
      StrictMonoOn (fun t => m (scalingLaw a b t)) (Set.Icc 1 ((n : Real) + 1)) := by
    exact
      MLRM.strictMonoOn_revenueAtDataSize_of_mDeriv_neg_of_continuousOn
        hm_cont_on ha hb hn_lt hm_deriv hm'_neg
  have hmono_on : MonotoneOn (fun t => m (scalingLaw a b t)) (Set.Icc 1 ((n : Real) + 1)) :=
    hmono.monotoneOn
  have hint :
      IntervalIntegrable
        (fun u => m (scalingLaw a b u)) volume (n : Real) ((n : Real) + 1) := by
    have hcont_local :
        ContinuousOn (fun u => m (scalingLaw a b u)) (Set.Icc (n : Real) ((n : Real) + 1)) := by
      exact
        (MLRM.continuousOn_revenueAtDataSize_Icc_of_continuousOn
          hm_cont_on (a := a) (b := b) (T := (n : Real) + 1) ha).mono
          (fun x hx => ⟨le_trans hn_real hx.1, hx.2⟩)
    have hcont_u :
        ContinuousOn (fun u => m (scalingLaw a b u)) (Set.uIcc (n : Real) ((n : Real) + 1)) := by
      simpa [Set.uIcc_of_le (by linarith : (n : Real) ≤ (n : Real) + 1)] using hcont_local
    exact hcont_u.intervalIntegrable
  have h_upper_fun :
      ∀ x ∈ Set.Icc (n : Real) ((n : Real) + 1),
        m (scalingLaw a b x) ≤ m (scalingLaw a b (n + 1)) := by
    intro x hx
    have hx' : x ∈ Set.Icc (1 : Real) ((n : Real) + 1) := by
      constructor
      · exact le_trans hn_real hx.1
      · exact hx.2
    have hn1' : ((n : Real) + 1) ∈ Set.Icc (1 : Real) ((n : Real) + 1) := by
      constructor
      · exact le_of_lt hn_lt
      · rfl
    exact hmono_on hx' hn1' hx.2
  have h_lower_fun :
      ∀ x ∈ Set.Icc (n : Real) ((n : Real) + 1),
        m (scalingLaw a b n) ≤ m (scalingLaw a b x) := by
    intro x hx
    have hn' : (n : Real) ∈ Set.Icc (1 : Real) ((n : Real) + 1) := by
      constructor
      · exact hn_real
      · linarith
    have hx' : x ∈ Set.Icc (1 : Real) ((n : Real) + 1) := by
      constructor
      · exact le_trans hn_real hx.1
      · exact hx.2
    exact hmono_on hn' hx' hx.1
  have h_int_le_right :
      ∫ u in (n : Real)..((n : Real) + 1), m (scalingLaw a b u) ≤
        ∫ u in (n : Real)..((n : Real) + 1), m (scalingLaw a b (n + 1)) := by
    refine intervalIntegral.integral_mono_on ?_ hint ?_ ?_
    · linarith
    · simp
    · intro x hx
      exact h_upper_fun x hx
  have h_left_le_int :
      ∫ u in (n : Real)..((n : Real) + 1), m (scalingLaw a b n) ≤
        ∫ u in (n : Real)..((n : Real) + 1), m (scalingLaw a b u) := by
    refine intervalIntegral.integral_mono_on ?_ ?_ hint ?_
    · linarith
    · simp
    · intro x hx
      exact h_lower_fun x hx
  have h_const_right :
      ∫ u in (n : Real)..((n : Real) + 1), m (scalingLaw a b (n + 1)) =
        m (scalingLaw a b (n + 1)) := by
    simp
  have h_const_left :
      ∫ u in (n : Real)..((n : Real) + 1), m (scalingLaw a b n) =
        m (scalingLaw a b n) := by
    simp
  rw [pointwiseErrorNat_succ_sub (a := a) (b := b) (c := c) (T := T) hn hm_cont_on ha]
  constructor
  · rw [← h_const_right]
    linarith
  · rw [← h_const_left]
    linarith

end MLRM.Oracle
