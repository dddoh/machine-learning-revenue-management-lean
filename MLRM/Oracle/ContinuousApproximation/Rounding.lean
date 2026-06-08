import MLRM.Model.Revenue.Regularity
import MLRM.Oracle.ContinuousProfit.Calculus

/-!
# Rounding from continuous time to integer data sizes

Helpers for comparing a continuous optimizer `t₀` with the integer grid point
`Nat.ceil t₀`.
-/

noncomputable section

open MeasureTheory
open scoped Interval

namespace MLRM.Oracle

/--
If `t₀ ∈ [1,N]`, then its ceiling is an integer grid point in `{1, ..., N}`.
-/
theorem natCeil_mem_Icc_of_mem
    {N : ℕ}
    {t₀ : Real}
    (ht₀_mem : t₀ ∈ Set.Icc 1 (N : Real)) :
    1 ≤ Nat.ceil t₀ ∧ Nat.ceil t₀ ≤ N := by
  constructor
  · have hceil_pos : 0 < Nat.ceil t₀ := by
      exact (Nat.ceil_pos).2 (lt_of_lt_of_le zero_lt_one ht₀_mem.1)
    exact Nat.succ_le_of_lt hceil_pos
  · exact (Nat.ceil_le).2 ht₀_mem.2

/--
Rounding an interior continuous optimizer up to `⌈t₀⌉` loses at most one period
of cost plus one period of revenue: `-(c + m 0)`.
-/
theorem oracleContinuousProfit_natCeil_sub_ge_neg_cost_sub_revenue_zero_of_modelRegular
    {m : Real → Real}
    {a b c t₀ : Real}
    {N : ℕ}
    (hreg : MLRM.ModelRegular a b c m)
    (ht₀_mem : t₀ ∈ Set.Ioo (1 : Real) (N : Real)) :
    -(c + m 0) ≤
      oracleContinuousProfit m a b c (N : Real) (Nat.ceil t₀) -
        oracleContinuousProfit m a b c (N : Real) t₀ := by
  obtain ⟨ha, hb, _hb_lt_one⟩ := hreg.scaling
  have ht₀_Icc : t₀ ∈ Set.Icc (1 : Real) (N : Real) := ⟨ht₀_mem.1.le, ht₀_mem.2.le⟩
  have hk_mem : 1 ≤ Nat.ceil t₀ ∧ Nat.ceil t₀ ≤ N := natCeil_mem_Icc_of_mem ht₀_Icc
  have hk_Icc : ((Nat.ceil t₀ : ℕ) : Real) ∈ Set.Icc (1 : Real) (N : Real) := by
    constructor
    · exact_mod_cast hk_mem.1
    · exact_mod_cast hk_mem.2
  have ht₀_le_k : t₀ ≤ (Nat.ceil t₀ : Real) := Nat.le_ceil t₀
  have ht₀_nonneg : 0 ≤ t₀ := by linarith [ht₀_mem.1]
  have hk_lt_t₀_add_one : (Nat.ceil t₀ : Real) < t₀ + 1 :=
    Nat.ceil_lt_add_one ht₀_nonneg
  have hN_gt_one : (1 : Real) < (N : Real) := lt_trans ht₀_mem.1 ht₀_mem.2
  have hmono :
      StrictMonoOn (fun t => m (scalingLaw a b t)) (Set.Icc (1 : Real) (N : Real)) := by
    exact
      MLRM.strictMonoOn_revenueAtDataSize_of_mDeriv_neg_of_continuousOn
        hreg.continuousOn_revenue ha hb hN_gt_one
        (fun t ht =>
          hreg.hasDerivAt_revenue_of_pos
            (scalingLaw_pos_of_pos ha (lt_of_lt_of_le zero_lt_one ht.1)))
        (fun t ht =>
          hreg.revenue.marginal_negative (scalingLaw a b t)
            (Set.mem_Ici.mpr (scalingLaw_pos_of_pos ha (lt_trans zero_lt_one ht.1)).le))
  have hg_le :
      m (scalingLaw a b t₀) ≤ m (scalingLaw a b (Nat.ceil t₀)) := by
    exact hmono.monotoneOn ht₀_Icc hk_Icc ht₀_le_k
  have hscale_t₀_pos : 0 < scalingLaw a b t₀ :=
    scalingLaw_pos_of_pos ha (lt_trans zero_lt_one ht₀_mem.1)
  have hanti : StrictAntiOn m (Set.Ici (0 : Real)) :=
    strictAntiOn_of_mDeriv_neg_of_continuousOn hreg.continuousOn_revenue
      (fun v hv => hreg.hasDerivAt_revenue_of_pos hv)
      (fun v hv => hreg.revenue.marginal_negative v (Set.mem_Ici.mpr hv.le))
  have hg_t₀_le_m0 : m (scalingLaw a b t₀) ≤ m 0 := by
    exact
      (hanti (by simp) (Set.mem_Ici.mpr hscale_t₀_pos.le) hscale_t₀_pos).le
  have hg_t₀_nonneg : 0 ≤ m (scalingLaw a b t₀) :=
    hreg.revenue.nonnegative (scalingLaw a b t₀) (Set.mem_Ici.mpr hscale_t₀_pos.le)
  have hint_k :
      IntervalIntegrable (fun u => m (scalingLaw a b u)) volume
        (1 : Real) (Nat.ceil t₀ : Real) := by
    simpa [MLRM.revenueAtDataSize] using
      MLRM.intervalIntegrable_revenueAtDataSize_of_continuousOn
        hreg.continuousOn_revenue (a := a) (b := b) ha hk_Icc.1
  have hint_t₀ :
      IntervalIntegrable (fun u => m (scalingLaw a b u)) volume (1 : Real) t₀ := by
    simpa [MLRM.revenueAtDataSize] using
      MLRM.intervalIntegrable_revenueAtDataSize_of_continuousOn
        hreg.continuousOn_revenue (a := a) (b := b) ha ht₀_mem.1.le
  have hsplit :
      (∫ u in (1 : Real)..(Nat.ceil t₀ : Real), m (scalingLaw a b u)) -
          ∫ u in (1 : Real)..t₀, m (scalingLaw a b u) =
        ∫ u in t₀..(Nat.ceil t₀ : Real), m (scalingLaw a b u) := by
    simpa using
      (intervalIntegral.integral_interval_sub_left
        (f := fun u => m (scalingLaw a b u)) hint_k hint_t₀)
  have hint_nonneg :
      0 ≤ ∫ u in t₀..(Nat.ceil t₀ : Real), m (scalingLaw a b u) := by
    refine intervalIntegral.integral_nonneg ht₀_le_k ?_
    intro u hu
    have hu_pos : 0 < u := by linarith [ht₀_mem.1, hu.1]
    exact
      hreg.revenue.nonnegative (scalingLaw a b u)
        (Set.mem_Ici.mpr (scalingLaw_pos_of_pos ha hu_pos).le)
  have hdelta_nonneg : 0 ≤ (Nat.ceil t₀ : Real) - t₀ := by linarith
  have hdelta_le_one : (Nat.ceil t₀ : Real) - t₀ ≤ 1 := by linarith
  have hcost_ge : -c ≤ -c * ((Nat.ceil t₀ : Real) - t₀) := by
    have hc : 0 < c := hreg.cost
    nlinarith
  have htail_nonneg : 0 ≤ (N : Real) - (Nat.ceil t₀ : Real) := by
    exact sub_nonneg.mpr (by exact_mod_cast hk_mem.2)
  have hgdiff_nonneg :
      0 ≤ m (scalingLaw a b (Nat.ceil t₀)) - m (scalingLaw a b t₀) := by
    exact sub_nonneg.mpr hg_le
  have htail_ge :
      -m 0 ≤
        ((N : Real) - (Nat.ceil t₀ : Real)) * m (scalingLaw a b (Nat.ceil t₀)) -
          ((N : Real) - t₀) * m (scalingLaw a b t₀) := by
    have hdecomp :
        ((N : Real) - (Nat.ceil t₀ : Real)) * m (scalingLaw a b (Nat.ceil t₀)) -
            ((N : Real) - t₀) * m (scalingLaw a b t₀) =
          ((N : Real) - (Nat.ceil t₀ : Real)) *
              (m (scalingLaw a b (Nat.ceil t₀)) - m (scalingLaw a b t₀)) -
            ((Nat.ceil t₀ : Real) - t₀) * m (scalingLaw a b t₀) := by
      ring
    have hfirst_nonneg :
        0 ≤
          ((N : Real) - (Nat.ceil t₀ : Real)) *
            (m (scalingLaw a b (Nat.ceil t₀)) - m (scalingLaw a b t₀)) :=
      mul_nonneg htail_nonneg hgdiff_nonneg
    have hsecond_le :
        ((Nat.ceil t₀ : Real) - t₀) * m (scalingLaw a b t₀) ≤ m 0 := by
      nlinarith
    rw [hdecomp]
    nlinarith
  have hprofit_diff :
      oracleContinuousProfit m a b c (N : Real) (Nat.ceil t₀) -
          oracleContinuousProfit m a b c (N : Real) t₀ =
        -c * ((Nat.ceil t₀ : Real) - t₀) +
          (((N : Real) - (Nat.ceil t₀ : Real)) * m (scalingLaw a b (Nat.ceil t₀)) -
            ((N : Real) - t₀) * m (scalingLaw a b t₀)) +
          ∫ u in t₀..(Nat.ceil t₀ : Real), m (scalingLaw a b u) := by
    dsimp [oracleContinuousProfit]
    rw [← hsplit]
    ring
  rw [hprofit_diff]
  nlinarith

end MLRM.Oracle
