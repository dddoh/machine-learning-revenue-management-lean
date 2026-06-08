import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic
import MLRM.Model.ScalingLaw

/-!
# Front-loading data acquisition

This file formalizes the front-loading observation from Section 2.  The result
is kept separate from `Discrete` because later sections mainly reuse the
stopping-count objective rather than arbitrary acquisition schedules.
-/

noncomputable section

open scoped BigOperators

namespace MLRM.Oracle

/-- Number of data-acquisition periods completed by period `t` under schedule `τ`. -/
def dataSize (τ : ℕ → ℕ) (n t : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun k => τ k ≤ t).card

/-- Data size under the front-loaded schedule with total data size `n`. -/
def frontLoadedDataSize (n t : ℕ) : ℕ :=
  min n t

/-- The front-loaded acquisition schedule collects the `k`-th data point in period `k`. -/
def frontLoadedSchedule (k : ℕ) : ℕ :=
  k

/--
TeX step: for the front-loaded schedule `τ^FL = (1, ..., n)`, the cumulative
data size in period `t` is `min n t`.
-/
theorem dataSize_frontLoadedSchedule
    (n t : ℕ) :
    dataSize frontLoadedSchedule n t = frontLoadedDataSize n t := by
  have hfilter :
      ((Finset.Icc 1 n).filter fun k => frontLoadedSchedule k ≤ t) =
        Finset.Icc 1 (min n t) := by
    ext k
    simp [frontLoadedSchedule, and_assoc]
  rw [dataSize, frontLoadedDataSize, hfilter]
  simp

/--
A schedule respects the natural order of acquisitions if the `k`-th acquisition
does not occur before period `k`.
-/
def ScheduleRespectsIndex (τ : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 1 n, k ≤ τ k

/-- The acquisition schedule is strictly increasing on adjacent indices. -/
def StrictAcquisitionSchedule (τ : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k < n → τ k < τ (k + 1)

/--
TeX step: since acquisition periods are integers and the schedule is strictly
increasing from `τ 1 = 1`, the `k`-th acquisition cannot occur before period
`k`.
-/
theorem scheduleRespectsIndex_of_first_eq_one_of_strict
    {τ : ℕ → ℕ}
    {n : ℕ}
    (hfirst : τ 1 = 1)
    (hstrict : StrictAcquisitionSchedule τ n) :
    ScheduleRespectsIndex τ n := by
  intro k hk
  rcases Finset.mem_Icc.mp hk with ⟨hk_one, hk_n⟩
  induction k with
  | zero =>
      omega
  | succ k ih =>
      by_cases hk_zero : k = 0
      · subst hk_zero
        simp [hfirst]
      · have hk_pos : 1 ≤ k := Nat.succ_le_iff.mp (Nat.pos_of_ne_zero hk_zero)
        have hk_le_n : k ≤ n := le_trans (Nat.le_succ k) hk_n
        have hk_mem : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk_pos, hk_le_n⟩
        have hk_le_tau : k ≤ τ k := ih hk_mem hk_pos hk_le_n
        have hk_lt_n : k < n := lt_of_lt_of_le (Nat.lt_succ_self k) hk_n
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hk_le_tau (hstrict k hk_pos hk_lt_n))

/--
TeX step: if `τ k ≥ k` for every acquisition index, then the cumulative data
size under `τ` is bounded by the front-loaded cumulative data size in every
period.
-/
theorem dataSize_le_frontLoadedDataSize_of_respectsIndex
    {τ : ℕ → ℕ}
    {n t : ℕ}
    (hτ : ScheduleRespectsIndex τ n) :
    dataSize τ n t ≤ frontLoadedDataSize n t := by
  rw [dataSize, frontLoadedDataSize]
  have hsubset :
      ((Finset.Icc 1 n).filter fun k => τ k ≤ t) ⊆ Finset.Icc 1 (min n t) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rcases hk with ⟨hk_range, hk_time⟩
    rcases Finset.mem_Icc.mp hk_range with ⟨hk_one, hk_n⟩
    exact Finset.mem_Icc.mpr ⟨hk_one, le_min hk_n (le_trans (hτ k hk_range) hk_time)⟩
  calc
    ((Finset.Icc 1 n).filter fun k => τ k ≤ t).card ≤
        (Finset.Icc 1 (min n t)).card := Finset.card_le_card hsubset
    _ ≤ min n t := by simp

/-- Profit from an arbitrary data-acquisition schedule with total data size `n`. -/
def scheduleProfit
    (m : Real → Real)
    (a b c : Real)
    (T n : ℕ)
    (τ : ℕ → ℕ) : Real :=
  -c * (n : Real) +
    Finset.sum (Finset.Icc 1 T) (fun t =>
      m (MLRM.scalingLaw a b (dataSize τ n t)))

/-- Profit from the front-loaded schedule with total data size `n`. -/
def frontLoadedScheduleProfit
    (m : Real → Real)
    (a b c : Real)
    (T n : ℕ) : Real :=
  scheduleProfit m a b c T n frontLoadedSchedule

/--
Under the regularity assumption, revenue weakly improves with additional data
after composing with the scaling law.

TeX step: `x ↦ a x^{-b}` is decreasing on positive data sizes and `m` is
decreasing by `ass_regularity`, so `x ↦ m(a x^{-b})` is weakly increasing.

REUSABLE: This model-level monotonicity fact is likely to be reused outside the
front-loading argument.
-/
theorem revenueWeaklyImprovesWithData_of_modelRegular
    {m : Real → Real}
    {a b c : Real}
    (hreg : MLRM.ModelRegular a b c m) :
    ∀ {i j : ℕ}, 1 ≤ i → i ≤ j →
      m (MLRM.scalingLaw a b i) ≤ m (MLRM.scalingLaw a b j) := by
  obtain ⟨ha, hb, _hb_lt_one⟩ := hreg.scaling
  have hanti : StrictAntiOn m (Set.Ici (0 : Real)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici (0 : Real))
    · exact hreg.revenue.c2.continuousOn
    · intro x hx
      exact hreg.revenue.marginal_negative x (interior_subset hx)
  intro i j hi hij
  have hi_real : 1 ≤ (i : Real) := by exact_mod_cast hi
  have hj_real : 1 ≤ (j : Real) := by exact_mod_cast le_trans hi hij
  have hij_real : (i : Real) ≤ (j : Real) := by exact_mod_cast hij
  have hscale_i_mem : MLRM.scalingLaw a b i ∈ Set.Ici (0 : Real) :=
    (MLRM.scalingLaw_mem_Icc ha hb hi_real).1
  have hscale_j_mem : MLRM.scalingLaw a b j ∈ Set.Ici (0 : Real) :=
    (MLRM.scalingLaw_mem_Icc ha hb hj_real).1
  have hscale_le : MLRM.scalingLaw a b j ≤ MLRM.scalingLaw a b i := by
    have hi_pos : 0 < (i : Real) := by linarith
    have hpow_le : (j : Real) ^ (-b) ≤ (i : Real) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos hi_pos hij_real (by linarith)
    rw [MLRM.scalingLaw, MLRM.scalingLaw]
    nlinarith [mul_le_mul_of_nonneg_left hpow_le (le_of_lt ha)]
  by_cases hscale_eq : MLRM.scalingLaw a b j = MLRM.scalingLaw a b i
  · simp [hscale_eq]
  · exact le_of_lt (hanti hscale_j_mem hscale_i_mem (lt_of_le_of_ne hscale_le hscale_eq))

/--
Front-loading data collection weakly increases profit whenever it weakly
dominates the schedule's cumulative data size in every period.

TeX step: apply the period-by-period revenue comparison and keep the same total
cost `cn`.
-/
theorem scheduleProfit_le_frontLoaded_of_dataSize_le
    {m : Real → Real}
    {a b c : Real}
    {T n : ℕ}
    {τ : ℕ → ℕ}
    (hrevenue :
      ∀ {i j : ℕ}, 1 ≤ i → i ≤ j →
        m (MLRM.scalingLaw a b i) ≤ m (MLRM.scalingLaw a b j))
    (hdata_pos : ∀ t ∈ Finset.Icc 1 T, 1 ≤ dataSize τ n t)
    (hfront_dominates :
      ∀ t ∈ Finset.Icc 1 T, dataSize τ n t ≤ frontLoadedDataSize n t) :
    scheduleProfit m a b c T n τ ≤ frontLoadedScheduleProfit m a b c T n := by
  dsimp [scheduleProfit, frontLoadedScheduleProfit]
  -- TeX: replace the front-loaded schedule by its cumulative data size `min n t`.
  rw [show (fun t => m (MLRM.scalingLaw a b (dataSize frontLoadedSchedule n t))) =
      (fun t => m (MLRM.scalingLaw a b (frontLoadedDataSize n t))) by
        funext t
        rw [dataSize_frontLoadedSchedule]]
  simpa [add_comm] using
    add_le_add_left
      (Finset.sum_le_sum fun t ht =>
        hrevenue (hdata_pos t ht) (hfront_dominates t ht))
      (-c * (n : Real))

/--
Front-loading is optimal for any schedule whose first data acquisition occurs in
period `1` and whose `k`-th acquisition does not occur before period `k`.

TeX label: `prop_front_loaded_oracle`.
-/
theorem frontLoaded_optimal
    {m : Real → Real}
    {a b c : Real}
    {T n : ℕ}
    {τ : ℕ → ℕ}
    (hreg : MLRM.ModelRegular a b c m)
    (hn : 1 ≤ n)
    (hfirst : τ 1 = 1)
    (hstrict : StrictAcquisitionSchedule τ n) :
    scheduleProfit m a b c T n τ ≤ frontLoadedScheduleProfit m a b c T n := by
  -- TeX: the composite map `x ↦ m(a x^{-b})` is weakly increasing in data size.
  have hrevenue :
      ∀ {i j : ℕ}, 1 ≤ i → i ≤ j →
        m (MLRM.scalingLaw a b i) ≤ m (MLRM.scalingLaw a b j) :=
    revenueWeaklyImprovesWithData_of_modelRegular hreg
  -- TeX: strict integer acquisition times starting from period `1` imply `τ k ≥ k`.
  have hτ : ScheduleRespectsIndex τ n :=
    scheduleRespectsIndex_of_first_eq_one_of_strict hfirst hstrict
  -- TeX: compare revenues period by period and then sum.
  apply scheduleProfit_le_frontLoaded_of_dataSize_le hrevenue
  · intro t ht
    -- TeX: because `τ 1 = 1`, the schedule has positive data size in every period.
    rw [dataSize]
    have h1_range : 1 ∈ Finset.Icc 1 n := by
      exact Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    have ht_one : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have h1_filter : 1 ∈ (Finset.Icc 1 n).filter (fun k => τ k ≤ t) := by
      rw [Finset.mem_filter]
      exact ⟨h1_range, by simpa [hfirst] using ht_one⟩
    exact Finset.card_pos.mpr ⟨1, h1_filter⟩
  · intro t _ht
    -- TeX: `N_t^τ ≤ N_t^{τ^FL}` follows from `τ k ≥ k`.
    exact dataSize_le_frontLoadedDataSize_of_respectsIndex hτ
end MLRM.Oracle
