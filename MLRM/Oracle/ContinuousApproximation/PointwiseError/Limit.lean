import MLRM.Model.Revenue.Bounds
import MLRM.Model.Revenue.Regularity
import MLRM.Oracle.ContinuousApproximation.PointwiseError.Bounds

/-!
# Limits of the pointwise continuous-approximation error

Convergence and rate bounds for the pointwise error sequence.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped Interval

namespace MLRM.Oracle

/--
The tail distance from the supremum of the monotone pointwise-error sequence is
controlled by the remaining revenue gain from `v(n+1)` to `0`.
-/
theorem ciSup_pointwiseErrorNat_tail_le_of_deriv_neg
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b c T : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hm_deriv_scaling : ∀ t, 1 ≤ t → HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg_scaling : ∀ t, 1 < t → m' (scalingLaw a b t) < 0)
    (hm_deriv : ∀ v, 0 < v → HasDerivAt m (m' v) v)
    (hm'_neg : ∀ v, 0 < v → m' v < 0)
    {n : ℕ} :
    (⨆ k, pointwiseErrorNat m a b c T (k + 1)) -
        pointwiseErrorNat m a b c T (n + 1) ≤
      m 0 - m (scalingLaw a b (n + 1)) := by
  let f : ℕ → Real := fun k => pointwiseErrorNat m a b c T (k + 1)
  let g : ℕ → Real := fun k => m (scalingLaw a b (k + 1))
  have hmono_f : Monotone f := by
    simpa [f] using
      monotone_pointwiseErrorNat_of_deriv_neg
        (m := m) (m' := m') hm_cont_on (a := a) (b := b) (c := c) (T := T) ha hb
        hm_deriv_scaling hm'_neg_scaling
  have hanti_fg : Antitone (fun k => f k - g k) := by
    simpa [f, g] using
      antitone_pointwiseErrorNat_sub_scaling_of_deriv_neg
        (m := m) (m' := m') hm_cont_on (a := a) (b := b) (c := c) (T := T) ha hb
        hm_deriv_scaling hm'_neg_scaling
  have hg_le_zero : g n ≤ m 0 := by
    have hanti_m : StrictAntiOn m (Set.Ici (0 : Real)) :=
      strictAntiOn_of_mDeriv_neg_of_continuousOn hm_cont_on hm_deriv hm'_neg
    have hscale_pos : 0 < scalingLaw a b (n + 1) := scalingLaw_pos_of_pos ha (by positivity)
    have hscale_mem : scalingLaw a b (n + 1) ∈ Set.Ici (0 : Real) := hscale_pos.le
    have hzero_mem : (0 : Real) ∈ Set.Ici (0 : Real) := by simp
    exact (hanti_m hzero_mem hscale_mem hscale_pos).le
  have hbounded : BddAbove (Set.range f) := by
    refine ⟨m 0 - m a, ?_⟩
    rintro y ⟨k, rfl⟩
    simpa [f] using
      pointwiseErrorNat_uniform_upper_bound
        (m := m) (m' := m') hm_cont_on (a := a) (b := b) (c := c) (T := T) ha hb
        hm_deriv_scaling hm'_neg_scaling hm_deriv hm'_neg (n := k)
  have hsup_le : (⨆ k, f k) ≤ f n + (m 0 - g n) := by
    refine ciSup_le ?_
    intro k
    by_cases hkn : k ≤ n
    · have hfk : f k ≤ f n := hmono_f hkn
      linarith
    · have hnk : n ≤ k := Nat.le_of_not_ge hkn
      have hfg : f k - g k ≤ f n - g n := hanti_fg hnk
      have hgk : g k ≤ m 0 := by
        have hanti_m : StrictAntiOn m (Set.Ici (0 : Real)) :=
          strictAntiOn_of_mDeriv_neg_of_continuousOn hm_cont_on hm_deriv hm'_neg
        have hscale_pos : 0 < scalingLaw a b (k + 1) := scalingLaw_pos_of_pos ha (by positivity)
        have hscale_mem : scalingLaw a b (k + 1) ∈ Set.Ici (0 : Real) := hscale_pos.le
        have hzero_mem : (0 : Real) ∈ Set.Ici (0 : Real) := by simp
        exact (hanti_m hzero_mem hscale_mem hscale_pos).le
      linarith
  have hfn_le : f n ≤ ⨆ k, f k := le_ciSup hbounded n
  have hg_nonneg : 0 ≤ m 0 - g n := by
    linarith
  have : (⨆ k, f k) - f n ≤ m 0 - g n := by
    linarith
  simpa [f, g]

/--
If marginal revenue is bounded by `M` on `[0,a]`, then the pointwise-error tail
is at most `M * v(n+1)`.
-/
theorem ciSup_pointwiseErrorNat_rate_of_bdd_deriv
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b c T M : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hm_deriv_scaling : ∀ t, 1 ≤ t → HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg_scaling : ∀ t, 1 < t → m' (scalingLaw a b t) < 0)
    (hm_deriv : ∀ v, 0 < v → HasDerivAt m (m' v) v)
    (hm'_neg : ∀ v, 0 < v → m' v < 0)
    (hm'_bound : ∀ v ∈ Set.Icc (0 : Real) a, |m' v| ≤ M)
    {n : ℕ} :
    (⨆ k, pointwiseErrorNat m a b c T (k + 1)) -
        pointwiseErrorNat m a b c T (n + 1) ≤
      M * scalingLaw a b (n + 1) := by
  have htail :=
    ciSup_pointwiseErrorNat_tail_le_of_deriv_neg
      (m := m) (m' := m') hm_cont_on (a := a) (b := b) (c := c) (T := T) ha hb
      hm_deriv_scaling hm'_neg_scaling hm_deriv hm'_neg (n := n)
  have hscale_mem : scalingLaw a b (n + 1) ∈ Set.Icc (0 : Real) a := by
    constructor
    · exact
        (scalingLaw_pos_of_pos ha (by exact_mod_cast Nat.succ_pos n)).le
    · exact scalingLaw_le_a_of_one_le ha.le hb (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hdiff :=
    MLRM.norm_m_sub_m_zero_le_of_bdd_deriv
      (m := m) (m' := m') (a := a) (M := M) ha hscale_mem
      (hm_cont_on.mono (fun y hy => Set.mem_Ici.mpr hy.1))
      (fun v hv => hm_deriv v hv.1) hm'_bound
  have hmono0 : m 0 - m (scalingLaw a b (n + 1)) ≤ |m (scalingLaw a b (n + 1)) - m 0| := by
    have hm_nonneg :
        0 ≤ m 0 - m (scalingLaw a b (n + 1)) := by
      have hanti : StrictAntiOn m (Set.Ici (0 : Real)) :=
        strictAntiOn_of_mDeriv_neg_of_continuousOn hm_cont_on hm_deriv hm'_neg
      have hscale_pos : 0 < scalingLaw a b (n + 1) := scalingLaw_pos_of_pos ha (by positivity)
      have hscale_mem0 : scalingLaw a b (n + 1) ∈ Set.Ici (0 : Real) := hscale_pos.le
      have hzero_mem : (0 : Real) ∈ Set.Ici (0 : Real) := by simp
      linarith [(hanti hzero_mem hscale_mem0 hscale_pos).le]
    simp [abs_sub_comm, abs_of_nonneg hm_nonneg]
  have hdiff' : m 0 - m (scalingLaw a b (n + 1)) ≤ M * scalingLaw a b (n + 1) := by
    exact le_trans hmono0 hdiff
  exact le_trans htail hdiff'

/--
The monotone pointwise-error sequence converges to a limit `Einf`, with tail
rate bounded by `M * v(n+1)`.
-/
theorem exists_tendsto_pointwiseErrorNat_with_rate_of_bdd_deriv
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b c T M : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hm_deriv_scaling : ∀ t, 1 ≤ t → HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg_scaling : ∀ t, 1 < t → m' (scalingLaw a b t) < 0)
    (hm_deriv : ∀ v, 0 < v → HasDerivAt m (m' v) v)
    (hm'_neg : ∀ v, 0 < v → m' v < 0)
    (hm'_bound : ∀ v ∈ Set.Icc (0 : Real) a, |m' v| ≤ M) :
    ∃ Einf : Real,
      Filter.Tendsto
          (fun n => pointwiseErrorNat m a b c T (n + 1))
          Filter.atTop
          (nhds Einf) ∧
        (∀ n : ℕ,
          |Einf - pointwiseErrorNat m a b c T (n + 1)| ≤
            M * scalingLaw a b (n + 1)) := by
  let f : ℕ → Real := fun n => pointwiseErrorNat m a b c T (n + 1)
  have hmono : Monotone f := by
    simpa [f] using
      monotone_pointwiseErrorNat_of_deriv_neg
        (m := m) (m' := m') hm_cont_on (a := a) (b := b) (c := c) (T := T) ha hb
        hm_deriv_scaling hm'_neg_scaling
  have hbounded : BddAbove (Set.range f) := by
    refine ⟨m 0 - m a, ?_⟩
    rintro y ⟨n, rfl⟩
    simpa [f] using
      pointwiseErrorNat_uniform_upper_bound
        (m := m) (m' := m') hm_cont_on (a := a) (b := b) (c := c) (T := T) ha hb
        hm_deriv_scaling hm'_neg_scaling hm_deriv hm'_neg (n := n)
  refine ⟨⨆ n, f n, ?_, ?_⟩
  · simpa [f] using tendsto_atTop_ciSup hmono hbounded
  · intro n
    have hnonneg : 0 ≤ (⨆ k, f k) - f n := by
      exact sub_nonneg.mpr (le_ciSup hbounded n)
    rw [abs_of_nonneg hnonneg]
    simpa [f] using
      ciSup_pointwiseErrorNat_rate_of_bdd_deriv
        (m := m) (m' := m') hm_cont_on (a := a) (b := b) (c := c) (T := T) (M := M)
        ha hb hm_deriv_scaling hm'_neg_scaling hm_deriv hm'_neg hm'_bound (n := n)

/--
The pointwise-error sequence has a limit `Einf`, an explicit rate
`M*a*n^{-b}`, and a uniform absolute bound `M*a + |Einf|`.
-/
theorem exists_pointwiseErrorNat_limit_with_bounds
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b c T M : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hM_nonneg : 0 ≤ M)
    (hm_deriv_scaling :
      ∀ t, 1 ≤ t → HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg_scaling : ∀ t, 1 < t → m' (scalingLaw a b t) < 0)
    (hm_deriv : ∀ v, 0 < v → HasDerivAt m (m' v) v)
    (hm'_neg : ∀ v, 0 < v → m' v < 0)
    (hm'_bound : ∀ v ∈ Set.Icc (0 : Real) a, |m' v| ≤ M) :
    ∃ Einf : Real,
      Filter.Tendsto
          (fun n => pointwiseErrorNat m a b c T (n + 1))
          Filter.atTop
          (nhds Einf) ∧
        (∀ n : ℕ,
          1 ≤ n →
            |Einf - pointwiseErrorNat m a b c T n| ≤
              M * a * (n : Real) ^ (-b)) ∧
        (∀ n : ℕ, 1 ≤ n → |pointwiseErrorNat m a b c T n| ≤ M * a + |Einf|) := by
  rcases
    exists_tendsto_pointwiseErrorNat_with_rate_of_bdd_deriv
      (m := m) (m' := m') hm_cont_on (a := a) (b := b) (c := c) (T := T) (M := M)
      ha hb hm_deriv_scaling hm'_neg_scaling hm_deriv hm'_neg hm'_bound with
    ⟨Einf, hlim, hrate⟩
  refine ⟨Einf, hlim, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa [scalingLaw, Nat.add_comm, Nat.cast_add, add_comm, add_left_comm, add_assoc,
      mul_assoc, mul_left_comm, mul_comm] using hrate k
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hrate_k :
        |Einf - pointwiseErrorNat m a b c T (k + 1)| ≤
          M * a * ((k + 1 : ℕ) : Real) ^ (-b) := by
      simpa [scalingLaw, Nat.add_comm, Nat.cast_add, add_comm, add_left_comm, add_assoc,
        mul_assoc, mul_left_comm, mul_comm] using hrate k
    have hpow_le_one : ((k + 1 : ℕ) : Real) ^ (-b) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      · linarith
    have hMa_nonneg : 0 ≤ M * a := mul_nonneg hM_nonneg ha.le
    have htail_le : M * a * ((k + 1 : ℕ) : Real) ^ (-b) ≤ M * a := by
      simpa using mul_le_mul_of_nonneg_left hpow_le_one hMa_nonneg
    have htriangle :
        |pointwiseErrorNat m a b c T (k + 1)| ≤
          |Einf - pointwiseErrorNat m a b c T (k + 1)| + |Einf| := by
      calc
        |pointwiseErrorNat m a b c T (k + 1)|
            = |(pointwiseErrorNat m a b c T (k + 1) - Einf) + Einf| := by ring_nf
        _ ≤ |pointwiseErrorNat m a b c T (k + 1) - Einf| + |Einf| := abs_add_le _ _
        _ = |Einf - pointwiseErrorNat m a b c T (k + 1)| + |Einf| := by
          rw [abs_sub_comm]
    simpa [Nat.add_comm] using le_trans htriangle (by linarith [hrate_k, htail_le])

/--
Under `ModelRegular`, the pointwise-error limit and bounds are available with
some positive derivative bound `M`.
-/
theorem exists_pointwiseErrorNat_limit_with_bounds_of_modelRegular
    {m : Real → Real}
    {a b c T : Real}
    (hreg : MLRM.ModelRegular a b c m) :
    ∃ M : Real,
      0 < M ∧
        (∀ v ∈ Set.Ici (0 : Real), |deriv m v| ≤ M) ∧
        ∃ Einf : Real,
          Filter.Tendsto
              (fun n => pointwiseErrorNat m a b c T (n + 1))
              Filter.atTop
              (nhds Einf) ∧
            (∀ n : ℕ,
              1 ≤ n →
                |Einf - pointwiseErrorNat m a b c T n| ≤
                  M * a * (n : Real) ^ (-b)) ∧
            (∀ n : ℕ, 1 ≤ n → |pointwiseErrorNat m a b c T n| ≤ M * a + |Einf|) := by
  obtain ⟨ha, hb, _hb_lt_one⟩ := hreg.scaling
  rcases hreg.revenue.marginal_bounded with ⟨M, hM_pos, hM_bound⟩
  refine ⟨M, hM_pos, hM_bound, ?_⟩
  exact
    exists_pointwiseErrorNat_limit_with_bounds
      (m := m) (m' := deriv m) hreg.continuousOn_revenue (a := a) (b := b) (c := c)
      (T := T) (M := M) ha hb hM_pos.le
      (fun t ht =>
        hreg.hasDerivAt_revenue_of_pos
          (scalingLaw_pos_of_pos ha (lt_of_lt_of_le zero_lt_one ht)))
      (by
        intro t ht
        exact hreg.revenue.marginal_negative (scalingLaw a b t)
          (Set.mem_Ici.mpr (scalingLaw_pos_of_pos ha (lt_trans zero_lt_one ht)).le))
      (fun v hv => hreg.hasDerivAt_revenue_of_pos hv)
      (by
        intro v hv
        exact hreg.revenue.marginal_negative v (Set.mem_Ici.mpr hv.le))
      (by
        intro v hv
        exact hM_bound v (Set.mem_Ici.mpr hv.1))

end MLRM.Oracle
