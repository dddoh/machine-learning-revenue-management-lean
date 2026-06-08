import MLRM.Oracle.ContinuousApproximation.PointwiseError.Basic

/-!
# Pointwise-error monotonicity and uniform bounds

Bounds for the pointwise continuous-approximation error before taking limits.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped Interval

namespace MLRM.Oracle

/--
Under negative marginal revenue in performance, the pointwise error is
nonnegative and bounded by the revenue improvement from `a` to `v(n+1)`.
-/
theorem pointwiseErrorNat_nonneg_le_of_deriv_neg
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b c T : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hm_deriv : ∀ t, 1 ≤ t → HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg : ∀ t, 1 < t → m' (scalingLaw a b t) < 0)
    {n : ℕ} :
    0 ≤ pointwiseErrorNat m a b c T (n + 1) ∧
      pointwiseErrorNat m a b c T (n + 1) ≤ m (scalingLaw a b (n + 1)) - m a := by
  induction n with
  | zero =>
      rw [pointwiseErrorNat_eq (a := a) (b := b) (c := c) (T := T) (show 1 ≤ 1 by norm_num)]
      simp [scalingLaw]
  | succ n ih =>
      have hstep :=
        pointwiseErrorNat_succ_sub_bounds (m := m) (m' := m') hm_cont_on
          (a := a) (b := b) (c := c) (T := T) ha hb
          (n := n + 1)
          (show 1 ≤ n + 1 by exact Nat.succ_le_succ (Nat.zero_le n))
          (fun t ht => hm_deriv t ht.1)
          (fun t ht => hm'_neg t ht.1)
      constructor
      · linarith [ih.1, hstep.1]
      · let E1 := pointwiseErrorNat m a b c T (n + 1)
        let E2 := pointwiseErrorNat m a b c T (n + 1 + 1)
        let D := m (scalingLaw a b (n + 1 + 1)) - m (scalingLaw a b (n + 1))
        have hstep2 := hstep.2
        norm_num at hstep2
        have hsumle : E2 ≤ E1 + D := by
          dsimp [E1, E2, D]
          simpa [add_assoc, add_left_comm, add_comm] using hstep2
        have htarget : E2 ≤ m (scalingLaw a b (n + 1 + 1)) - m a := by
          dsimp [E1, E2, D] at hsumle
          linarith [ih.2, hsumle]
        simpa [E2]

/--
The pointwise error is uniformly bounded by the total possible revenue gain
`m(0)-m(a)`.
-/
theorem pointwiseErrorNat_uniform_upper_bound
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
    pointwiseErrorNat m a b c T (n + 1) ≤ m 0 - m a := by
  have hbound :=
    pointwiseErrorNat_nonneg_le_of_deriv_neg
      (m := m) (m' := m') hm_cont_on (a := a) (b := b) (c := c) (T := T) ha hb
      hm_deriv_scaling hm'_neg_scaling (n := n)
  have hanti : StrictAntiOn m (Set.Ici (0 : Real)) :=
    strictAntiOn_of_mDeriv_neg_of_continuousOn hm_cont_on hm_deriv hm'_neg
  have hscale_pos : 0 < scalingLaw a b (n + 1) := by
    exact scalingLaw_pos_of_pos ha (by positivity)
  have hscale_mem : scalingLaw a b (n + 1) ∈ Set.Ici (0 : Real) := hscale_pos.le
  have hzero_mem : (0 : Real) ∈ Set.Ici (0 : Real) := by simp
  have hm_le : m (scalingLaw a b (n + 1)) ≤ m 0 := by
    exact (hanti hzero_mem hscale_mem hscale_pos).le
  linarith [hbound.2, hm_le]

/--
As data size grows, the pointwise Riemann-sum error is monotone increasing.
-/
theorem monotone_pointwiseErrorNat_of_deriv_neg
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b c T : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hm_deriv : ∀ t, 1 ≤ t → HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg : ∀ t, 1 < t → m' (scalingLaw a b t) < 0) :
    Monotone (fun n => pointwiseErrorNat m a b c T (n + 1)) := by
  apply monotone_nat_of_le_succ
  intro n
  have hstep :=
    pointwiseErrorNat_succ_sub_bounds
      (m := m) (m' := m') hm_cont_on (a := a) (b := b) (c := c) (T := T) ha hb
      (n := n + 1)
      (show 1 ≤ n + 1 by exact Nat.succ_le_succ (Nat.zero_le n))
      (fun t ht => hm_deriv t ht.1)
      (fun t ht => hm'_neg t ht.1)
  linarith [hstep.1]

/--
After subtracting the endpoint revenue term, the pointwise error is antitone in
data size.
-/
theorem antitone_pointwiseErrorNat_sub_scaling_of_deriv_neg
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b c T : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hm_deriv : ∀ t, 1 ≤ t → HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg : ∀ t, 1 < t → m' (scalingLaw a b t) < 0) :
    Antitone (fun n => pointwiseErrorNat m a b c T (n + 1) - m (scalingLaw a b (n + 1))) := by
  apply antitone_nat_of_succ_le
  intro n
  have hstep :=
    pointwiseErrorNat_succ_sub_bounds
      (m := m) (m' := m') hm_cont_on (a := a) (b := b) (c := c) (T := T) ha hb
      (n := n + 1)
      (show 1 ≤ n + 1 by exact Nat.succ_le_succ (Nat.zero_le n))
      (fun t ht => hm_deriv t ht.1)
      (fun t ht => hm'_neg t ht.1)
  have hstep2 := hstep.2
  norm_num at hstep2
  have haux :
      pointwiseErrorNat m a b c T (n + 1 + 1) - m (scalingLaw a b (n + 1 + 1)) ≤
        pointwiseErrorNat m a b c T (n + 1) - m (scalingLaw a b (n + 1)) := by
    linarith
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using haux

/--
Since the pointwise error is nonnegative, the uniform upper bound also controls
its absolute value.
-/
theorem abs_pointwiseErrorNat_uniform_upper_bound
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
    |pointwiseErrorNat m a b c T (n + 1)| ≤ m 0 - m a := by
  have hnonneg :=
    (pointwiseErrorNat_nonneg_le_of_deriv_neg
      (m := m) (m' := m') hm_cont_on (a := a) (b := b) (c := c) (T := T) ha hb
      hm_deriv_scaling hm'_neg_scaling (n := n)).1
  rw [abs_of_nonneg hnonneg]
  exact
    pointwiseErrorNat_uniform_upper_bound
      (m := m) (m' := m') hm_cont_on (a := a) (b := b) (c := c) (T := T) ha hb
      hm_deriv_scaling hm'_neg_scaling hm_deriv hm'_neg (n := n)

/--
The nonnegativity bound can be restated for any natural `n ≥ 1`, instead of
only successors.
-/
theorem pointwiseErrorNat_nonneg_of_one_le
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b c T : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hm_deriv_scaling : ∀ t, 1 ≤ t → HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg_scaling : ∀ t, 1 < t → m' (scalingLaw a b t) < 0)
    {n : ℕ}
    (hn : 1 ≤ n) :
    0 ≤ pointwiseErrorNat m a b c T n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm] using
    (pointwiseErrorNat_nonneg_le_of_deriv_neg
      (m := m) (m' := m') hm_cont_on (a := a) (b := b) (c := c) (T := T) ha hb
      hm_deriv_scaling hm'_neg_scaling (n := k)).1

/--
The uniform upper bound can be restated for any natural `n ≥ 1`, instead of
only successors.
-/
theorem pointwiseErrorNat_uniform_upper_bound_of_one_le
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b c T : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hm_deriv_scaling : ∀ t, 1 ≤ t → HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg_scaling : ∀ t, 1 < t → m' (scalingLaw a b t) < 0)
    (hm_deriv : ∀ v, 0 ≤ v → HasDerivAt m (m' v) v)
    (hm'_neg : ∀ v, 0 < v → m' v < 0)
    {n : ℕ}
    (hn : 1 ≤ n) :
    pointwiseErrorNat m a b c T n ≤ m 0 - m a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm] using
    pointwiseErrorNat_uniform_upper_bound
      (m := m) (m' := m') hm_cont_on (a := a) (b := b) (c := c) (T := T) ha hb
      hm_deriv_scaling hm'_neg_scaling (fun v hv => hm_deriv v hv.le) hm'_neg (n := k)

end MLRM.Oracle
