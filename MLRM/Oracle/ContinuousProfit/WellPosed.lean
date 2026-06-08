import MLRM.Model.Revenue.Regularity
import MLRM.Oracle.ContinuousProfit.FOC

noncomputable section

open MeasureTheory Filter Topology
open scoped Interval

namespace MLRM.Oracle

/-! ## Pointwise well-posedness -/

theorem strictConcaveOn_oracleContinuousProfit_of_strictAntiOn_oracleFOC
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    {a b c T : Real}
    (hT : 1 < T)
    (hm_deriv : ∀ t ∈ Set.Ioo (1 : Real) T, HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hanti : StrictAntiOn (oracleFOC m' a b c T) (Set.Ioo (1 : Real) T)) :
    StrictConcaveOn ℝ (Set.Icc 1 T) (oracleContinuousProfit m a b c T) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (D := Set.Icc (1 : Real) T) (convex_Icc 1 T)
  · exact continuousOn_oracleContinuousProfit hm_cont (a := a) (b := b) (c := c) (T := T) hT.le
  · simpa [interior_Icc] using
      (show StrictAntiOn (deriv (oracleContinuousProfit m a b c T)) (Set.Ioo (1 : Real) T) from by
        intro x hx y hy hxy
        rw [deriv_oracleContinuousProfit hm_cont (a := a) (b := b) (c := c) (T := T) (le_of_lt hx.1)
          (hm_deriv x hx)]
        rw [deriv_oracleContinuousProfit hm_cont (a := a) (b := b) (c := c) (T := T) (le_of_lt hy.1)
          (hm_deriv y hy)]
        exact hanti hx hy hxy)

theorem strictAntiOn_tailDeriv_of_concaveOn_of_deriv_pos
    {g g' : Real → Real}
    {c T : Real}
    (hg_concave : ConcaveOn ℝ (Set.Icc 1 T) g)
    (hg_deriv : ∀ t ∈ Set.Icc (1 : Real) T, HasDerivAt g (g' t) t)
    (hpos : ∀ t ∈ Set.Ioo (1 : Real) T, 0 < g' t) :
    StrictAntiOn (fun t => -c + (T - t) * g' t) (Set.Ioo (1 : Real) T) := by
  have hanti_deriv : AntitoneOn (deriv g) (Set.Icc (1 : Real) T) := by
    exact hg_concave.antitoneOn_deriv (fun t ht => (hg_deriv t ht).differentiableAt)
  have hanti_g' : AntitoneOn g' (Set.Ioo (1 : Real) T) := by
    intro x hx y hy hxy
    have hx' : x ∈ Set.Icc (1 : Real) T := ⟨le_of_lt hx.1, hx.2.le⟩
    have hy' : y ∈ Set.Icc (1 : Real) T := ⟨le_of_lt hy.1, hy.2.le⟩
    have hxy' : deriv g y ≤ deriv g x := hanti_deriv hx' hy' hxy
    rwa [(hg_deriv y hy').deriv, (hg_deriv x hx').deriv] at hxy'
  intro x hx y hy hxy
  have htail :
      (T - y) * g' y < (T - x) * g' x :=
    strictAntiOn_mul_tail_of_pos_of_antitoneOn hpos hanti_g' hx hy hxy
  linarith

theorem strictAntiOn_oracleFOC_of_concaveOn_of_mDeriv_neg
    {m m' : Real → Real}
    {a b c T : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hg_concave : ConcaveOn ℝ (Set.Icc 1 T) (fun t => m (scalingLaw a b t)))
    (hm_deriv : ∀ t ∈ Set.Icc (1 : Real) T, HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg : ∀ t ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b t) < 0) :
    StrictAntiOn (oracleFOC m' a b c T) (Set.Ioo (1 : Real) T) := by
  have hcore : StrictAntiOn
      (fun t => -c + (T - t) * deriv (fun s => m (scalingLaw a b s)) t)
      (Set.Ioo (1 : Real) T) := by
    apply strictAntiOn_tailDeriv_of_concaveOn_of_deriv_pos
    · exact hg_concave
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hcomp : HasDerivAt
          (fun s => m (scalingLaw a b s))
          (m' (scalingLaw a b t) * (a * ((-b) * t ^ (-b - 1)))) t := by
        exact (hm_deriv t ht).comp t
          (MLRM.hasDerivAt_scalingLaw (a := a) (b := b) (t := t) ht_ne)
      simpa [hcomp.deriv] using hcomp
    · intro t ht
      have ht_pos : 0 < t := lt_trans zero_lt_one ht.1
      exact MLRM.deriv_revenueAtDataSize_pos ha hb ht_pos
        (hm_deriv t ⟨le_of_lt ht.1, ht.2.le⟩) (hm'_neg t ht)
  intro x hx y hy hxy
  rw [oracleFOC_eq_neg_cost_add_deriv_comp (le_of_lt hx.1) (hm_deriv x ⟨le_of_lt hx.1, hx.2.le⟩)]
  rw [oracleFOC_eq_neg_cost_add_deriv_comp (le_of_lt hy.1) (hm_deriv y ⟨le_of_lt hy.1, hy.2.le⟩)]
  exact hcore hx hy hxy

theorem strictConcaveOn_oracleContinuousProfit_of_concaveOn_of_mDeriv_neg
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    {a b c T : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hT : 1 < T)
    (hg_concave : ConcaveOn ℝ (Set.Icc 1 T) (fun t => m (scalingLaw a b t)))
    (hm_deriv : ∀ t ∈ Set.Icc (1 : Real) T, HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg : ∀ t ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b t) < 0) :
    StrictConcaveOn ℝ (Set.Icc 1 T) (oracleContinuousProfit m a b c T) := by
  apply strictConcaveOn_oracleContinuousProfit_of_strictAntiOn_oracleFOC hm_cont (a := a) (b := b)
    (c := c) (T := T) hT
  · intro t ht
    exact hm_deriv t ⟨le_of_lt ht.1, ht.2.le⟩
  · exact strictAntiOn_oracleFOC_of_concaveOn_of_mDeriv_neg ha hb hg_concave hm_deriv hm'_neg

theorem strictConcaveOn_oracleContinuousProfit_of_concaveOn_of_mDeriv_neg_of_continuousOn
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b c T : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hT : 1 < T)
    (hg_concave : ConcaveOn ℝ (Set.Icc 1 T) (fun t => m (scalingLaw a b t)))
    (hm_deriv : ∀ t ∈ Set.Icc (1 : Real) T, HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg : ∀ t ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b t) < 0) :
    StrictConcaveOn ℝ (Set.Icc 1 T) (oracleContinuousProfit m a b c T) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (D := Set.Icc (1 : Real) T) (convex_Icc 1 T)
  · exact continuousOn_oracleContinuousProfit_of_continuousOn
      hm_cont_on (a := a) (b := b) (c := c) (T := T) ha hT.le
  · simpa [interior_Icc] using
      (show StrictAntiOn (deriv (oracleContinuousProfit m a b c T)) (Set.Ioo (1 : Real) T) from by
        intro x hx y hy hxy
        rw [deriv_oracleContinuousProfit_of_continuousOn
          hm_cont_on (a := a) (b := b) (c := c) (T := T) ha (le_of_lt hx.1)
          (hm_deriv x ⟨le_of_lt hx.1, hx.2.le⟩)]
        rw [deriv_oracleContinuousProfit_of_continuousOn
          hm_cont_on (a := a) (b := b) (c := c) (T := T) ha (le_of_lt hy.1)
          (hm_deriv y ⟨le_of_lt hy.1, hy.2.le⟩)]
        exact strictAntiOn_oracleFOC_of_concaveOn_of_mDeriv_neg
          ha hb hg_concave hm_deriv hm'_neg hx hy hxy)

theorem exists_oracleFOC_eq_zero_of_sign_change
    {m' : Real → Real}
    {a b c T : Real}
    (hT : 1 < T)
    (hcont : ContinuousOn (oracleFOC m' a b c T) (Set.Icc 1 T))
    (hleft : 0 < oracleFOC m' a b c T 1)
    (hright : oracleFOC m' a b c T T < 0) :
    ∃ t ∈ Set.Ioo (1 : Real) T, oracleFOC m' a b c T t = 0 := by
  have hzero_mem : (0 : Real) ∈ Set.Ioo (oracleFOC m' a b c T T) (oracleFOC m' a b c T 1) := by
    exact ⟨hright, hleft⟩
  have himage :
      (0 : Real) ∈ oracleFOC m' a b c T '' Set.Ioo (1 : Real) T := by
    exact (intermediate_value_Ioo' hT.le hcont) hzero_mem
  rcases himage with ⟨t, ht, ht_zero⟩
  exact ⟨t, ht, ht_zero⟩

theorem isMaxOn_oracleContinuousProfit_of_oracleFOC_zero_core
    {m m' : Real → Real}
    {a b c T t₀ : Real}
    (hcont : ContinuousOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T))
    (hT : t₀ < T)
    (h1 : 1 < t₀)
    (hderiv :
      ∀ t ∈ Set.Icc (1 : Real) T,
        HasDerivAt (oracleContinuousProfit m a b c T) (oracleFOC m' a b c T t) t)
    (hanti : StrictAntiOn (oracleFOC m' a b c T) (Set.Ioo (1 : Real) T))
    (ht₀_zero : oracleFOC m' a b c T t₀ = 0) :
    IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t₀ := by
  rw [isMaxOn_iff]
  intro x hx
  have h1T : 1 ≤ T := le_trans h1.le hT.le
  by_cases hxt : x = t₀
  · simp [hxt]
  · by_cases hx_lt : x < t₀
    · have hmono_left : StrictMonoOn (oracleContinuousProfit m a b c T) (Set.Icc 1 t₀) := by
        apply strictMonoOn_of_hasDerivWithinAt_pos (D := Set.Icc (1 : Real) t₀) (convex_Icc 1 t₀)
        · intro y hy
          exact (hcont y ⟨hy.1, le_trans hy.2 hT.le⟩).mono (Set.Icc_subset_Icc_right hT.le)
        · intro y hy
          have hy' : y ∈ Set.Ioo (1 : Real) t₀ := by
            simpa [interior_Icc] using hy
          exact (hderiv y ⟨le_of_lt hy'.1, le_trans hy'.2.le hT.le⟩).hasDerivWithinAt
        · intro y hy
          have hy' : y ∈ Set.Ioo (1 : Real) t₀ := by
            simpa [interior_Icc] using hy
          have hyT : y ∈ Set.Ioo (1 : Real) T := ⟨hy'.1, lt_of_lt_of_le hy'.2 hT.le⟩
          have hzero_lt : oracleFOC m' a b c T y > oracleFOC m' a b c T t₀ :=
            hanti hyT ⟨h1, hT⟩ hy'.2
          rwa [ht₀_zero] at hzero_lt
      have hx_left : x ∈ Set.Icc (1 : Real) t₀ := ⟨hx.1, hx_lt.le⟩
      have hlt : oracleContinuousProfit m a b c T x < oracleContinuousProfit m a b c T t₀ :=
        hmono_left hx_left ⟨h1.le, le_rfl⟩ hx_lt
      exact hlt.le
    · have ht₀_lt_x : t₀ < x := lt_of_le_of_ne (not_lt.mp hx_lt) (Ne.symm hxt)
      have hanti_right : StrictAntiOn (oracleContinuousProfit m a b c T) (Set.Icc t₀ T) := by
        apply strictAntiOn_of_hasDerivWithinAt_neg (D := Set.Icc t₀ T) (convex_Icc t₀ T)
        · intro y hy
          exact (hcont y ⟨le_trans h1.le hy.1, hy.2⟩).mono (Set.Icc_subset_Icc_left h1.le)
        · intro y hy
          have hy' : y ∈ Set.Ioo t₀ T := by
            simpa [interior_Icc] using hy
          exact (hderiv y ⟨le_trans h1.le hy'.1.le, hy'.2.le⟩).hasDerivWithinAt
        · intro y hy
          have hy' : y ∈ Set.Ioo t₀ T := by
            simpa [interior_Icc] using hy
          have hyT : y ∈ Set.Ioo (1 : Real) T := ⟨lt_trans h1 hy'.1, hy'.2⟩
          have hneg : oracleFOC m' a b c T y < oracleFOC m' a b c T t₀ := hanti ⟨h1, hT⟩ hyT hy'.1
          rwa [ht₀_zero] at hneg
      have hx_right : x ∈ Set.Icc t₀ T := ⟨ht₀_lt_x.le, hx.2⟩
      have hlt : oracleContinuousProfit m a b c T x < oracleContinuousProfit m a b c T t₀ :=
        hanti_right ⟨le_rfl, hT.le⟩ hx_right ht₀_lt_x
      exact hlt.le

theorem isMaxOn_oracleContinuousProfit_of_oracleFOC_zero
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    {a b c T t₀ : Real}
    (hT : t₀ < T)
    (h1 : 1 < t₀)
    (hm_deriv : ∀ t ∈ Set.Icc (1 : Real) T, HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hanti : StrictAntiOn (oracleFOC m' a b c T) (Set.Ioo (1 : Real) T))
    (ht₀_zero : oracleFOC m' a b c T t₀ = 0) :
    IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t₀ := by
  have h1T : 1 ≤ T := le_trans h1.le hT.le
  exact
    isMaxOn_oracleContinuousProfit_of_oracleFOC_zero_core
      (m := m) (m' := m') (a := a) (b := b) (c := c) (T := T) (t₀ := t₀)
      (continuousOn_oracleContinuousProfit hm_cont (a := a) (b := b) (c := c) (T := T) h1T)
      hT h1
      (fun t ht =>
        hasDerivAt_oracleContinuousProfit hm_cont (a := a) (b := b) (c := c) (T := T) ht.1
          (hm_deriv t ht))
      hanti ht₀_zero

theorem isMaxOn_oracleContinuousProfit_of_oracleFOC_zero_of_continuousOn
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    {a b c T t₀ : Real}
    (ha : 0 < a)
    (hT : t₀ < T)
    (h1 : 1 < t₀)
    (hm_deriv : ∀ t ∈ Set.Icc (1 : Real) T, HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hanti : StrictAntiOn (oracleFOC m' a b c T) (Set.Ioo (1 : Real) T))
    (ht₀_zero : oracleFOC m' a b c T t₀ = 0) :
    IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t₀ := by
  have h1T : 1 ≤ T := le_trans h1.le hT.le
  exact
    isMaxOn_oracleContinuousProfit_of_oracleFOC_zero_core
      (m := m) (m' := m') (a := a) (b := b) (c := c) (T := T) (t₀ := t₀)
      (continuousOn_oracleContinuousProfit_of_continuousOn
        hm_cont_on (a := a) (b := b) (c := c) (T := T) ha h1T)
      hT h1
      (fun t ht =>
        hasDerivAt_oracleContinuousProfit_of_continuousOn
          hm_cont_on (a := a) (b := b) (c := c) (T := T) ha ht.1 (hm_deriv t ht))
      hanti ht₀_zero

theorem existsUnique_oracleContinuousProfit_interior_maximizer_of_FOC_left_pos
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    (hm'_cont : Continuous m')
    {a b c T : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hc : 0 < c)
    (hT : 1 < T)
    (hg_concave : ConcaveOn ℝ (Set.Icc 1 T) (fun t => m (scalingLaw a b t)))
    (hm_deriv : ∀ t ∈ Set.Icc (1 : Real) T, HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg : ∀ t ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b t) < 0)
    (hleft : 0 < oracleFOC m' a b c T 1) :
    ∃! t,
      t ∈ Set.Ioo (1 : Real) T ∧
        IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t ∧
        oracleFOC m' a b c T t = 0 := by
  have hstrictConcave :
      StrictConcaveOn ℝ (Set.Icc 1 T) (oracleContinuousProfit m a b c T) := by
    exact
      strictConcaveOn_oracleContinuousProfit_of_concaveOn_of_mDeriv_neg hm_cont ha hb hT hg_concave
        hm_deriv hm'_neg
  have hanti :
      StrictAntiOn (oracleFOC m' a b c T) (Set.Ioo (1 : Real) T) := by
    exact strictAntiOn_oracleFOC_of_concaveOn_of_mDeriv_neg ha hb hg_concave hm_deriv hm'_neg
  have hright : oracleFOC m' a b c T T < 0 := by
    rw [oracleFOC_right]
    linarith
  obtain ⟨t₀, ht₀, ht₀_zero⟩ :=
    exists_oracleFOC_eq_zero_of_sign_change (m' := m') (a := a) (b := b) (c := c) (T := T) hT
      (continuousOn_oracleFOC hm'_cont hT.le) hleft hright
  have hmax_t₀ : IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t₀ := by
    exact
      isMaxOn_oracleContinuousProfit_of_oracleFOC_zero hm_cont (a := a) (b := b) (c := c) (T := T)
        (t₀ := t₀) ht₀.2 ht₀.1 hm_deriv hanti ht₀_zero
  refine ⟨t₀, ⟨ht₀, hmax_t₀, ht₀_zero⟩, ?_⟩
  intro y hy
  rcases hy with ⟨hy_mem, hy_max, _hy_zero⟩
  exact hstrictConcave.eq_of_isMaxOn hy_max hmax_t₀ ⟨hy_mem.1.le, hy_mem.2.le⟩
    ⟨ht₀.1.le, ht₀.2.le⟩

theorem existsUnique_oracleContinuousProfit_interior_maximizer_of_FOC_left_pos_of_continuousOn
    {m m' : Real → Real}
    (hm_cont_on : ContinuousOn m (Set.Ici (0 : Real)))
    (hm'_cont_at : ∀ v, 0 < v → ContinuousAt m' v)
    {a b c T : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hc : 0 < c)
    (hT : 1 < T)
    (hg_concave : ConcaveOn ℝ (Set.Icc 1 T) (fun t => m (scalingLaw a b t)))
    (hm_deriv : ∀ t ∈ Set.Icc (1 : Real) T, HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg : ∀ t ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b t) < 0)
    (hleft : 0 < oracleFOC m' a b c T 1) :
    ∃! t,
      t ∈ Set.Ioo (1 : Real) T ∧
        IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t ∧
        oracleFOC m' a b c T t = 0 := by
  have hstrictConcave :
      StrictConcaveOn ℝ (Set.Icc 1 T) (oracleContinuousProfit m a b c T) := by
    exact
      strictConcaveOn_oracleContinuousProfit_of_concaveOn_of_mDeriv_neg_of_continuousOn
        hm_cont_on ha hb hT hg_concave hm_deriv hm'_neg
  have hanti :
      StrictAntiOn (oracleFOC m' a b c T) (Set.Ioo (1 : Real) T) := by
    exact strictAntiOn_oracleFOC_of_concaveOn_of_mDeriv_neg ha hb hg_concave hm_deriv hm'_neg
  have hright : oracleFOC m' a b c T T < 0 := by
    rw [oracleFOC_right]
    linarith
  obtain ⟨t₀, ht₀, ht₀_zero⟩ :=
    exists_oracleFOC_eq_zero_of_sign_change (m' := m') (a := a) (b := b) (c := c) (T := T) hT
      (continuousOn_oracleFOC_of_continuousAt_pos hm'_cont_at (a := a) (b := b)
        (c := c) (T := T) ha hT.le)
      hleft hright
  have hmax_t₀ : IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t₀ := by
    exact
      isMaxOn_oracleContinuousProfit_of_oracleFOC_zero_of_continuousOn
        hm_cont_on (a := a) (b := b) (c := c) (T := T) (t₀ := t₀) ha
        ht₀.2 ht₀.1 hm_deriv hanti ht₀_zero
  refine ⟨t₀, ⟨ht₀, hmax_t₀, ht₀_zero⟩, ?_⟩
  intro y hy
  rcases hy with ⟨hy_mem, hy_max, _hy_zero⟩
  exact hstrictConcave.eq_of_isMaxOn hy_max hmax_t₀ ⟨hy_mem.1.le, hy_mem.2.le⟩
    ⟨ht₀.1.le, ht₀.2.le⟩

/-- Unique interior maximizer from the standard oracle-data package together
with a supplied interior FOC root.

This is the root-based analogue of
`existsUnique_oracleContinuousProfit_interior_maximizer_of_FOC_left_pos`. It is
useful when a proof already carries an optimizer witness `t₀` with
`oracleFOC ... t₀ = 0` and does not want to go back through the left-endpoint
sign test. -/
theorem existsUnique_oracleContinuousProfit_interior_maximizer_of_oracle_data
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    {a b c T t₀ : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hg_concave : ConcaveOn ℝ (Set.Icc 1 T) (fun t => m (scalingLaw a b t)))
    (hm_deriv : ∀ t ∈ Set.Icc (1 : Real) T, HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg : ∀ t ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b t) < 0)
    (ht₀ : t₀ ∈ Set.Ioo (1 : Real) T)
    (ht₀_zero : oracleFOC m' a b c T t₀ = 0) :
    ∃! t,
      t ∈ Set.Ioo (1 : Real) T ∧
        IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t ∧
        oracleFOC m' a b c T t = 0 := by
  have hT : 1 < T := lt_trans ht₀.1 ht₀.2
  have hstrictConcave :
      StrictConcaveOn ℝ (Set.Icc 1 T) (oracleContinuousProfit m a b c T) := by
    exact
      strictConcaveOn_oracleContinuousProfit_of_concaveOn_of_mDeriv_neg hm_cont ha hb hT hg_concave
        hm_deriv hm'_neg
  have hanti :
      StrictAntiOn (oracleFOC m' a b c T) (Set.Ioo (1 : Real) T) := by
    exact strictAntiOn_oracleFOC_of_concaveOn_of_mDeriv_neg ha hb hg_concave hm_deriv hm'_neg
  have hmax_t₀ : IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t₀ := by
    exact
      isMaxOn_oracleContinuousProfit_of_oracleFOC_zero hm_cont (a := a) (b := b) (c := c) (T := T)
        (t₀ := t₀) ht₀.2 ht₀.1 hm_deriv hanti ht₀_zero
  refine ⟨t₀, ⟨ht₀, hmax_t₀, ht₀_zero⟩, ?_⟩
  intro y hy
  rcases hy with ⟨hy_mem, hy_max, _hy_zero⟩
  exact hstrictConcave.eq_of_isMaxOn hy_max hmax_t₀ ⟨hy_mem.1.le, hy_mem.2.le⟩
    ⟨ht₀.1.le, ht₀.2.le⟩

theorem oracleContinuousProfit_wellPosed_interior_of_FOC_left_pos
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    (hm'_cont : Continuous m')
    {a b c T : Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hc : 0 < c)
    (hT : 1 < T)
    (hg_concave : ConcaveOn ℝ (Set.Icc 1 T) (fun t => m (scalingLaw a b t)))
    (hm_deriv :
      ∀ t ∈ Set.Icc (1 : Real) T,
        HasDerivAt m (m' (scalingLaw a b t)) (scalingLaw a b t))
    (hm'_neg : ∀ t ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b t) < 0)
    (hleft : 0 < oracleFOC m' a b c T 1) :
    StrictConcaveOn ℝ (Set.Icc 1 T) (oracleContinuousProfit m a b c T) ∧
      ∃! t,
        t ∈ Set.Ioo (1 : Real) T ∧
          IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t ∧
          oracleFOC m' a b c T t = 0 := by
  constructor
  · exact
      strictConcaveOn_oracleContinuousProfit_of_concaveOn_of_mDeriv_neg hm_cont ha hb hT
        hg_concave hm_deriv hm'_neg
  · exact
      existsUnique_oracleContinuousProfit_interior_maximizer_of_FOC_left_pos hm_cont hm'_cont ha hb
        hc hT hg_concave hm_deriv hm'_neg hleft

theorem oracleContinuousProfit_wellPosed_interior_of_modelRegular
    {m : Real → Real}
    (hm_cont : Continuous m)
    (hderiv_cont : Continuous (deriv m))
    {a b c T : Real}
    (hreg : MLRM.ModelRegular a b c m)
    (hconcave : MLRM.RevenueConcaveInData a b m)
    (hT : 1 < T)
    (hm_deriv :
      ∀ t ∈ Set.Icc (1 : Real) T,
        HasDerivAt m (deriv m (scalingLaw a b t)) (scalingLaw a b t))
    (hleft : 0 < oracleFOC (deriv m) a b c T 1) :
    StrictConcaveOn ℝ (Set.Icc 1 T) (oracleContinuousProfit m a b c T) ∧
      ∃! t,
        t ∈ Set.Ioo (1 : Real) T ∧
          IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t ∧
          oracleFOC (deriv m) a b c T t = 0 := by
  obtain ⟨ha, hb, _hb_lt_one⟩ := hreg.scaling
  have hc : 0 < c := hreg.cost
  have hconcave_pointwise : MLRM.RevenuePointwiseConcaveInData a b m :=
    hconcave.pointwise
  have hg_concave : ConcaveOn ℝ (Set.Icc 1 T) (fun t => m (scalingLaw a b t)) :=
    hconcave_pointwise.subset (s := Set.Icc 1 T) (fun _ hx => Set.mem_Ici.mpr hx.1)
      (convex_Icc 1 T)
  have hm'_neg :
      ∀ t ∈ Set.Ioo (1 : Real) T, deriv m (scalingLaw a b t) < 0 := by
    intro t ht
    exact hreg.revenue.marginal_negative (scalingLaw a b t)
      (Set.mem_Ici.mpr (scalingLaw_pos_of_pos ha (lt_trans zero_lt_one ht.1)).le)
  exact
    oracleContinuousProfit_wellPosed_interior_of_FOC_left_pos
      (m := m) (m' := deriv m) hm_cont hderiv_cont ha hb hc hT hg_concave hm_deriv
      hm'_neg hleft

theorem oracleContinuousProfit_wellPosed_interior_of_modelRegular_of_FOC_left_pos
    {m : Real → Real}
    {a b c T : Real}
    (hreg : MLRM.ModelRegular a b c m)
    (hconcave : MLRM.RevenueConcaveInData a b m)
    (hT : 1 < T)
    (hleft : 0 < oracleFOC (deriv m) a b c T 1) :
    StrictConcaveOn ℝ (Set.Icc 1 T) (oracleContinuousProfit m a b c T) ∧
      ∃! t,
        t ∈ Set.Ioo (1 : Real) T ∧
          IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t ∧
          oracleFOC (deriv m) a b c T t = 0 := by
  obtain ⟨ha, hb, _hb_lt_one⟩ := hreg.scaling
  have hc : 0 < c := hreg.cost
  have hconcave_pointwise : MLRM.RevenuePointwiseConcaveInData a b m :=
    hconcave.pointwise
  have hg_concave : ConcaveOn ℝ (Set.Icc 1 T) (fun t => m (scalingLaw a b t)) :=
    hconcave_pointwise.subset (s := Set.Icc 1 T) (fun _ hx => Set.mem_Ici.mpr hx.1)
      (convex_Icc 1 T)
  have hm_deriv :
      ∀ t ∈ Set.Icc (1 : Real) T,
        HasDerivAt m (deriv m (scalingLaw a b t)) (scalingLaw a b t) := by
    intro t ht
    exact
      hreg.hasDerivAt_revenue_of_pos
        (scalingLaw_pos_of_pos ha (lt_of_lt_of_le zero_lt_one ht.1))
  have hm'_neg :
      ∀ t ∈ Set.Ioo (1 : Real) T, deriv m (scalingLaw a b t) < 0 := by
    intro t ht
    exact hreg.revenue.marginal_negative (scalingLaw a b t)
      (Set.mem_Ici.mpr (scalingLaw_pos_of_pos ha (lt_trans zero_lt_one ht.1)).le)
  constructor
  · exact
      strictConcaveOn_oracleContinuousProfit_of_concaveOn_of_mDeriv_neg_of_continuousOn
        hreg.continuousOn_revenue ha hb hT hg_concave hm_deriv hm'_neg
  · exact
      existsUnique_oracleContinuousProfit_interior_maximizer_of_FOC_left_pos_of_continuousOn
        (m := m) (m' := deriv m) hreg.continuousOn_revenue
        (fun v hv => hreg.continuousAt_revenue_deriv_of_pos hv)
        ha hb hc hT hg_concave hm_deriv hm'_neg hleft

theorem eventually_oracleFOC_left_pos_of_modelRegular
    {m : Real → Real}
    {a b c : Real}
    (hreg : MLRM.ModelRegular a b c m) :
    ∀ᶠ T : Real in Filter.atTop, 0 < oracleFOC (deriv m) a b c T 1 := by
  obtain ⟨ha, hb, _hb_lt_one⟩ := hreg.scaling
  have hc : 0 < c := hreg.cost
  have hderiv_neg : deriv m a < 0 :=
    hreg.revenue.marginal_negative a (Set.mem_Ici.mpr ha.le)
  let d : Real := a * b * (-(deriv m a))
  have hd_pos : 0 < d := by
    dsimp [d]
    exact mul_pos (mul_pos ha hb) (neg_pos.mpr hderiv_neg)
  refine Filter.eventually_atTop.2 ⟨1 + c / d + 1, ?_⟩
  intro T hT
  rw [oracleFOC_left]
  have hT_minus : c / d < T - 1 := by
    dsimp [d] at hT
    linarith
  have hc_lt : c < d * (T - 1) := by
    simpa [mul_comm] using (div_lt_iff₀ hd_pos).mp hT_minus
  dsimp [d] at hc_lt
  nlinarith

theorem eventually_oracleContinuousProfit_wellPosed_interior_of_modelRegular
    {m : Real → Real}
    {a b c : Real}
    (hreg : MLRM.ModelRegular a b c m)
    (hconcave : MLRM.RevenueConcaveInData a b m) :
    ∀ᶠ T : Real in Filter.atTop,
      StrictConcaveOn ℝ (Set.Icc 1 T) (oracleContinuousProfit m a b c T) ∧
        ∃! t,
          t ∈ Set.Ioo (1 : Real) T ∧
            IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t ∧
            oracleFOC (deriv m) a b c T t = 0 := by
  filter_upwards [eventually_gt_atTop (1 : Real), eventually_oracleFOC_left_pos_of_modelRegular hreg]
    with T hT hleft
  exact oracleContinuousProfit_wellPosed_interior_of_modelRegular_of_FOC_left_pos
    hreg hconcave hT hleft

end MLRM.Oracle
