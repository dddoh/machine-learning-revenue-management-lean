import MLRM.Oracle.ContinuousProfit.WellPosed

noncomputable section

open MeasureTheory Filter Topology
open scoped Interval

namespace MLRM.Oracle

/-- Choose a consistent optimizer family from a unique interior-maximizer package.

This is a thin choice bridge: whenever a parameter family comes with eventual
unique interior maximizers, we can package those witnesses into a single
function `t p T` while preserving the optimizer/FOC data at every admissible
parameter-horizon pair. -/
theorem exists_oracleContinuousProfit_interior_maximizer_family
    {m m' : Real → Real}
    {c T0 : Real}
    {K : Set (Real × Real)}
    (hunique :
      ∀ p ∈ K, ∀ T ≥ T0,
        ∃! t,
          t ∈ Set.Ioo (1 : Real) T ∧
            IsMaxOn (oracleContinuousProfit m p.1 p.2 c T) (Set.Icc 1 T) t ∧
            oracleFOC m' p.1 p.2 c T t = 0) :
    ∃ t : (Real × Real) → Real → Real,
      ∀ p ∈ K, ∀ T ≥ T0,
        t p T ∈ Set.Ioo (1 : Real) T ∧
          IsMaxOn (oracleContinuousProfit m p.1 p.2 c T) (Set.Icc 1 T) (t p T) ∧
          oracleFOC m' p.1 p.2 c T (t p T) = 0 := by
  classical
  let t : (Real × Real) → Real → Real := fun p T =>
    if hpT : p ∈ K ∧ T0 ≤ T then
      Classical.choose (hunique p hpT.1 T hpT.2).exists
    else 1
  refine ⟨t, ?_⟩
  intro p hp T hT
  simpa [t, hp, hT] using Classical.choose_spec (hunique p hp T hT).exists



/-- Choose a consistent eventual optimizer family from eventual unique interior
maximizers along the horizon variable.

This is the one-parameter analogue of
`exists_oracleContinuousProfit_interior_maximizer_family`. It is intended for
the asymptotic and monotonicity developments, where the optimizer is indexed by
the horizon `T` and uniqueness is only needed eventually. -/
theorem exists_eventual_oracleContinuousProfit_interior_maximizer_family
    {m m' : Real → Real}
    {a b c : Real}
    (hunique :
      ∀ᶠ T : Real in Filter.atTop,
        ∃! t,
          t ∈ Set.Ioo (1 : Real) T ∧
            IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t ∧
            oracleFOC m' a b c T t = 0) :
    ∃ t : Real → Real,
      ∀ᶠ T : Real in Filter.atTop,
        t T ∈ Set.Ioo (1 : Real) T ∧
          IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) (t T) ∧
          oracleFOC m' a b c T (t T) = 0 := by
  classical
  rcases Filter.eventually_atTop.1 hunique with ⟨T0, hT0⟩
  let t : Real → Real := fun T =>
    if hT : T0 ≤ T then
      Classical.choose (hT0 T hT).exists
    else 1
  refine ⟨t, Filter.eventually_atTop.2 ⟨T0, ?_⟩⟩
  intro T hT
  simpa [t, hT] using Classical.choose_spec (hT0 T hT).exists

/-- Canonically select an eventual optimizer family from eventual unique interior
maximizers.

This repackages
`exists_eventual_oracleContinuousProfit_interior_maximizer_family`
as a named eventual family, so asymptotic theorems can refer to a fixed
optimizer map instead of carrying an existential witness. -/
noncomputable def eventualOracleContinuousProfitInteriorMaximizerFamily
    {m m' : Real → Real}
    {a b c : Real}
    (hunique :
      ∀ᶠ T : Real in Filter.atTop,
        ∃! t,
          t ∈ Set.Ioo (1 : Real) T ∧
            IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t ∧
            oracleFOC m' a b c T t = 0) :
    Real → Real :=
  Classical.choose
    (exists_eventual_oracleContinuousProfit_interior_maximizer_family
      (m := m) (m' := m') (a := a) (b := b) (c := c) hunique)

/-- Specification for `eventualOracleContinuousProfitInteriorMaximizerFamily`. -/
theorem eventualOracleContinuousProfitInteriorMaximizerFamily_spec
    {m m' : Real → Real}
    {a b c : Real}
    (hunique :
      ∀ᶠ T : Real in Filter.atTop,
        ∃! t,
          t ∈ Set.Ioo (1 : Real) T ∧
            IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) t ∧
            oracleFOC m' a b c T t = 0) :
    ∀ᶠ T : Real in Filter.atTop,
      eventualOracleContinuousProfitInteriorMaximizerFamily
          (m := m) (m' := m') (a := a) (b := b) (c := c) hunique T ∈
            Set.Ioo (1 : Real) T ∧
        IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T)
          (eventualOracleContinuousProfitInteriorMaximizerFamily
            (m := m) (m' := m') (a := a) (b := b) (c := c) hunique T) ∧
        oracleFOC m' a b c T
            (eventualOracleContinuousProfitInteriorMaximizerFamily
              (m := m) (m' := m') (a := a) (b := b) (c := c) hunique T) = 0 := by
  exact
    Classical.choose_spec
      (exists_eventual_oracleContinuousProfit_interior_maximizer_family
        (m := m) (m' := m') (a := a) (b := b) (c := c) hunique)

/-- Eventual uniqueness of the interior maximizer from eventual oracle data.

This packages the common pattern used throughout Section 2: once an eventual
family `t(T)` is already known to satisfy the interior FOC conditions, strict
concavity upgrades that witness to eventual uniqueness. -/
theorem eventually_existsUnique_oracleContinuousProfit_interior_maximizer_of_eventually_oracle_data
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    {a b c : Real}
    {t : Real → Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hOracle :
      ∀ᶠ T : Real in Filter.atTop,
        1 < T ∧
          (∀ s ∈ Set.Icc (1 : Real) T, HasDerivAt m (m' (scalingLaw a b s)) (scalingLaw a b s)) ∧
          (∀ s ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b s) < 0) ∧
          ConcaveOn ℝ (Set.Icc 1 T) (fun s => m (scalingLaw a b s)) ∧
          t T ∈ Set.Ioo (1 : Real) T ∧
          oracleFOC m' a b c T (t T) = 0) :
    ∀ᶠ T : Real in Filter.atTop,
      ∃! s,
        s ∈ Set.Ioo (1 : Real) T ∧
          IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) s ∧
          oracleFOC m' a b c T s = 0 := by
  filter_upwards [hOracle] with T hdata
  rcases hdata with ⟨_hT, hm_deriv, hm'_neg, hconcave, ht_mem, ht_zero⟩
  exact
    existsUnique_oracleContinuousProfit_interior_maximizer_of_oracle_data
      (m := m) (m' := m') hm_cont ha hb hconcave hm_deriv hm'_neg ht_mem ht_zero


/-- The canonical eventual optimizer family agrees eventually with any given
eventual oracle-data witness.

This is the uniqueness bridge used when transferring asymptotic statements from
an arbitrary eventual optimizer witness `t(T)` to the canonically selected
family `tSel(T)`. -/
theorem eventuallyEq_eventualOracleContinuousProfitInteriorMaximizerFamily_of_eventually_oracle_data
    {m m' : Real → Real}
    (hm_cont : Continuous m)
    {a b c : Real}
    {t : Real → Real}
    (ha : 0 < a)
    (hb : 0 < b)
    (hOracle :
      ∀ᶠ T : Real in Filter.atTop,
        1 < T ∧
          (∀ s ∈ Set.Icc (1 : Real) T, HasDerivAt m (m' (scalingLaw a b s)) (scalingLaw a b s)) ∧
          (∀ s ∈ Set.Ioo (1 : Real) T, m' (scalingLaw a b s) < 0) ∧
          ConcaveOn ℝ (Set.Icc 1 T) (fun s => m (scalingLaw a b s)) ∧
          t T ∈ Set.Ioo (1 : Real) T ∧
          oracleFOC m' a b c T (t T) = 0) :
    let hunique :=
      eventually_existsUnique_oracleContinuousProfit_interior_maximizer_of_eventually_oracle_data
        (m := m) (m' := m') hm_cont ha hb hOracle
    let tSel :=
      eventualOracleContinuousProfitInteriorMaximizerFamily
        (m := m) (m' := m') (a := a) (b := b) (c := c) hunique;
    ∀ᶠ T : Real in Filter.atTop, tSel T = t T := by
  let hunique :=
    eventually_existsUnique_oracleContinuousProfit_interior_maximizer_of_eventually_oracle_data
      (m := m) (m' := m') hm_cont ha hb hOracle
  let tSel :=
    eventualOracleContinuousProfitInteriorMaximizerFamily
      (m := m) (m' := m') (a := a) (b := b) (c := c) hunique
  have htSel :
      ∀ᶠ T : Real in Filter.atTop,
        tSel T ∈ Set.Ioo (1 : Real) T ∧
          IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) (tSel T) ∧
          oracleFOC m' a b c T (tSel T) = 0 := by
    simpa [tSel, hunique] using
      eventualOracleContinuousProfitInteriorMaximizerFamily_spec
        (m := m) (m' := m') (a := a) (b := b) (c := c) hunique
  filter_upwards [hunique, hOracle, htSel] with T huniq hdata hsel
  rcases hdata with ⟨_hT, hm_deriv, hm'_neg, hconcave, ht_mem, ht_zero⟩
  rcases hsel with ⟨htSel_mem, htSel_max, htSel_zero⟩
  have hanti :
      StrictAntiOn (oracleFOC m' a b c T) (Set.Ioo (1 : Real) T) := by
    exact strictAntiOn_oracleFOC_of_concaveOn_of_mDeriv_neg ha hb hconcave hm_deriv hm'_neg
  have ht_max :
      IsMaxOn (oracleContinuousProfit m a b c T) (Set.Icc 1 T) (t T) := by
    exact
      isMaxOn_oracleContinuousProfit_of_oracleFOC_zero
        hm_cont (a := a) (b := b) (c := c) (T := T) (t₀ := t T) ht_mem.2 ht_mem.1 hm_deriv hanti
        ht_zero
  rcases huniq with ⟨x, hx, huniqx⟩
  have ht_eq : t T = x := huniqx (t T) ⟨ht_mem, ht_max, ht_zero⟩
  have htSel_eq : tSel T = x := huniqx (tSel T) ⟨htSel_mem, htSel_max, htSel_zero⟩
  exact htSel_eq.trans ht_eq.symm

end MLRM.Oracle
