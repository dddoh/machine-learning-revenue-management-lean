import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MLRM.Model.Revenue.Regularity

/-!
# Bounds for revenue functions

Reusable bounds for revenue functions as functions of model performance.
-/

noncomputable section

namespace MLRM

/--
A uniform bound `|m'| ≤ M` on `[0,a]` controls the revenue loss
`|m(x)-m(0)|` by the linear bound `M x`.
-/
theorem norm_m_sub_m_zero_le_of_bdd_deriv
    {m m' : Real → Real}
    {a M x : Real}
    (_ha : 0 < a)
    (hx : x ∈ Set.Icc (0 : Real) a)
    (hm_cont_on : ContinuousOn m (Set.Icc (0 : Real) a))
    (hm_deriv : ∀ v ∈ Set.Ioo (0 : Real) a, HasDerivAt m (m' v) v)
    (hm'_bound : ∀ v ∈ Set.Icc (0 : Real) a, |m' v| ≤ M) :
    |m x - m 0| ≤ M * x := by
  by_cases hx_zero : x = 0
  · simp [hx_zero]
  have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx_zero)
  have hcont_x : ContinuousOn m (Set.Icc (0 : Real) x) :=
    hm_cont_on.mono (fun y hy => ⟨hy.1, le_trans hy.2 hx.2⟩)
  have hderiv_x :
      ∀ y ∈ Set.Ioo (0 : Real) x, HasDerivAt m (m' y) y := by
    intro y hy
    exact hm_deriv y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩
  rcases
    exists_hasDerivAt_eq_slope
      (f := m) (f' := m') hx_pos hcont_x hderiv_x with
    ⟨y, hy, hyslope⟩
  have hy_Icc : y ∈ Set.Icc (0 : Real) a :=
    ⟨hy.1.le, (lt_of_lt_of_le hy.2 hx.2).le⟩
  have hbound_y : |m' y| ≤ M := hm'_bound y hy_Icc
  have hslope_bound : |(m x - m 0) / (x - 0)| ≤ M := by
    simpa [hyslope] using hbound_y
  have hx_abs : |x - 0| = x := by
    simp [abs_of_pos hx_pos]
  rw [abs_div, hx_abs] at hslope_bound
  exact (div_le_iff₀ hx_pos).mp hslope_bound

end MLRM
