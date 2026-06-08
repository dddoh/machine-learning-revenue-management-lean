import MLRM.Oracle.DiscreteProfit

/-!
# Finite optimizers for the discrete oracle

Basic finite-horizon argmax facts for `discreteProfit`.
-/

noncomputable section

namespace MLRM.Oracle

/--
On the finite grid `{1, ..., N}`, the discrete oracle profit admits a maximizer
whenever `1 ≤ N`.
-/
theorem exists_discrete_argmax_nat_horizon
    {m : Real → Real}
    {a b c : Real}
    {N : ℕ}
    (hN : 1 ≤ N) :
    ∃ nStar,
      1 ≤ nStar ∧
        nStar ≤ N ∧
        ∀ n : ℕ, 1 ≤ n → n ≤ N →
          discreteProfit m a b c (N : Real) n ≤
            discreteProfit m a b c (N : Real) nStar := by
  let s : Finset ℕ := Finset.Icc 1 N
  have hs_nonempty : s.Nonempty := by
    exact ⟨1, by simpa [s] using Finset.left_mem_Icc.mpr hN⟩
  rcases Finset.exists_max_image s (fun n => discreteProfit m a b c (N : Real) n) hs_nonempty with
    ⟨nStar, hnStar_mem, hmax⟩
  refine ⟨nStar, ?_, ?_, ?_⟩
  · exact (Finset.mem_Icc.mp hnStar_mem).1
  · exact (Finset.mem_Icc.mp hnStar_mem).2
  · intro n hn1 hnN
    exact hmax n (by exact Finset.mem_Icc.mpr ⟨hn1, hnN⟩)

end MLRM.Oracle
