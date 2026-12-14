import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Defs
namespace PPTRank
theorem actual_finite_sum_is_independent_of_index_instance
    {I M : Type*} [AddCommMonoid M] (f : I→M) (a b : Fintype I) :
    @Finset.sum I M _ (@Finset.univ I a) f=@Finset.sum I M _ (@Finset.univ I b) f := by
  rw [Subsingleton.elim a b]
end PPTRank
