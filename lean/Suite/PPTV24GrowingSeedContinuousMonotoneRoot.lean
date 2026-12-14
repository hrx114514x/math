import Mathlib.Topology.Order.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.Order.Field
namespace LeanSuite.PPTSlot
open Set Filter
open scoped Topology

/-- Unique roots on a common compact real interval move continuously
under continuous parameters and strict monotonicity. -/
theorem seed_continuous_monotone_root
    {X : Type} [TopologicalSpace X] (S : Set X) (P : X→ℝ→ℝ)
    (h : X→ℝ) (u : X→ℝ) (lo hi : ℝ)
    (cont : ∀ y∈Icc lo hi, ContinuousOn (fun x=>P x y) S) (hc : ContinuousOn h S)
    (mono : ∀ x∈S,StrictMonoOn (P x) (Icc lo hi))
    (bounds : ∀ x∈S,u x∈Icc lo hi)
    (zeros : ∀ x∈S,P x (u x)=h x) :
    ContinuousOn u S := by
  intro x hx
  change Tendsto u (𝓝[S] x) (𝓝 (u x))
  apply tendsto_order.2
  constructor
  · intro a ax
    by_cases al : a<lo
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact al.trans_le (bounds y hy).1
    · have aB : a∈Icc lo hi := ⟨le_of_not_gt al,ax.le.trans (bounds x hx).2⟩
      have e : P x a < h x := (mono x hx aB (bounds x hx) ax).trans_eq (zeros x hx)
      have N := ((cont a aB x hx).sub (hc x hx)).eventually (eventually_lt_nhds (sub_neg.mpr e))
      filter_upwards [N,self_mem_nhdsWithin] with y he hy
      by_contra! e0
      have V := (mono y hy).monotoneOn (bounds y hy) aB e0
      rw [zeros y hy] at V
      exact (not_lt_of_ge V) (sub_neg.mp he)
  · intro b xb
    by_cases bh : hi<b
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (bounds y hy).2.trans_lt bh
    · have bB : b∈Icc lo hi := ⟨(bounds x hx).1.trans xb.le,le_of_not_gt bh⟩
      have e : h x<P x b := (zeros x hx).symm.trans_lt (mono x hx (bounds x hx) bB xb)
      have N := ((hc x hx).sub (cont b bB x hx)).eventually (eventually_lt_nhds (sub_neg.mpr e))
      filter_upwards [N,self_mem_nhdsWithin] with y he hy
      by_contra! e0
      have V := (mono y hy).monotoneOn bB (bounds y hy) e0
      rw [zeros y hy] at V
      exact (not_lt_of_ge V) (sub_neg.mp he)

#print axioms seed_continuous_monotone_root
end LeanSuite.PPTSlot
