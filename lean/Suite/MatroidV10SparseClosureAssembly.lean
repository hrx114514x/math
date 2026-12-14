import Suite.MatroidV10SparseMergeClips
import Suite.MatroidV10SparseTerminalExtensions

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E G Ω : Type} [Fintype E] [DecidableEq E] [DecidableEq G] [Fintype Ω]

/-- Sparse §8 single-realization accounting. The outside-closure
    partition and clipping really cancel the closure-slack term, without
    assuming X is the sum of the retained masses. -/
theorem sparse_one_realization_closure_charge
    (k : ℝ) (x z : E → ℝ) (hxz : ∀ e,z e≤x e)
    (P U : Finset E) (Gset : Finset G) (Q B T : G → Finset E)
    (s s₀ ρ : ℝ) (hρ : 0≤ρ) (hs₀ : 0≤s₀)
    (hClosure : rankLoad x U = k*(P.card:ℝ)-s-ρ)
    (hClip : rankLoad x Finset.univ-rankLoad z Finset.univ ≤ s-s₀)
    (hPart : Finset.univ\U=Gset.biUnion (fun g => Q g∪B g))
    (hDis : Set.PairwiseDisjoint (↑Gset : Set G) (fun g => Q g∪B g))
    (hQB : ∀ g∈Gset, Disjoint (Q g) (B g))
    (hBound : ∀ g∈Gset,
      rankLoad z (Q g)+rankLoad z (B g) ≤
        (k-1)-(9/100)*rankLoad z (T g)-(5/1000)*((k-1)-rankLoad z (Q g))+
          (5/1000+2/k)*rankLoad z (B g)) :
    let L_U := rankLoad x U-rankLoad z U
    let R₀ := ρ+s₀+L_U+∑ g∈Gset,rankLoad z (T g)
    let Δ := ∑ g∈Gset,((k-1)-rankLoad z (Q g))
    rankLoad x Finset.univ≤k*(P.card:ℝ)+(k-1)*(Gset.card:ℝ)-
      (9/100)*R₀-(5/1000)*Δ+(5/1000+2/k)*(∑ g∈Gset,rankLoad z (B g)) := by
  classical
  dsimp only
  let L_U := rankLoad x U-rankLoad z U
  let R₀ := ρ+s₀+L_U+∑ g∈Gset,rankLoad z (T g)
  let Δ := ∑ g∈Gset,((k-1)-rankLoad z (Q g))
  have hLU : 0≤L_U := sub_nonneg.mpr (Finset.sum_le_sum (fun e _ => hxz e))
  have hFrame (w : E → ℝ) :
      rankLoad w (Finset.univ\U)+rankLoad w U=rankLoad w Finset.univ :=
    Finset.sum_sdiff (Finset.subset_univ U)
  have hOutside : rankLoad x (Finset.univ\U)≤rankLoad z (Finset.univ\U)+(s-s₀-L_U) := by
    unfold L_U
    linarith only [hFrame x,hFrame z,hClip]
  have hTotalZ : rankLoad z (Finset.univ\U)=∑ g∈Gset,(rankLoad z (Q g)+rankLoad z (B g)) := by
    unfold rankLoad
    rw [hPart,Finset.sum_biUnion hDis]
    exact Finset.sum_congr rfl (fun g hg => Finset.sum_union (hQB g hg))
  have hSum := Finset.sum_le_sum (s := Gset) (fun g hg => hBound g hg)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hSum
  rw [hTotalZ] at hOutside
  change rankLoad x Finset.univ≤k*(P.card:ℝ)+(k-1)*(Gset.card:ℝ)-
    (9/100)*R₀-(5/1000)*Δ+(5/1000+2/k)*(∑ g∈Gset,rankLoad z (B g))
  dsimp [R₀,Δ]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  simp only [Finset.sum_add_distrib] at hOutside
  linear_combination (hFrame x).symm + hOutside + hSum + hClosure + (91/100:ℝ)*hLU + (91/100:ℝ)*hρ + (91/100:ℝ)*hs₀

/-- The exact sparse endpoint from the original local clipping/assignment
    charges and global pressure premises. The latter must still be
    derived from constructive representative extraction. -/
theorem sparse_global_endpoint_from_verified_charges
    (k τ X b R D cheap : ℝ)
    (hk : 10^10≤k) (hX : 0<X) (hb : 0≤b) (hR : 0≤R) (hD : 0≤D)
    (hLocalAggregate : τ*X≤(k-1)*X+b-(9/100)*R-(5/1000)*D+(5/1000+2/k)*cheap)
    (hExpensive : cheap≤4*R)
    (hPressure : 3*(k/1000)*(b-R/(k/1000))≤b+1007*R+1500*D) :
    τ≤k-1 := by
  have hk0 : 0<k := by linarith
  have hP := sparse_pivot_budget k b R D hk hb hR hD hPressure
  have hCoeff : 0≤(5/1000+2/k) := by positivity
  have hCC : 4*(5/1000+2/k)≤3/100 := by
    have hh : 2/k≤1/400 := (div_le_iff₀ hk0).mpr (by
      have h : (800:ℝ)≤k := (by norm_num : (800:ℝ)≤10^10).trans hk
      linarith only [h])
    linarith only [hh]
  have hh := mul_le_mul_of_nonneg_left hExpensive hCoeff
  have hc := mul_le_mul_of_nonneg_right hCC hR
  apply sparse_finish k τ X b R D hk hX hR hD hP
  nlinarith only [hLocalAggregate,hh,hc]

#print axioms sparse_one_realization_closure_charge
#print axioms sparse_global_endpoint_from_verified_charges
end
end MatroidBounds
