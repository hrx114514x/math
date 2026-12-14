import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Suite.MatroidV10RigidityTrace

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C D : Type} [Fintype E] [Fintype C] [Fintype D]
  [DecidableEq E] [DecidableEq C] [Nonempty E]

/-- Dense disjoint-per-color rows cannot give independent trace
coordinates: equality in incidence counting creates a color-sum
relation. This is the final step of the rainbow obstruction criterion. -/
theorem sparse_rainbow_dense_rows_not_injective
    (block : D→Finset E) (col : D→C)
    (hC : 2≤Fintype.card C)
    (hD : ∀ i j,col i=col j → i≠j → Disjoint (block i) (block j))
    (hSize : ∀ i,Fintype.card C≤(block i).card) :
    ¬Function.Injective (traceLinear block) := by
  classical
  intro hInj
  let k := Fintype.card C
  let n := Fintype.card E
  let b := Fintype.card D
  let R (c : C) := (Finset.univ : Finset D).filter (fun d => col d=c)
  let cover (c : C) := (R c).biUnion block
  have hk : 0<k := by dsimp [k]; omega
  have hn : 0<n := Fintype.card_pos
  have hDis (c : C) : Set.PairwiseDisjoint (↑(R c) : Set D) block := fun i hi j hj hn =>
    hD i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hn
  have hCount (c : C) : (cover c).card=∑ i∈R c,(block i).card := Finset.card_biUnion (hDis c)
  have hTot : (∑ c : C,(cover c).card)=∑ d : D,(block d).card := by
    simp_rw [hCount]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (col i)) _
  have hLo : k*b≤∑ d : D,(block d).card := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset D)) (fun d _ => hSize d)
    simpa [k,b,Nat.mul_comm] using h
  have hHi : (∑ c : C,(cover c).card)≤k*n := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun c _ => Finset.card_le_univ (cover c))
    simpa [k,n,Nat.mul_comm] using h
  have hDim : n≤b := by
    simpa [n,b,Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hInj
  have hEq : b=n := by
    have hh : k*b≤k*n := hLo.trans (hTot ▸ hHi)
    exact le_antisymm (Nat.le_of_mul_le_mul_left hh hk) hDim
  have hTot' : (∑ c : C,(cover c).card)=k*n := by
    apply le_antisymm hHi
    simpa [hEq] using hLo.trans_eq hTot.symm
  have hFull (c : C) : cover c=Finset.univ := by
    apply Finset.eq_univ_of_card
    have hLe : (cover c).card≤n := Finset.card_le_univ _
    apply le_antisymm hLe
    apply le_of_not_gt
    intro h
    have hS := Finset.sum_lt_sum (s := (Finset.univ : Finset C))
      (fun c _ => Finset.card_le_univ (cover c)) ⟨c,Finset.mem_univ _,h⟩
    simp [hTot',k,n,Nat.mul_comm] at hS
  have hSurj : Function.Surjective (traceLinear block) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [Module.finrank_fintype_fun_eq_card,← hEq,n,b])).mp hInj
  obtain ⟨c,_,c',_,hcc⟩ := Finset.one_lt_card.mp (show 1<(Finset.univ : Finset C).card by
    rw [Finset.card_univ]; omega)
  let target (d : D) : ℝ := if col d=c then 1 else 0
  obtain ⟨x,hx⟩ := hSurj target
  have hMass (c₀ : C) : (∑ a : E,x a)=∑ d∈R c₀,target d := by
    rw [← hFull c₀,show cover c₀=(R c₀).biUnion block from rfl,Finset.sum_biUnion (hDis c₀)]
    apply Finset.sum_congr rfl
    intro d _
    exact congrFun hx d
  have hP : (∑ d∈R c,target d)>0 := by
    have hN : (R c).Nonempty := by
      apply Classical.byContradiction
      intro hn
      have hE : cover c=∅ := by
        unfold cover
        rw [Finset.not_nonempty_iff_eq_empty.mp hn]
        simp
      exact (Finset.univ_nonempty (α := E)).ne_empty ((hFull c).symm.trans hE)
    exact Finset.sum_pos (fun d hd => by simp [target,(Finset.mem_filter.mp hd).2]) hN
  have hZ : (∑ d∈R c',target d)=0 := by
    apply Finset.sum_eq_zero
    intro d hd
    simp [target,(Finset.mem_filter.mp hd).2,Ne.symm hcc]
  linarith only [hP,hZ,hMass c,hMass c']

#print axioms sparse_rainbow_dense_rows_not_injective
end
end MatroidBounds
