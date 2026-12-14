import Suite.PrattResumeLabelCenteredInteriorReindex
namespace Pratt
open scoped BigOperators Classical
noncomputable section

def prattLabelInteriorBasePrimes (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2*X)).filter Nat.Prime

def prattLabelInteriorInner (X q : ℕ) : Finset ℕ :=
  (prattLabelInteriorBasePrimes X).filter
    (fun r=>q≠r ∧ q*r∈prattLabelSourceCutoff X)

theorem pratt_label_interior_pairs_split (X : ℕ) (Z : ℕ×ℕ→ℝ) :
    let P := prattLabelInteriorBasePrimes X
    let D := prattLabelSourceCutoff X
    (∑ z∈((P×ˢP).filter (fun z=>prattLabelPairDivisor z.1 z.2∈D)), Z z) =
      (∑ q∈P.filter (fun q=>q∈D), Z (q,q))+
      ∑ q∈P, ∑ r∈prattLabelInteriorInner X q, Z (q,r) := by
  dsimp only
  let P := prattLabelInteriorBasePrimes X
  let D := prattLabelSourceCutoff X
  let B := (P×ˢP).filter (fun z=>prattLabelPairDivisor z.1 z.2∈D)
  let E := B.filter (fun z=>z.1=z.2)
  let R := B.filter (fun z=>z.1≠z.2)
  change (∑ z∈B,Z z)=(∑ q∈P.filter (fun q=>q∈D),Z (q,q))+
    ∑ q∈P,∑ r∈prattLabelInteriorInner X q,Z (q,r)
  have hER : (∑ z∈E,Z z)+(∑ z∈R,Z z)=∑ z∈B,Z z :=
    Finset.sum_filter_add_sum_filter_not B (fun z=>z.1=z.2) Z
  rw [←hER]
  congr 1
  · symm
    apply Finset.sum_bij (fun q _=>(q,q))
    · intro q hq
      obtain ⟨hq,hqd⟩:=Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hq,hq⟩,by simpa [prattLabelPairDivisor] using hqd⟩,rfl⟩
    · intro a _ b _ h
      exact congrArg Prod.fst h
    · intro z hz
      obtain ⟨hB,hz⟩:=Finset.mem_filter.mp hz
      obtain ⟨hS,hM⟩:=Finset.mem_filter.mp hB
      refine ⟨z.1,Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hS).1,?_⟩,Prod.ext rfl hz⟩
      simpa [prattLabelPairDivisor,hz] using hM
    · intros
      rfl
  · let f (z : ℕ×ℕ) := z.1
    have hMap : ∀ z∈R,f z∈P := by
      intro z hz
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).1
    rw [←Finset.sum_fiberwise_of_maps_to hMap]
    apply Finset.sum_congr rfl
    intro q hq
    symm
    apply Finset.sum_bij (fun r _=>(q,r))
    · intro r hr
      obtain ⟨hr,hne,hD⟩:=Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hq,hr⟩,by simpa [prattLabelPairDivisor,hne] using hD⟩,hne⟩,rfl⟩
    · intro a _ b _ h
      exact congrArg Prod.snd h
    · intro z hz
      obtain ⟨hR,hq'⟩:=Finset.mem_filter.mp hz
      obtain ⟨hB,hne⟩:=Finset.mem_filter.mp hR
      obtain ⟨hS,hM⟩:=Finset.mem_filter.mp hB
      have E : z.1=q := hq'
      refine ⟨z.2,Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hS).2,?_,?_⟩,Prod.ext E.symm rfl⟩
      · simpa [E] using hne
      · rw [prattLabelPairDivisor,if_neg hne,E] at hM
        exact hM
    · intros
      rfl

#print axioms pratt_label_interior_pairs_split
end
end Pratt
