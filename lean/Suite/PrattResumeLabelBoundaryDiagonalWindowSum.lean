import Suite.PrattResumeLabelActualBoundaryDiagonal
namespace Pratt
open scoped BigOperators Classical
noncomputable section

theorem pratt_label_boundary_diagonal_window_sum (X : ℕ) (g : ℕ→ℝ) (c : ℝ) :
    prattLabelActualBoundaryDiagonal X g c =
      ∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,
        ∑ q∈(children p).filter (fun q=>q∉prattLabelSourceCutoff X),
          (prattLabelCentered g c q)^2 := by
  unfold prattLabelActualBoundaryDiagonal
  let P := (Finset.Icc (X+1) (2*X)).filter Nat.Prime
  let V := prattLabelActualBoundaryPairs X
  let Y := prattLabelCentered g c
  let D := prattLabelSourceCutoff X
  have hMap : ∀ z∈V,z.1∈P := by
    intro z hz
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  change (∑ z∈V,Y z.2^2)=∑ p∈P,∑ q∈(children p).filter (fun q=>q∉D),Y q^2
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  apply Finset.sum_congr rfl
  intro p hp
  have hP := (Finset.mem_filter.mp hp).2
  have hN : 0<p-1 := by have H:=hP.two_le; omega
  symm
  apply Finset.sum_bij (fun q _=>(p,q))
  · intro q hq
    obtain ⟨hq,hD⟩:=Finset.mem_filter.mp hq
    have hqP := child_prime hq
    have hqD := Nat.dvd_of_mem_primeFactors hq
    have hqU : q≤2*X := (Nat.le_of_dvd hN hqD).trans (by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hp,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqP.pos,hqU⟩,hqP⟩⟩,hqD,hD⟩,rfl⟩
  · intro a _ b _ h
    exact congrArg Prod.snd h
  · intro z hz
    obtain ⟨hV,hEq⟩:=Finset.mem_filter.mp hz
    obtain ⟨hS,hDvd,hD⟩:=Finset.mem_filter.mp hV
    have hqP := (Finset.mem_filter.mp (Finset.mem_product.mp hS).2).2
    have hq : z.2∈children p := Nat.mem_primeFactors.mpr ⟨hqP,by rwa [hEq] at hDvd,hN.ne'⟩
    exact ⟨z.2,Finset.mem_filter.mpr ⟨hq,hD⟩,Prod.ext hEq.symm rfl⟩
  · intros
    rfl

#print axioms pratt_label_boundary_diagonal_window_sum
end
end Pratt
