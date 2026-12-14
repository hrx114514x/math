import Suite.PrattResumeLabelMarkedLawSource
import Suite.PrattResumeLabelSquareWeights
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem pratt_label_prime_child_square_boundary_abs (X p : ℕ) (Y : ℕ→ℝ) :
    |(∑ q∈children p,Y q)^2 -
      (∑ z∈((children p×ˢchildren p).filter
          (fun z=>prattLabelPairDivisor z.1 z.2∈prattLabelSourceCutoff X)),Y z.1*Y z.2)-
      (∑ q∈((children p).filter (fun q=>q∉prattLabelSourceCutoff X)),Y q^2)|≤
      ∑ z∈((children p×ˢchildren p).filter
          (fun z=>z.1<z.2 ∧ z.1*z.2∉prattLabelSourceCutoff X)),2*|Y z.1*Y z.2| := by
  let D := prattLabelSourceCutoff X
  let P := children p
  let S := P×ˢP
  let f (z : ℕ×ℕ) := Y z.1*Y z.2
  let M (z : ℕ×ℕ) := prattLabelPairDivisor z.1 z.2
  let A := S.filter (fun z=>M z∈D)
  let B := S.filter (fun z=>M z∉D)
  let E := B.filter (fun z=>z.1=z.2)
  let R := B.filter (fun z=>z.1≠z.2)
  let L := S.filter (fun z=>z.1<z.2 ∧ z.1*z.2∉D)
  let T := S.filter (fun z=>z.2<z.1 ∧ z.1*z.2∉D)
  change |(∑ q∈P,Y q)^2 - (∑ z∈A,f z)-(∑ q∈P.filter (fun q=>q∉D),Y q^2)|≤
    ∑ z∈L,2*|f z|
  have hS : (∑ q∈P,Y q)^2=∑ z∈S,f z := by
    rw [pow_two,Finset.sum_mul,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
  have hAB : (∑ z∈A,f z)+(∑ z∈B,f z)=∑ z∈S,f z :=
    Finset.sum_filter_add_sum_filter_not S (fun z=>M z∈D) f
  have hER : (∑ z∈E,f z)+(∑ z∈R,f z)=∑ z∈B,f z :=
    Finset.sum_filter_add_sum_filter_not B (fun z=>z.1=z.2) f
  have hE : (∑ q∈P.filter (fun q=>q∉D),Y q^2)=∑ z∈E,f z := by
    apply Finset.sum_bij (fun q _=>(q,q))
    · intro q hq
      obtain ⟨hq,hqd⟩:=Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hq,hq⟩,by simpa [M,prattLabelPairDivisor] using hqd⟩,rfl⟩
    · intro a _ b _ h
      exact congrArg Prod.fst h
    · intro z hz
      obtain ⟨hB,hz⟩:=Finset.mem_filter.mp hz
      obtain ⟨hS,hM⟩:=Finset.mem_filter.mp hB
      refine ⟨z.1,Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hS).1,?_⟩,Prod.ext rfl hz⟩
      simpa [M,prattLabelPairDivisor,hz] using hM
    · intro q hq
      exact pow_two _
  have hRT : R=L∪T := by
    ext z
    simp only [R,B,L,T,Finset.mem_union,Finset.mem_filter,M]
    constructor
    · rintro ⟨⟨hS,hM⟩,hne⟩
      rw [prattLabelPairDivisor,if_neg hne] at hM
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hS,h,hM⟩
      · exact Or.inr ⟨hS,h,hM⟩
    · rintro (⟨hS,h,hM⟩|⟨hS,h,hM⟩)
      · exact ⟨⟨hS,by simpa [prattLabelPairDivisor,h.ne] using hM⟩,h.ne⟩
      · exact ⟨⟨hS,by simpa [prattLabelPairDivisor,h.ne'] using hM⟩,h.ne'⟩
  have hd : Disjoint L T := Finset.disjoint_left.mpr (fun z hz hz'=>
    (not_lt_of_ge (Finset.mem_filter.mp hz).2.1.le) (Finset.mem_filter.mp hz').2.1)
  have hLT : (∑ z∈L,f z)=∑ z∈T,f z := by
    apply Finset.sum_bij (fun z _=>z.swap)
    · intro z hz
      obtain ⟨hz',hz,hM⟩:=Finset.mem_filter.mp hz
      obtain ⟨h₁,h₂⟩:=Finset.mem_product.mp hz'
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂,h₁⟩,hz,by simpa [mul_comm] using hM⟩
    · intro a _ b _ h
      exact Prod.swap_injective h
    · intro z hz
      obtain ⟨hz',hz,hM⟩:=Finset.mem_filter.mp hz
      obtain ⟨h₁,h₂⟩:=Finset.mem_product.mp hz'
      exact ⟨z.swap,Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h₂,h₁⟩,hz,by simpa [mul_comm] using hM⟩,Prod.swap_swap _⟩
    · intro z hz
      exact mul_comm _ _
  have hh : |∑ z∈R,f z|≤∑ z∈L,2*|f z| := by
    rw [hRT,Finset.sum_union hd,←hLT,←Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro z hz
    rw [show f z+f z=2*f z by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  rw [hS,←hAB,←hER,hE]
  have he : (∑ z∈A,f z)+((∑ z∈E,f z)+(∑ z∈R,f z))-(∑ z∈A,f z)-(∑ z∈E,f z)=(∑ z∈R,f z) := by ring
  rw [he]
  exact hh

#print axioms pratt_label_prime_child_square_boundary_abs
end
end Pratt
