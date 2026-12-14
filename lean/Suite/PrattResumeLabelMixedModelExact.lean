import Suite.PrattResumeLabelGenericBilinearDyad
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000

def prattLabelPrimePairCut (N : ℕ) : Finset (ℕ×ℕ) :=
  let P := (Finset.Icc 1 N).filter Nat.Prime
  (P×ˢP).filter (fun z=>z.1≠z.2 ∧ z.1*z.2≤N)

theorem pratt_label_triangular_exact_reindex (Y : ℕ→ℝ) (N : ℕ) :
    prattLabelTriangularOffDiag Y N =
      ∑ z∈prattLabelPrimePairCut N,
        Y z.1/((z.1:ℝ)-1)*(Y z.2/((z.2:ℝ)-1)) := by
  unfold prattLabelTriangularOffDiag prattLabelPrimePairCut
  dsimp only
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let f (q : ℕ) := Y q/((q:ℝ)-1)
  change (∑ q∈P,f q*(∑ r∈((Finset.Icc 1 (N/q)).filter Nat.Prime).erase q,f r))=
    ∑ z∈(P×ˢP).filter (fun z=>z.1≠z.2 ∧ z.1*z.2≤N),f z.1*f z.2
  conv_rhs => rw [Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro q hq
  let R := P.filter (fun r : ℕ=>q≠r ∧ q*r≤N)
  have hqP := (Finset.mem_filter.mp hq).2
  have hEq : ((Finset.Icc 1 (N/q)).filter Nat.Prime).erase q=R := by
    ext r
    simp only [R,P,Finset.mem_erase,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨hne,⟨hr₀,hrU⟩,hrP⟩
      have hmr := (Nat.le_div_iff_mul_le hqP.pos).mp hrU
      exact ⟨⟨⟨hr₀,hrU.trans (Nat.div_le_self N q)⟩,hrP⟩,hne.symm,by rwa [mul_comm]⟩
    · rintro ⟨⟨⟨hr₀,hrU⟩,hrP⟩,hne,hmr⟩
      exact ⟨hne.symm,⟨hr₀,(Nat.le_div_iff_mul_le hqP.pos).mpr (by rwa [mul_comm])⟩,hrP⟩
  rw [hEq,Finset.mul_sum]
  unfold R
  rw [Finset.sum_filter]

theorem pratt_label_bilinear_model_exact (X : ℕ) (Y Z : ℕ→ℝ) :
    let N := prattLabelInteriorNatCut X
    prattLabelBilinearDyadModel X Y Z =
      prattLabelPrimeChildModel N (fun q=>Y q*Z q)+
       ∑ z∈prattLabelPrimePairCut N,Y z.1/((z.1:ℝ)-1)*(Z z.2/((z.2:ℝ)-1)) := by
  dsimp only
  let N := prattLabelInteriorNatCut X
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let V := prattLabelPrimePairCut N
  let f (q : ℕ) := Y q/((q:ℝ)-1)
  let g (q : ℕ) := Z q/((q:ℝ)-1)
  have hSwap : (∑ z∈V,g z.1*f z.2)=∑ z∈V,f z.1*g z.2 := by
    apply Finset.sum_bij (fun z _=>z.swap)
    · intro z hz
      obtain ⟨hS,hne,hprod⟩:=Finset.mem_filter.mp hz
      obtain ⟨h₁,h₂⟩:=Finset.mem_product.mp hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂,h₁⟩,hne.symm,by simpa [Nat.mul_comm] using hprod⟩
    · intro a _ b _ h
      exact Prod.swap_injective h
    · intro z hz
      obtain ⟨hS,hne,hprod⟩:=Finset.mem_filter.mp hz
      obtain ⟨h₁,h₂⟩:=Finset.mem_product.mp hS
      exact ⟨z.swap,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂,h₁⟩,hne.symm,
        by simpa [Nat.mul_comm] using hprod⟩,Prod.swap_swap _⟩
    · intro z hz
      exact mul_comm _ _
  unfold prattLabelBilinearDyadModel prattLabelQuadraticDyadModel
  rw [pratt_label_triangular_exact_reindex,pratt_label_triangular_exact_reindex]
  let Dp := prattLabelPrimeChildModel N (fun q=>(Y q+Z q)^2)
  let Dm := prattLabelPrimeChildModel N (fun q=>(Y q-Z q)^2)
  let Tp := ∑ z∈V,((Y z.1+Z z.1)/((z.1:ℝ)-1))*((Y z.2+Z z.2)/((z.2:ℝ)-1))
  let Tm := ∑ z∈V,((Y z.1-Z z.1)/((z.1:ℝ)-1))*((Y z.2-Z z.2)/((z.2:ℝ)-1))
  change (Dp+Tp-(Dm+Tm))/4=prattLabelPrimeChildModel N (fun q=>Y q*Z q)+∑ z∈V,f z.1*g z.2
  have hD : (Dp-Dm)/4=prattLabelPrimeChildModel N (fun q=>Y q*Z q) := by
    unfold Dp Dm prattLabelPrimeChildModel
    rw [←Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  have hO : (Tp-Tm)/4=∑ z∈V,f z.1*g z.2 := by
    have hT : Tp-Tm=∑ z∈V,(2*(f z.1*g z.2)+2*(g z.1*f z.2)) := by
      unfold Tp Tm
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      unfold f g
      ring
    rw [hT,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hSwap]
    ring
  rw [show (Dp+Tp-(Dm+Tm))/4=(Dp-Dm)/4+(Tp-Tm)/4 by ring,hD,hO]

#print axioms pratt_label_triangular_exact_reindex
#print axioms pratt_label_bilinear_model_exact
end
end Pratt
