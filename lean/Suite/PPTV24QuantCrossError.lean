import Suite.PPTV24QuantLocalGroupAlignment
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section

theorem quantitative_no_square_product_error (a b c d : ℂ) (M E : ℝ)
    (M0 : 0≤M) (E0 : 0≤E) (ha : ‖c‖≤M) (hb : ‖b‖≤M)
    (e1 : ‖a-c‖≤E) (e2 : ‖b-d‖≤E) :
    ‖a*star b-c*star d‖≤2*M*E := by
  rw [show a*star b-c*star d=(a-c)*star b+c*star (b-d) by rw [star_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_star]
  calc
    _ ≤ E*M+M*E := add_le_add (mul_le_mul e1 hb (norm_nonneg _) E0)
      (mul_le_mul ha e2 (norm_nonneg _) M0)
    _ = _ := by ring

theorem quantitative_disjoint_cross_factor {I J K L : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] (a : I→K→ℂ) (b : J→L→ℂ) :
    (∑ p : (I×J)×(K×L),a p.1.1 p.2.1*star (b p.1.2 p.2.2)) =
      (∑ i,∑ k,a i k)*star (∑ j,∑ l,b j l) := by
  let e : (I×J)×(K×L) ≃ (I×K)×(J×L) := Equiv.prodProdProdComm I J K L
  let F (p : (I×K)×(J×L)) := a p.1.1 p.1.2*star (b p.2.1 p.2.2)
  change (∑ p,F (e p))=_
  rw [Equiv.sum_comp e F]
  change (∑ p : (I×K)×(J×L),F p)=_
  simp only [Fintype.sum_prod_type,F,star_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]

theorem quantitative_cross_error {I J K L : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (A B : ((I×J)×(K×L))→ℂ) (a : I→K→ℂ) (b : J→L→ℂ) (M E : ℝ)
    (M0 : 0≤M) (E0 : 0≤E)
    (ha : ∀ p : (I×J)×(K×L),‖a p.1.1 p.2.1‖≤M) (hb : ∀ p,‖B p‖≤M)
    (e1 : ∀ p,‖A p-a p.1.1 p.2.1‖≤E) (e2 : ∀ p,‖B p-b p.1.2 p.2.2‖≤E) :
    ‖(∑ p,A p*star (B p))-(∑ i,∑ k,a i k)*star (∑ j,∑ l,b j l)‖≤
      (Fintype.card ((I×J)×(K×L)):ℝ)*(2*M*E) := by
  rw [←quantitative_disjoint_cross_factor,←Finset.sum_sub_distrib]
  exact slot_norm_sum_cap _ _ (fun p=>quantitative_no_square_product_error _ _ _ _ _
    _ M0 E0 (ha p) (hb p) (e1 p) (e2 p))

#print axioms quantitative_no_square_product_error
#print axioms quantitative_cross_error
end
end LeanSuite.PPTSlot
