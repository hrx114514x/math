import Suite.Pratt
import Suite.PrattResumeLabelMarkedSelectors

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000

/-- Exact arithmetic underpinning the marked-bands identity, before the
    external cofactor estimate: the product of selected present prime
    factors divides the cofactor, and every unselected prime of each
    band remains present after division. -/
theorem pratt_marked_prime_product {ι : Type*} [Fintype ι]
    (B : ι→Finset ℕ) (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j)) (m : ℕ)
    (w : ∀ i : ι,{p // p∈(B i).filter (fun p=>p∣m)}) :
    let a := ∏ i,(w i).val
    a∣m ∧ ∀ i, ((B i).filter (fun p=>p∣m)).erase (w i).val ⊆
      (B i).filter (fun p=>p∣m/a) := by
  classical
  let f (i : ι) := (w i).val
  have hf (i : ι) := Finset.mem_filter.mp (w i).property
  have hDiff (i j : ι) (hij : i≠j) : f i≠f j := by
    intro E
    change (w i).val=(w j).val at E
    exact (Finset.disjoint_left.mp (hB i j hij)) (hf i).1 (by rw [E]; exact (hf j).1)
  have H (I : Finset ι) : (∏ i∈I,f i)∣m := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi IH =>
      rw [Finset.prod_insert hi]
      have HC : (f i).Coprime (∏ j∈I,f j) := Nat.Coprime.prod_right (fun j hj=>
        (Nat.coprime_primes (hP i _ (hf i).1) (hP j _ (hf j).1)).mpr
          (hDiff i j (fun H=>hi (H ▸ hj))))
      exact HC.mul_dvd_of_dvd_of_dvd (hf i).2 IH
  let a := ∏ i,f i
  have ha : a∣m := H Finset.univ
  refine ⟨ha,?_⟩
  intro i p hp
  have hpi := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)
  have hneq (j : ι) : p≠f j := by
    by_cases E : i=j
    · subst j
      exact Finset.ne_of_mem_erase hp
    · intro H
      exact (Finset.disjoint_left.mp (hB i j E)) hpi.1 (by rw [H]; exact (hf j).1)
  have HC : p.Coprime a := Nat.Coprime.prod_right (fun j _=>
    (Nat.coprime_primes (hP i p hpi.1) (hP j _ (hf j).1)).mpr (hneq j))
  refine Finset.mem_filter.mpr ⟨hpi.1,HC.dvd_of_dvd_mul_right ?_⟩
  rw [Nat.div_mul_cancel ha]
  exact hpi.2

theorem pratt_marked_squarefree_residual {ι : Type*} [Fintype ι]
    (B : ι→Finset ℕ) (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j)) (m : ℕ)
    (w : ∀ i : ι,{p // p∈(B i).filter (fun p=>p∣m)})
    (hSq : ∀ i,¬((w i).val)^2∣m) :
    let a := ∏ i,(w i).val
    ∀ i, ((B i).filter (fun p=>p∣m)).erase (w i).val =
      (B i).filter (fun p=>p∣m/a) := by
  classical
  obtain ⟨ha,H⟩:=pratt_marked_prime_product B hP hB m w
  dsimp only
  let a := ∏ i,(w i).val
  intro i
  apply Finset.Subset.antisymm (H i)
  intro p hp
  obtain ⟨hpB,hpD⟩:=Finset.mem_filter.mp hp
  have hP' : p∣m := by
    rw [←Nat.div_mul_cancel ha]
    exact dvd_mul_of_dvd_left hpD _
  refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨hpB,hP'⟩⟩
  intro E
  subst p
  apply hSq i
  have hDiv : (w i).val∣a := Finset.dvd_prod_of_mem (fun j=>(w j).val) (Finset.mem_univ i)
  rw [pow_two]
  exact (Nat.mul_dvd_mul hpD hDiv).trans (dvd_of_eq (Nat.div_mul_cancel ha))

theorem pratt_marked_prime_transfer_upper {ι : Type*} [Fintype ι]
    (B : ι→Finset ℕ) (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j)) (m : ℕ)
    (hA : ∀ i,((B i).filter (fun p=>p∣m)).Nonempty) :
    (∑ w : (∀ i : ι,{p // p∈(B i).filter (fun p=>p∣m)}),
      ∏ i : ι, 1/((1+((B i).filter (fun p=>p∣m/(∏ j,(w j).val))).card:ℕ):ℝ))≤1 := by
  classical
  apply pratt_marked_selector_upper _ hA
  intro w i
  have H := Finset.card_le_card ((pratt_marked_prime_product B hP hB m w).2 i)
  have hw := (w i).property
  rw [Finset.card_erase_of_mem hw] at H
  have HP := Finset.card_pos.mpr (hA i)
  omega

theorem pratt_marked_prime_transfer_exact {ι : Type*} [Fintype ι]
    (B : ι→Finset ℕ) (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j)) (m : ℕ)
    (hA : ∀ i,((B i).filter (fun p=>p∣m)).Nonempty)
    (hSq : ∀ i p,p∈B i→¬p^2∣m) :
    (∑ w : (∀ i : ι,{p // p∈(B i).filter (fun p=>p∣m)}),
      ∏ i : ι, 1/((1+((B i).filter (fun p=>p∣m/(∏ j,(w j).val))).card:ℕ):ℝ))=1 := by
  classical
  calc
    _ = ∑ _ : (∀ i : ι,{p // p∈(B i).filter (fun p=>p∣m)}),
        ∏ i : ι, 1/(((B i).filter (fun p=>p∣m)).card:ℝ) := by
      apply Finset.sum_congr rfl
      intro w hw
      apply Finset.prod_congr rfl
      intro i hi
      have H := pratt_marked_squarefree_residual B hP hB m w
        (fun i=>hSq i _ (Finset.mem_filter.mp (w i).property).1) i
      rw [←H,Finset.card_erase_of_mem (w i).property]
      have HH := Finset.card_pos.mpr (hA i)
      rw [show 1+(((B i).filter (fun p=>p∣m)).card-1)=((B i).filter (fun p=>p∣m)).card by omega]
    _ = _ := pratt_marked_selector_partition _ hA

#print axioms pratt_marked_prime_transfer_exact
#print axioms pratt_marked_prime_product
#print axioms pratt_marked_squarefree_residual
#print axioms pratt_marked_prime_transfer_upper
end
end Pratt
