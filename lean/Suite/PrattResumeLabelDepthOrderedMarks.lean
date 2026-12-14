import Suite.PrattResumeLabelDepthMarkedRootRecursion
import Mathlib.Data.Nat.Squarefree
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1700000

abbrev PrattPrimeTuple (Q : Finset ℕ) (k : ℕ) := Fin k→{q : ℕ // q∈Q}

def prattPrimeTupleProduct {Q : Finset ℕ} {k : ℕ} (f : PrattPrimeTuple Q k) : ℕ :=
  ∏ i,(f i).val

def prattPrimeTupleDistinct (Q : Finset ℕ) (k : ℕ) : Finset (PrattPrimeTuple Q k) :=
  Finset.univ.filter (fun f=>Function.Injective f)

def prattPrimeTupleWeighted {Q : Finset ℕ} {k : ℕ}
    (W : PrattPrimeTuple Q k→ℝ) (d : ℕ) : ℝ :=
  ∑ f∈(prattPrimeTupleDistinct Q k).filter (fun f=>prattPrimeTupleProduct f=d),W f

theorem pratt_label_prime_tuple_factors {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q∈Q,q.Prime) (f : PrattPrimeTuple Q k) (hf : f∈prattPrimeTupleDistinct Q k) :
    (prattPrimeTupleProduct f).primeFactors=(Finset.univ.image fun i=> (f i).val) := by
  let v (i : Fin k) := (f i).val
  have hi : Function.Injective v := fun a b h=>(Finset.mem_filter.mp hf).2 (Subtype.ext h)
  have hP : ∀ p∈(Finset.univ.image v),p.Prime := by
    intro p hp
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hp
    exact hQ _ (f i).property
  rw [←Nat.primeFactors_prod hP]
  unfold prattPrimeTupleProduct
  rw [Finset.prod_image (fun a _ b _ h=>hi h)]

theorem pratt_label_prime_tuple_product_positive {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q∈Q,q.Prime) (f : PrattPrimeTuple Q k) : 0<prattPrimeTupleProduct f := by
  exact Finset.prod_pos (fun i _=>(hQ _ (f i).property).pos)

theorem pratt_label_prime_tuple_factor_card {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q∈Q,q.Prime) (f : PrattPrimeTuple Q k) (hf : f∈prattPrimeTupleDistinct Q k) :
    (prattPrimeTupleProduct f).primeFactors.card=k := by
  rw [pratt_label_prime_tuple_factors hQ f hf,Finset.card_image_of_injective]
  · exact Fintype.card_fin k
  · intro a b h
    exact (Finset.mem_filter.mp hf).2 (Subtype.ext h)

theorem pratt_label_prime_tuple_dvd_iff_children {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q∈Q,q.Prime) (f : PrattPrimeTuple Q k) (hf : f∈prattPrimeTupleDistinct Q k)
    (p : ℕ) (hp : p.Prime) :
    prattPrimeTupleProduct f∣p-1 ↔ ∀ i,(f i).val∈children p := by
  have hp' : p-1≠0 := by have h:=hp.two_le; omega
  constructor
  · intro hd i
    refine Nat.mem_primeFactors.mpr ⟨hQ _ (f i).property,?_,hp'⟩
    exact (Finset.dvd_prod_of_mem (fun i=>(f i).val) (Finset.mem_univ i)).trans hd
  · intro h
    have hE : prattPrimeTupleProduct f=∏ q∈(prattPrimeTupleProduct f).primeFactors,q := by
      rw [pratt_label_prime_tuple_factors hQ f hf,Finset.prod_image]
      · rfl
      · exact fun a _ b _ h=>(Finset.mem_filter.mp hf).2 (Subtype.ext h)
    have hS : (prattPrimeTupleProduct f).primeFactors⊆children p := by
      rw [pratt_label_prime_tuple_factors hQ f hf]
      intro q hq
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
      exact h i
    rw [hE]
    exact (Finset.prod_dvd_prod_of_subset _ _ id hS).trans (Nat.prod_primeFactors_dvd (p-1))

theorem pratt_label_prime_tuple_weight_support {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q∈Q,q.Prime) (W : PrattPrimeTuple Q k→ℝ) (d : ℕ)
    (h : prattPrimeTupleWeighted W d≠0) :
    0<d ∧ d.primeFactors.card=k := by
  have hS : ((prattPrimeTupleDistinct Q k).filter (fun f=>prattPrimeTupleProduct f=d)).Nonempty := by
    by_contra H
    have he := Finset.not_nonempty_iff_eq_empty.mp H
    exact h (by unfold prattPrimeTupleWeighted; rw [he,Finset.sum_empty])
  obtain ⟨f,hf⟩:=hS
  obtain ⟨hf',rfl⟩:=Finset.mem_filter.mp hf
  exact ⟨pratt_label_prime_tuple_product_positive hQ f,pratt_label_prime_tuple_factor_card hQ f hf'⟩

theorem pratt_label_prime_tuple_weight_exact {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q∈Q,q.Prime) (W : PrattPrimeTuple Q k→ℝ) (p : ℕ) (hp : p.Prime) :
    (∑ d∈(p-1).divisors,prattPrimeTupleWeighted W d)=
      ∑ f∈(prattPrimeTupleDistinct Q k).filter (fun f=>∀ i,(f i).val∈children p),W f := by
  let A := (prattPrimeTupleDistinct Q k).filter (fun f=>∀ i,(f i).val∈children p)
  have hp' : p-1≠0 := by have h:=hp.two_le; omega
  have hMap (f) (hf : f∈A) : prattPrimeTupleProduct f∈(p-1).divisors := by
    have H := Finset.mem_filter.mp hf
    exact Nat.mem_divisors.mpr ⟨(pratt_label_prime_tuple_dvd_iff_children hQ f H.1 p hp).mpr H.2,hp'⟩
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  apply Finset.sum_congr rfl
  intro d hd
  unfold prattPrimeTupleWeighted
  congr 1
  ext f
  simp only [A,Finset.mem_filter]
  constructor
  · intro H
    refine ⟨⟨H.1,?_⟩,H.2⟩
    apply (pratt_label_prime_tuple_dvd_iff_children hQ f H.1 p hp).mp
    rw [H.2]
    exact (Nat.mem_divisors.mp hd).1
  · intro H
    exact ⟨H.1.1,H.2⟩

#print axioms pratt_label_prime_tuple_factor_card
#print axioms pratt_label_prime_tuple_weight_exact
end
end Pratt
