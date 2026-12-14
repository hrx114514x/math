import Suite.PrattResumeLabelDepthOrderedMarkTransfer
import Suite.PrattResumeLabelMertensProfile
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1800000

def prattLabelTupleMass {Q : Finset ℕ} {k : ℕ} (u : ℝ) (f : PrattPrimeTuple Q k) (i : Fin k) : ℝ :=
  prattLabelChildMass u (f i).val

def prattLabelTupleSamplingWeight {Q : Finset ℕ} {k : ℕ} (u : ℝ) (f : PrattPrimeTuple Q k) : ℝ :=
  ∏ i,prattLabelTupleMass u f i/
    (1-∑ j∈(Finset.univ : Finset (Fin k)).filter (fun j : Fin k => j < i),prattLabelTupleMass u f j)

def prattLabelTupleCutWeight {Q : Finset ℕ} {k : ℕ} (δ u : ℝ) (W : PrattPrimeTuple Q k→ℝ)
    (f : PrattPrimeTuple Q k) : ℝ :=
  if (∀ i,δ≤prattLabelTupleMass u f i) ∧ (∑ i,prattLabelTupleMass u f i)≤1-δ
  then prattLabelTupleSamplingWeight u f*W f else 0

theorem pratt_label_depth_tuple_sampling_support {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q∈Q,q.Prime) (δ u : ℝ) (hδ : 0<δ) (hu : 0<u) (W : PrattPrimeTuple Q k→ℝ)
    (f : PrattPrimeTuple Q k) (h : prattLabelTupleCutWeight δ u W f≠0) :
    Real.log (prattPrimeTupleProduct f:ℝ)≤(1-δ)*u := by
  have hp : ∀ i : Fin k,0<((f i).val:ℝ) := fun i=>by exact_mod_cast (hQ _ (f i).property).pos
  have ht : (∑ i,prattLabelTupleMass u f i)≤1-δ := by
    unfold prattLabelTupleCutWeight at h
    split_ifs at h with H
    · exact H.2
    · exact (h rfl).elim
  have H : (∑ i,Real.log ((f i).val:ℝ))/u≤1-δ := by
    rw [Finset.sum_div]
    exact ht
  have hLog : Real.log (prattPrimeTupleProduct f:ℝ)=∑ i,Real.log ((f i).val:ℝ) := by
    unfold prattPrimeTupleProduct
    rw [Nat.cast_prod,Real.log_prod _ _ (fun i _=>(hp i).ne')]
  rw [hLog]
  exact (div_le_iff₀ hu).mp H

theorem pratt_label_depth_tuple_sampling_product_bound {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q∈Q,q.Prime) (δ u M : ℝ) (hδ : 0<δ) (hu : 0<u) (hM : 0≤M)
    (W : PrattPrimeTuple Q k→ℝ) (f : PrattPrimeTuple Q k) (hW : |W f|≤M) :
    |prattLabelTupleCutWeight δ u W f|≤(M/δ^k)*(∏ i,prattLabelTupleMass u f i) := by
  have hT (i : Fin k) : 0≤prattLabelTupleMass u f i :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hQ _ (f i).property).one_lt.le)) hu.le
  have hProd : 0≤∏ i,prattLabelTupleMass u f i := Finset.prod_nonneg (fun i _=>hT i)
  unfold prattLabelTupleCutWeight
  split_ifs with H
  · let S (i : Fin k) := (Finset.univ : Finset (Fin k)).filter (fun j : Fin k => j < i)
    let t := prattLabelTupleMass u f
    have hR (i : Fin k) : δ≤1-∑ j∈S i,t j := by
      have sub : (S i)⊆Finset.univ := Finset.subset_univ _
      have h := Finset.sum_le_sum_of_subset_of_nonneg sub
        (f:=t) (fun i _ _=>hT i)
      change (∑ j∈S i,t j)≤∑ j,t j at h
      linarith only [h,H.2]
    have hL : 0≤prattLabelTupleSamplingWeight u f := Finset.prod_nonneg
      (fun i _=>div_nonneg (hT i) (hδ.le.trans (hR i)))
    have hP : prattLabelTupleSamplingWeight u f≤(∏ i,t i)/δ^k := by
      unfold prattLabelTupleSamplingWeight
      refine (Finset.prod_le_prod (fun i _=>div_nonneg (hT i) (hδ.le.trans (hR i)))
        (fun i _=>div_le_div_of_nonneg_left (hT i) hδ (hR i))).trans_eq ?_
      rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [abs_mul,abs_of_nonneg hL]
    exact (mul_le_mul hP hW (abs_nonneg _) (div_nonneg hProd (pow_nonneg hδ.le _))).trans_eq (by ring)
  · rw [abs_zero]
    exact mul_nonneg (div_nonneg hM (pow_nonneg hδ.le _)) hProd

theorem pratt_label_depth_tuple_sampling_bound {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q∈Q,q.Prime) (δ u M : ℝ) (hδ : 0<δ) (hu : 0<u) (hM : 0≤M)
    (W : PrattPrimeTuple Q k→ℝ) (f : PrattPrimeTuple Q k) (hW : |W f|≤M) :
    |prattLabelTupleCutWeight δ u W f|≤M/δ^k := by
  by_cases h : prattLabelTupleCutWeight δ u W f=0
  · rw [h,abs_zero]; positivity
  have hS : (∀ i,δ≤prattLabelTupleMass u f i) ∧ (∑ i,prattLabelTupleMass u f i)≤1-δ := by
    unfold prattLabelTupleCutWeight at h
    split_ifs at h with H
    · exact H
    · exact (h rfl).elim
  have hP : (∏ i,prattLabelTupleMass u f i)≤1 := by
    apply Finset.prod_le_one (fun i _=>hδ.le.trans (hS.1 i))
    intro i hi
    have H := Finset.single_le_sum (f:=prattLabelTupleMass u f) (fun j _=>hδ.le.trans (hS.1 j)) hi
    linarith only [H,hS.2,hδ.le]
  exact (pratt_label_depth_tuple_sampling_product_bound hQ δ u M hδ hu hM W f hW).trans
    ((mul_le_mul_of_nonneg_left hP (by positivity)).trans_eq (mul_one _))

theorem pratt_label_depth_tuple_sampling_harmonic {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q∈Q,q.Prime) (δ u M : ℝ) (hδ : 0<δ) (hu : 0<u) (hM : 0≤M)
    (W : PrattPrimeTuple Q k→ℝ) (hW : ∀ f∈prattPrimeTupleDistinct Q k,|W f|≤M) :
      (∑ f∈prattPrimeTupleDistinct Q k,
         |prattLabelTupleCutWeight δ u W f|/(prattPrimeTupleProduct f:ℝ))≤
      (M/δ^k)*(∑ q∈Q,prattLabelChildMass u q/(q:ℝ))^k := by
  let v (q : {q // q∈Q}) : ℝ := prattLabelChildMass u q.val/(q.val:ℝ)
  have hv (q) : 0≤v q := by
    have hp := hQ _ q.property
    have hL : 0≤Real.log (q.val:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    unfold v prattLabelChildMass
    positivity
  calc
    _ ≤ ∑ f∈prattPrimeTupleDistinct Q k,(M/δ^k)*(∏ i,prattLabelTupleMass u f i)/(prattPrimeTupleProduct f:ℝ) := by
      apply Finset.sum_le_sum
      intro f hf
      exact div_le_div_of_nonneg_right
        (pratt_label_depth_tuple_sampling_product_bound hQ δ u M hδ hu hM W f (hW f hf))
        (Nat.cast_nonneg _)
    _ = (M/δ^k)*(∑ f∈prattPrimeTupleDistinct Q k,∏ i,v (f i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f hf
      unfold prattPrimeTupleProduct v
      rw [Nat.cast_prod,Finset.prod_div_distrib,mul_div_assoc]
      rfl
    _ ≤ (M/δ^k)*(∑ f : PrattPrimeTuple Q k,∏ i,v (f i)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun f _ _=>Finset.prod_nonneg (fun i _=>hv _))) (by positivity)
    _ = _ := by
      rw [←Fintype.sum_pow v k]
      have he : (∑ q : {q : ℕ // q∈Q},v q)=∑ q∈Q,prattLabelChildMass u q/(q:ℝ) :=
        Finset.sum_attach Q (fun q : ℕ=>prattLabelChildMass u q/(q:ℝ))
      rw [he]

#print axioms pratt_label_depth_tuple_sampling_support
#print axioms pratt_label_depth_tuple_sampling_harmonic
end
end Pratt
