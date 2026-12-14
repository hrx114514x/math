import Suite.PrattResumeLabelDepthOrderedSamplingWeight
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem pratt_label_depth_sampling_totient_mass_bound {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q∈Q,q.Prime) (δ u M : ℝ) (hδ : 0<δ) (hu : 0<u) (hM : 0≤M)
    (W : PrattPrimeTuple Q k→ℝ) (hW : ∀ f∈prattPrimeTupleDistinct Q k,|W f|≤M) :
    |∑ f∈prattPrimeTupleDistinct Q k,
      prattLabelTupleCutWeight δ u W f/((∏ i,((f i).val-1:ℕ):ℕ):ℝ)|≤
      ((2:ℝ)^k)*(M/δ^k)*(∑ q∈Q,prattLabelChildMass u q/(q:ℝ))^k := by
  let S := prattPrimeTupleDistinct Q k
  let P := @prattPrimeTupleProduct Q k
  let w := prattLabelTupleCutWeight δ u W
  have hH := pratt_label_depth_tuple_sampling_harmonic hQ δ u M hδ hu hM W hW
  have h (f : PrattPrimeTuple Q k) :
      |w f/((∏ i,((f i).val-1:ℕ):ℕ):ℝ)|≤(2:ℝ)^k*(|w f|/(P f:ℝ)) := by
    have h₁ (i : Fin k) : 0<((f i).val-1:ℕ) := by have H:=(hQ _ (f i).property).two_le; omega
    have h₂ (i : Fin k) : (f i).val≤2*((f i).val-1) := by have H:=(hQ _ (f i).property).two_le; omega
    have hP : 0<(P f:ℝ) := by exact_mod_cast pratt_label_prime_tuple_product_positive hQ f
    have hR : 0<((∏ i,((f i).val-1:ℕ):ℕ):ℝ) :=
      by exact_mod_cast Finset.prod_pos (fun i _=>h₁ i)
    have hA : (P f:ℝ)≤2^k*((∏ i,((f i).val-1:ℕ):ℕ):ℝ) := by
      unfold P prattPrimeTupleProduct
      simp only [Nat.cast_prod]
      refine (Finset.prod_le_prod (g:=fun i=>(2:ℝ)*(((f i).val-1:ℕ):ℝ)) (fun _ _=>Nat.cast_nonneg _) (fun i _=>?_)).trans_eq ?_
      · have H : ((f i).val:ℝ)≤((2*((f i).val-1):ℕ):ℝ) := by exact_mod_cast h₂ i
        push_cast at H
        exact H
      · rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [abs_div,abs_of_pos hR,←mul_div_assoc]
    apply (div_le_div_iff₀ hR hP).mpr
    exact (mul_le_mul_of_nonneg_left hA (abs_nonneg _)).trans_eq (by ring)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun f _=>h f)).trans ?_)
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hH (by positivity)).trans_eq (by ring)

theorem pratt_label_depth_sampling_actual_root_bound {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q∈Q,q.Prime) (p : ℕ) (hp : p.Prime) (δ u M : ℝ) (hδ : 0<δ)
    (hu : 0<u) (hM : 0≤M) (hUp : Real.log (p:ℝ)≤u) (W : PrattPrimeTuple Q k→ℝ)
    (hW : ∀ f∈prattPrimeTupleDistinct Q k,|W f|≤M) :
    |∑ f∈(prattPrimeTupleDistinct Q k).filter (fun f=>∀ i,(f i).val∈children p),
      prattLabelTupleCutWeight δ u W f|≤M/δ^k := by
  let S := (prattPrimeTupleDistinct Q k).filter (fun f=>∀ i,(f i).val∈children p)
  let J := Q.filter (fun q=>q∈children p)
  let t (q : {q // q∈J}) := prattLabelChildMass u q.val
  let w := prattLabelTupleCutWeight δ u W
  let lift (f : {f // f∈S}) (i : Fin k) : {q // q∈J} := ⟨(f.val i).val,
    Finset.mem_filter.mpr ⟨(f.val i).property,(Finset.mem_filter.mp f.property).2 i⟩⟩
  have hInj : Function.Injective lift := by
    intro a b hab
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrArg (fun q : {q // q∈J}=>q.val) (congrFun hab i)
  have hN (q : {q // q∈J}) : 0≤t q :=
    ((pratt_label_depth_actual_child_subprobability p hp u hu hUp).1 q.val
      (Finset.mem_filter.mp q.property).2).le
  have hSum : (∑ q : {q // q∈J},t q)≤1 := by
    have he := Finset.sum_attach J (prattLabelChildMass u)
    change (∑ q∈J.attach,prattLabelChildMass u q.val)≤1
    rw [he]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq=>(Finset.mem_filter.mp hq).2)
      (fun q hq _=>((pratt_label_depth_actual_child_subprobability p hp u hu hUp).1 q hq).le)).trans ?_
    exact (pratt_label_depth_actual_child_subprobability p hp u hu hUp).2
  have H : (∑ f∈S,∏ i,prattLabelTupleMass u f i)≤1 := by
    have he :
        (∑ f∈S,∏ i,prattLabelTupleMass u f i)=∑ g : {f // f∈S},∏ i,t (lift g i) :=
      (Finset.sum_attach S (fun f=>∏ i,prattLabelTupleMass u f i)).symm
    rw [he]
    have hPic : (∑ g : {f // f∈S},∏ i,t (lift g i))=
        ∑ g∈Finset.univ.image lift,∏ i,t (g i) := by
      rw [Finset.sum_image (fun a _ b _ h=>hInj h)]
    rw [hPic]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun g _ _=>Finset.prod_nonneg (fun i _=>hN _))).trans ?_
    rw [←Fintype.sum_pow t k]
    exact pow_le_one₀ (Finset.sum_nonneg (fun _ _=>hN _)) hSum
  have hB : (∑ f∈S,|w f|)≤∑ f∈S,(M/δ^k)*(∏ i,prattLabelTupleMass u f i) :=
    Finset.sum_le_sum (fun f hf=>pratt_label_depth_tuple_sampling_product_bound hQ δ u M hδ hu hM W f
      (hW f (Finset.mem_filter.mp hf).1))
  refine ((Finset.abs_sum_le_sum_abs w S).trans hB).trans ?_
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (mul_one _)

theorem pratt_label_depth_sampling_model_uniform (k : ℕ) (δ M u : ℝ) (hδ : 0<δ) (hM : 0≤M)
    (hu : 1≤u) (W : PrattPrimeTuple (prattLabelExpPrimeCut u) k→ℝ)
    (hW : ∀ f,|W f|≤M) :
    |∑ f∈prattPrimeTupleDistinct (prattLabelExpPrimeCut u) k,
      prattLabelTupleCutWeight δ u W f/((∏ i,((f i).val-1:ℕ):ℕ):ℝ)|≤
      (2:ℝ)^k*(M/δ^k)*(1+prattLabelMertensError)^k := by
  let Q := prattLabelExpPrimeCut u
  have hu₀ : 0<u := by linarith
  have hQ (q : ℕ) (hq : q∈Q) : q.Prime := (Finset.mem_filter.mp hq).2
  have hMert : (∑ q∈Q,prattLabelChildMass u q/(q:ℝ))≤1+prattLabelMertensError := by
    have H := (abs_le.mp (pratt_label_mertens_real_profile u hu)).2
    change (∑ q∈Q,Real.log (q:ℝ)/(q:ℝ))-u≤prattLabelMertensError at H
    have he : (∑ q∈Q,prattLabelChildMass u q/(q:ℝ))=(∑ q∈Q,Real.log (q:ℝ)/(q:ℝ))/u := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro q hq
      unfold prattLabelChildMass
      ring
    rw [he]
    apply (div_le_iff₀ hu₀).mpr
    nlinarith only [H,mul_nonneg pratt_label_mertens_error_nonneg (show 0≤u-1 by linarith)]
  have hMert₀ : 0≤(∑ q∈Q,prattLabelChildMass u q/(q:ℝ)) := by
    apply Finset.sum_nonneg
    intro q hq
    have hL : 0≤Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (hQ q hq).one_lt.le)
    unfold prattLabelChildMass
    positivity
  exact (pratt_label_depth_sampling_totient_mass_bound hQ δ u M hδ hu₀ hM W
    (fun f _=>hW f)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hMert₀ hMert k) (by positivity))

#print axioms pratt_label_depth_sampling_totient_mass_bound
#print axioms pratt_label_depth_sampling_actual_root_bound
end
end Pratt
