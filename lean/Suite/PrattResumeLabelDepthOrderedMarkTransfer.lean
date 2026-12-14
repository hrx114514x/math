import Suite.PrattResumeLabelDepthOrderedMarkBudget
import Suite.PrattResumeLabelCardMarkedDivisorLaw
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1700000

theorem pratt_label_prime_tuple_totient {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q∈Q,q.Prime) (f : PrattPrimeTuple Q k) (hf : f∈prattPrimeTupleDistinct Q k) :
    (prattPrimeTupleProduct f).totient=∏ i,((f i).val-1) := by
  have he : prattPrimeTupleProduct f=∏ q∈(prattPrimeTupleProduct f).primeFactors,q := by
    rw [pratt_label_prime_tuple_factors hQ f hf,Finset.prod_image]
    · rfl
    · exact fun a _ b _ h=>(Finset.mem_filter.mp hf).2 (Subtype.ext h)
  rw [Nat.totient_eq_div_primeFactors_mul,←he,Nat.div_self (pratt_label_prime_tuple_product_positive hQ f),
    one_mul,pratt_label_prime_tuple_factors hQ f hf,Finset.prod_image]
  exact fun a _ b _ h=>(Finset.mem_filter.mp hf).2 (Subtype.ext h)

theorem pratt_label_prime_tuple_model_exact {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q∈Q,q.Prime) (W : PrattPrimeTuple Q k→ℝ) (D : Finset ℕ)
    (hD : ∀ f∈prattPrimeTupleDistinct Q k,W f≠0→prattPrimeTupleProduct f∈D) :
    (∑ d∈D,prattPrimeTupleWeighted W d/(d.totient:ℝ))=
      ∑ f∈prattPrimeTupleDistinct Q k,W f/((∏ i,((f i).val-1:ℕ):ℕ):ℝ) := by
  let F := prattPrimeTupleDistinct Q k
  let E := F.filter (fun f=>prattPrimeTupleProduct f∈D)
  have hMap (f) (hf : f∈E) : prattPrimeTupleProduct f∈D := (Finset.mem_filter.mp hf).2
  calc
    _ = ∑ f∈E,W f/((prattPrimeTupleProduct f).totient:ℝ) := by
      rw [←Finset.sum_fiberwise_of_maps_to hMap]
      apply Finset.sum_congr rfl
      intro d hd
      unfold prattPrimeTupleWeighted
      rw [Finset.sum_div]
      have hEq : F.filter (fun f=>prattPrimeTupleProduct f=d)=
          E.filter (fun f=>prattPrimeTupleProduct f=d) := by
        ext f
        simp only [E,Finset.mem_filter]
        exact ⟨fun h=>⟨⟨h.1,h.2.symm ▸hd⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
      rw [hEq]
      apply Finset.sum_congr rfl
      intro f hf
      rw [(Finset.mem_filter.mp hf).2]
    _ = ∑ f∈F,W f/((prattPrimeTupleProduct f).totient:ℝ) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro f hf hf'
      rw [show W f=0 by by_contra hh; exact hf' (Finset.mem_filter.mpr ⟨hf,hD f hf hh⟩),zero_div]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [pratt_label_prime_tuple_totient hQ f hf]

/-- Arbitrary finite marked ordered tuples on a true prime dyad. The tuple
weight may be signed and need not factor into its coordinates. -/
theorem pratt_labels_depth_ordered_marked_dyad (H : PrattLabelsExternalH)
    (k : ℕ) (a A M δ : ℝ) (ha : 0<a) (ha' : a<1/2) (hA : 0<A) (hM : 0≤M) (hδ : 0<δ) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ (Q : Finset ℕ) (W : PrattPrimeTuple Q k→ℝ), (∀ q∈Q,q.Prime) →
      (∀ f∈prattPrimeTupleDistinct Q k,|W f|≤M) →
      (∀ f∈prattPrimeTupleDistinct Q k,W f≠0 →
        (prattPrimeTupleProduct f:ℝ)≤(X:ℝ)*Real.exp (-Real.sqrt U) ∧
          δ*U≤Real.log ((X:ℝ)/(prattPrimeTupleProduct f:ℝ))) →
      |(∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,
          ∑ f∈(prattPrimeTupleDistinct Q k).filter (fun f=>∀ i,(f i).val∈children p),W f)-
        ((X:ℝ)/U)*(∑ f∈prattPrimeTupleDistinct Q k,W f/((∏ i,((f i).val-1:ℕ):ℕ):ℝ))|≤
        K*((X:ℝ)*U^(-A)+((X:ℝ)*U^(-a)/(δ*U))*
          (∑ f∈prattPrimeTupleDistinct Q k,|W f|/(prattPrimeTupleProduct f:ℝ))) := by
  obtain ⟨K,hK,HK⟩ := pratt_label_marked_divisor_law_card k H a A ha ha' hA
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hB : ∀ᶠ X : ℕ in atTop, ((k:ℝ)^k)*M≤(Real.log (X:ℝ))^3 := by
    have HT := (tendsto_pow_atTop (n:=3) (by norm_num)).comp hLog
    exact HT.eventually (eventually_ge_atTop _)
  refine ⟨K,hK,?_⟩
  filter_upwards [HK,hB,hLog.eventually (eventually_gt_atTop (0:ℝ))] with X HKu hBu hU
  dsimp only
  intro Q W hQ hW hS
  let D := prattLabelValidDivisorsCard k X
  let w := prattPrimeTupleWeighted W
  let U := Real.log (X:ℝ)
  have hW' (d : ℕ) : |w d|≤U^3 := (pratt_label_prime_tuple_weight_bound hQ W M hM hW d).trans hBu
  have hDT (f) (hf : f∈prattPrimeTupleDistinct Q k) (hf₀ : W f≠0) :
      prattPrimeTupleProduct f∈D := by
    obtain ⟨hC,hL⟩:=hS f hf hf₀
    have hp := pratt_label_prime_tuple_product_positive hQ f
    have hL' : (prattPrimeTupleProduct f:ℝ)≤(X:ℝ) := by
      have hExp := Real.exp_le_exp.mpr (neg_nonpos.mpr (Real.sqrt_nonneg U))
      rw [Real.exp_zero] at hExp
      exact hC.trans ((mul_le_mul_of_nonneg_left hExp (Nat.cast_nonneg X)).trans_eq (mul_one _))
    have hL'' : prattPrimeTupleProduct f≤X := by exact_mod_cast hL'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp,by omega⟩,
      (pratt_label_prime_tuple_factor_card hQ f hf).le,hC⟩
  have hW₀ (d : ℕ) (hd : d∉D) : w d=0 := by
    by_contra h
    obtain ⟨f,hf,rfl,hf₀⟩:=pratt_label_prime_tuple_weight_nonzero W d h
    exact hd (hDT f hf hf₀)
  have h := HKu w hW' hW₀
  have hM' := pratt_label_prime_tuple_model_exact hQ W D hDT
  rw [hM'] at h
  have he : (∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,∑ d∈(p-1).divisors,w d)=
      ∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,
        ∑ f∈(prattPrimeTupleDistinct Q k).filter (fun f=>∀ i,(f i).val∈children p),W f := by
    apply Finset.sum_congr rfl
    intro p hp
    exact pratt_label_prime_tuple_weight_exact hQ W p (Finset.mem_filter.mp hp).2
  rw [he] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hK.le)
  rw [show ((X:ℝ)*U^(-a)/(δ*U))*
      (∑ f∈prattPrimeTupleDistinct Q k,|W f|/(prattPrimeTupleProduct f:ℝ))=
      ((X:ℝ)*U^(-a))*((1/(δ*U))*
        (∑ f∈prattPrimeTupleDistinct Q k,|W f|/(prattPrimeTupleProduct f:ℝ))) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0≤(X:ℝ)*U^(-a))
  have hD0 (d : ℕ) (hd : d∈D) : 0<d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hH := pratt_label_prime_tuple_weight_divisor_harmonic hQ W D hD0
  calc
    _ ≤ (1/(δ*U))*(∑ d∈D,|w d|/(d:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d hd
      by_cases hd' : w d=0
      · simp [hd']
      · obtain ⟨f,hf,hfd,hfw⟩:=pratt_label_prime_tuple_weight_nonzero W d hd'
        have hs : δ*U≤Real.log ((X:ℝ)/d) := hfd ▸ (hS f hf hfw).2
        rw [show |w d|/((d:ℝ)*Real.log ((X:ℝ)/d))=
          (|w d|/(d:ℝ))/Real.log ((X:ℝ)/d) by rw [div_div]]
        refine (div_le_div_of_nonneg_left (by positivity) (mul_pos hδ hU) hs).trans_eq ?_
        simp only [U,Function.comp_apply]
        ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hH (by positivity)).trans_eq (by ring)

#print axioms pratt_label_prime_tuple_totient
#print axioms pratt_labels_depth_ordered_marked_dyad
end
end Pratt
