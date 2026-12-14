import Suite.PrattResumeLabelDepthOrderedMarks
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem pratt_label_prime_tuple_weight_bound {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q∈Q,q.Prime) (W : PrattPrimeTuple Q k→ℝ) (M : ℝ) (hM : 0≤M)
    (hW : ∀ f∈prattPrimeTupleDistinct Q k,|W f|≤M) (d : ℕ) :
    |prattPrimeTupleWeighted W d|≤((k:ℝ)^k)*M := by
  let S := (prattPrimeTupleDistinct Q k).filter (fun f=>prattPrimeTupleProduct f=d)
  by_cases H : S.Nonempty
  · obtain ⟨f,hf⟩:=H
    obtain ⟨hf',hdf⟩:=Finset.mem_filter.mp hf
    have hF : d.primeFactors.card=k := hdf ▸ pratt_label_prime_tuple_factor_card hQ f hf'
    let into (g : {f // f∈S}) (i : Fin k) : {q // q∈d.primeFactors} :=
      ⟨(g.val i).val,by
        obtain ⟨hg,hgd⟩:=Finset.mem_filter.mp g.property
        rw [←hgd,pratt_label_prime_tuple_factors hQ _ hg]
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    have hinj : Function.Injective into := by
      intro a b hab
      apply Subtype.ext
      funext i
      apply Subtype.ext
      exact congrArg (fun t : {q // q∈d.primeFactors}=>t.val) (congrFun hab i)
    have hc := Fintype.card_le_of_injective into hinj
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,hF] at hc
    have hC : (S.card:ℝ)≤(k:ℝ)^k := by exact_mod_cast hc
    unfold prattPrimeTupleWeighted
    have h := Finset.sum_le_sum (s:=S) (fun g hg=>hW g (Finset.mem_filter.mp hg).1)
    rw [Finset.sum_const,nsmul_eq_mul] at h
    exact (Finset.abs_sum_le_sum_abs _ _).trans (h.trans (mul_le_mul_of_nonneg_right hC hM))
  · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp H
    unfold prattPrimeTupleWeighted
    change |∑ f∈S,W f|≤_
    rw [he,Finset.sum_empty,abs_zero]
    positivity

theorem pratt_label_prime_tuple_weight_nonzero {Q : Finset ℕ} {k : ℕ}
    (W : PrattPrimeTuple Q k→ℝ) (d : ℕ)
    (h : prattPrimeTupleWeighted W d≠0) :
    ∃ f∈prattPrimeTupleDistinct Q k,prattPrimeTupleProduct f=d ∧ W f≠0 := by
  by_contra! H
  apply h
  unfold prattPrimeTupleWeighted
  exact Finset.sum_eq_zero (fun f hf=>H f (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2)

theorem pratt_label_prime_tuple_weight_divisor_harmonic {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q∈Q,q.Prime) (W : PrattPrimeTuple Q k→ℝ) (D : Finset ℕ)
    (hD : ∀ d∈D,0<d) :
    (∑ d∈D,|prattPrimeTupleWeighted W d|/(d:ℝ))≤
      ∑ f∈prattPrimeTupleDistinct Q k,|W f|/(prattPrimeTupleProduct f:ℝ) := by
  let F := prattPrimeTupleDistinct Q k
  let prod := @prattPrimeTupleProduct Q k
  let E := F.filter (fun f=>prod f∈D)
  have hMap (f) (hf : f∈E) : prod f∈D := (Finset.mem_filter.mp hf).2
  calc
    _ ≤ ∑ d∈D,∑ f∈F.filter (fun f=>prod f=d),|W f|/(d:ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [←Finset.sum_div]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
        (Nat.cast_nonneg _)
    _ = ∑ f∈E,|W f|/(prod f:ℝ) := by
      rw [←Finset.sum_fiberwise_of_maps_to hMap]
      apply Finset.sum_congr rfl
      intro d hd
      have he : F.filter (fun f=>prod f=d)=E.filter (fun f=>prod f=d) := by
        ext f
        simp only [E,Finset.mem_filter]
        exact ⟨fun h=>⟨⟨h.1,h.2.symm ▸hd⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
      rw [he]
      apply Finset.sum_congr rfl
      intro f hf
      rw [(Finset.mem_filter.mp hf).2]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun f _ _=>div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))

#print axioms pratt_label_prime_tuple_weight_bound
#print axioms pratt_label_prime_tuple_weight_divisor_harmonic
end
end Pratt
