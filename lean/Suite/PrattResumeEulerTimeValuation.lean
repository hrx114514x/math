import Suite.PrattResumePrimeTimeDefs

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def prattPhiProduct (n : ℕ) : ℕ := ∏ k∈Finset.range n,phiAt n k

def prattEulerLife (n q : ℕ) : ℕ := (prattPrimeTimes Nat.totient n q).card

def prattEulerV (n q k : ℕ) : ℕ := (phiAt n k).factorization q

theorem pratt_euler_active_iff_val_pos (n q k : ℕ) :
    phiActive n k q ↔ 0<prattEulerV n q k := by
  unfold phiActive prattEulerV
  rw [←Nat.support_factorization,Finsupp.mem_support_iff]
  omega

theorem pratt_euler_val_at_offset (n q k t : ℕ) (hn : 0<n) :
    prattEulerV n q k-t≤prattEulerV n q (t+k) := by
  unfold prattEulerV phiAt
  rw [Function.iterate_add_apply]
  exact iterate_valuation_lower (phiAt_pos hn k) t q

theorem pratt_phiProduct_factorization (n q : ℕ) (hn : 0<n) :
    (prattPhiProduct n).factorization q=∑ k∈Finset.range n,prattEulerV n q k := by
  unfold prattPhiProduct prattEulerV
  rw [Nat.factorization_prod (fun k _=>(phiAt_pos hn k).ne'),Finsupp.finset_sum_apply]

/-- A surviving valuation plus all copies of this label consumed
before the time cannot exceed the total lifetime. This is the exact
deterministic queue accounting needed for the source squared upper bound. -/
theorem pratt_euler_valuation_plus_past_le_life (n q k : ℕ) (hn : 0<n) (hk : k≤n) :
    prattEulerV n q k + (∑ i∈Finset.range k, if phiActive n i q then 1 else 0) ≤
      prattEulerLife n q := by
  let A (i : ℕ) : ℕ := if phiActive n i q then 1 else 0
  let S (k : ℕ) := prattEulerV n q k + ∑ i∈Finset.range k,A i
  have hMono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro i
    have hNext : prattEulerV n q i-1≤prattEulerV n q (i+1) := by
      simpa only [Nat.add_comm 1 i] using pratt_euler_val_at_offset n q i 1 hn
    have hOne : prattEulerV n q i≤prattEulerV n q (i+1)+A i := by
      unfold A
      split_ifs with h
      · omega
      · have H : ¬0<prattEulerV n q i := fun H=>h ((pratt_euler_active_iff_val_pos n q i).mpr H)
        omega
    unfold S
    rw [Finset.sum_range_succ]
    omega
  have hN : prattEulerV n q n=0 := by
    unfold prattEulerV
    rw [pratt_phiAt_one_of_le n hn n le_rfl,Nat.factorization_one]
    rfl
  change S k≤_
  apply (hMono hk).trans_eq
  unfold S
  rw [hN,zero_add]
  unfold prattEulerLife prattPrimeTimes
  rw [Finset.card_filter]
  rfl

theorem pratt_euler_valuation_le_life (n q k : ℕ) (hn : 0<n) :
    prattEulerV n q k≤prattEulerLife n q := by
  by_cases hk : k≤n
  · exact (Nat.le_add_right _ _).trans (pratt_euler_valuation_plus_past_le_life n q k hn hk)
  · unfold prattEulerV
    rw [pratt_phiAt_one_of_le n hn k (by omega),Nat.factorization_one]
    exact Nat.zero_le _

theorem pratt_phiProduct_factorization_upper (n q : ℕ) (hn : 0<n) :
    (prattPhiProduct n).factorization q≤(prattEulerLife n q)^2 := by
  rw [pratt_phiProduct_factorization n q hn]
  have hRestr :
      ∑ k∈Finset.range n,prattEulerV n q k =
      ∑ k∈prattPrimeTimes Nat.totient n q,prattEulerV n q k := by
    unfold prattPrimeTimes
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs with h
    · rfl
    · have H : ¬0<prattEulerV n q k :=
        fun H=>h ((pratt_euler_active_iff_val_pos n q k).mpr H)
      omega
  rw [hRestr]
  calc
    _ ≤ ∑ _k∈prattPrimeTimes Nat.totient n q,prattEulerLife n q :=
      Finset.sum_le_sum (fun k _=>pratt_euler_valuation_le_life n q k hn)
    _ = _ := by simp [prattEulerLife,pow_two]

/-- In the lower direction, a seed valuation V pays the actual full
triangular mass V+(V-1)+...+1 into the product. -/
theorem pratt_phiProduct_factorization_lower_triangle (n q k : ℕ) (hn : 0<n) :
    let V := prattEulerV n q k
    ∑ t∈Finset.range V,(V-t)≤(prattPhiProduct n).factorization q := by
  let V := prattEulerV n q k
  rw [pratt_phiProduct_factorization n q hn]
  let S := (Finset.range V).image (fun t=>t+k)
  have hS : S⊆Finset.range n := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
    have hP : 0<prattEulerV n q (t+k) := (Nat.sub_pos_of_lt (Finset.mem_range.mp ht)).trans_le
      (pratt_euler_val_at_offset n q k t hn)
    exact (Finset.mem_filter.mp ((pratt_euler_prime_times_mem n q (t+k) hn).mpr
      ((pratt_euler_active_iff_val_pos n q (t+k)).mpr hP))).1
  calc
    _ ≤ ∑ t∈Finset.range V,prattEulerV n q (t+k) :=
      Finset.sum_le_sum (fun t _=>pratt_euler_val_at_offset n q k t hn)
    _ = ∑ j∈S,prattEulerV n q j := by
      unfold S
      rw [Finset.sum_image (fun _ _ _ _ h=>Nat.add_right_cancel h)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _=>Nat.zero_le _)

#print axioms pratt_euler_valuation_plus_past_le_life
#print axioms pratt_phiProduct_factorization_upper
#print axioms pratt_phiProduct_factorization_lower_triangle
end
end Pratt
