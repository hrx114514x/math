import Suite.PrattResumeLabelMarkedProductWeights

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2100000

theorem pratt_excluded_band_invariant {ι : Type*} [Fintype ι]
    (B : ι→Finset ℕ) (hP : ∀ i p,p∈B i→p.Prime) (m a r : ℕ)
    (ha : a∈prattMarkedBandProducts B) (haD : a∣m)
    (hr : r.Prime) (hrB : ∀ i,r∉B i) :
    (r∣m/a) ↔ r∣m := by
  constructor
  · intro HD
    rw [←Nat.div_mul_cancel haD]
    exact dvd_mul_of_dvd_left HD _
  · intro HD
    obtain ⟨w,_,hw⟩:=Finset.mem_image.mp ha
    change (∏ i,(w i).val)=a at hw
    have HC : r.Coprime a := by
      rw [←hw]
      apply Nat.Coprime.prod_right
      intro i hi
      apply (Nat.coprime_primes hr (hP i _ (w i).property)).mpr
      intro E
      exact hrB i (by rw [E]; exact (w i).property)
    apply HC.dvd_of_dvd_mul_right
    rw [Nat.div_mul_cancel haD]
    exact HD

theorem pratt_marked_exclusion_transfer {ι : Type*} [Fintype ι]
    (B : ι→Finset ℕ) (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (E : Finset ℕ) (hE : ∀ r∈E,r.Prime ∧ ∀ i,r∉B i)
    (m : ℕ) (hA : ∀ i,((B i).filter (fun p=>p∣m)).Nonempty) :
    let S := (prattMarkedBandProducts B).filter (fun a=>a∣m)
    let ρ (v : ℕ) := if ∀ r∈E,¬r∣v then prattMarkedBandWeight B v else 0
    let Q : ℝ := if ∀ r ∈ E, ¬r∣m then 1 else 0
    ((∑ a∈S,ρ (m/a))≤Q) ∧
    ((∀ i p,p∈B i→¬p^2∣m) → (∑ a∈S,ρ (m/a))=Q) := by
  classical
  dsimp only
  let S := (prattMarkedBandProducts B).filter (fun a=>a∣m)
  have hSame (a : ℕ) (ha : a∈S) : (∀ r∈E,¬r∣m/a) ↔ ∀ r∈E,¬r∣m := by
    obtain ⟨haB,haD⟩:=Finset.mem_filter.mp ha
    constructor <;> intro H r hr
    · exact (not_congr (pratt_excluded_band_invariant B hP m a r haB haD (hE r hr).1 (hE r hr).2)).mp (H r hr)
    · exact (not_congr (pratt_excluded_band_invariant B hP m a r haB haD (hE r hr).1 (hE r hr).2)).mpr (H r hr)
  by_cases HE : ∀ r∈E,¬r∣m
  · rw [if_pos HE]
    have H : (∑ a∈S,if ∀ r∈E,¬r∣m/a then prattMarkedBandWeight B (m/a) else 0)=
        ∑ a∈S,prattMarkedBandWeight B (m/a) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [if_pos ((hSame a ha).mpr HE)]
    rw [H]
    exact ⟨pratt_marked_product_weight_upper B hP hB m hA,
      fun hSq=>pratt_marked_product_weight_exact B hP hB m hA hSq⟩
  · rw [if_neg HE]
    have H : (∑ a∈S,if ∀ r∈E,¬r∣m/a then prattMarkedBandWeight B (m/a) else 0)=0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [if_neg (fun h=>HE ((hSame a ha).mp h))]
    rw [H]
    exact ⟨le_rfl,fun _=>rfl⟩

#print axioms pratt_marked_exclusion_transfer
end
end Pratt
