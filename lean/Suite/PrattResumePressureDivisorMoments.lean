import Suite.PrattResumePressureDivisorCounting

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def prattDivisorHits (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p∈P, if p∣n then 1 else 0

theorem pratt_indicator_multiples_sum (M d : ℕ) (hd : 0<d) :
    (∑ n∈Finset.Icc 1 M, if d∣n then (1:ℝ) else 0)=((M/d:ℕ):ℝ) := by
  rw [←Finset.sum_filter]
  simp [pratt_card_positive_multiples_eq M d hd]

theorem pratt_first_divisor_moment (M : ℕ) (P : Finset ℕ) (hp : ∀ p∈P,0<p) :
    (∑ n∈Finset.Icc 1 M,prattDivisorHits P n) =
      ∑ p∈P,((M/p:ℕ):ℝ) := by
  unfold prattDivisorHits
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun p hP=>pratt_indicator_multiples_sum M p (hp p hP))

theorem pratt_second_divisor_moment (M : ℕ) (P : Finset ℕ) (hp : ∀ p∈P,0<p) :
    (∑ n∈Finset.Icc 1 M,(prattDivisorHits P n)^2) =
      ∑ p∈P,∑ q∈P,((M/Nat.lcm p q:ℕ):ℝ) := by
  classical
  unfold prattDivisorHits
  simp_rw [pow_two,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hP
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hQ
  have hh : 0<Nat.lcm p q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hp p hP).ne' (hp q hQ).ne')
  rw [←pratt_indicator_multiples_sum M _ hh]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Nat.lcm_dvd_iff]
  split_ifs <;> simp_all

theorem pratt_divisor_hit_support (M : ℕ) (P : Finset ℕ) :
    ((Finset.Icc 1 M).filter (fun n=>prattDivisorHits P n≠0))=
      P.biUnion (fun p=>(Finset.Icc 1 M).filter (fun n=>p∣n)) := by
  classical
  ext n
  constructor
  · intro h
    obtain ⟨hn,hf⟩:=Finset.mem_filter.mp h
    by_contra! h
    apply hf
    unfold prattDivisorHits
    apply Finset.sum_eq_zero
    intro p hp
    have H : ¬p∣n := fun hD=>h (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hn,hD⟩⟩)
    simp [H]
  · intro h
    obtain ⟨p,hp,hN⟩:=Finset.mem_biUnion.mp h
    obtain ⟨hn,hD⟩:=Finset.mem_filter.mp hN
    refine Finset.mem_filter.mpr ⟨hn,?_⟩
    have H : 1≤prattDivisorHits P n := by
      have H := Finset.single_le_sum (f:=fun q : ℕ=>if q∣n then (1:ℝ) else 0)
        (fun q hq=>by change 0≤(if q∣n then (1:ℝ) else 0); split_ifs <;> norm_num) hp
      simpa [prattDivisorHits,hD] using H
    linarith

#print axioms pratt_first_divisor_moment
#print axioms pratt_second_divisor_moment
#print axioms pratt_divisor_hit_support
end
end Pratt
