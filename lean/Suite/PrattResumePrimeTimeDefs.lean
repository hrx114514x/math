import Suite.PrattResumeEarlyOmega
import Suite.PrattResumeLateQueueAllTimes

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem pratt_phiAt_le_sub (n : ℕ) (hn : 0<n) (k : ℕ) :
    phiAt n k≤max 1 (n-k) := by
  induction k with
  | zero => simp [phiAt]
  | succ k ih =>
    rw [phiAt_step]
    have hp := phiAt_pos hn k
    by_cases h : phiAt n k=1
    · rw [h,Nat.totient_one]
      exact le_max_left _ _
    · have hlt := Nat.totient_lt (phiAt n k) (by omega)
      omega

theorem pratt_phiAt_one_of_le (n : ℕ) (hn : 0<n) (k : ℕ) (hk : n≤k) :
    phiAt n k=1 := by
  have h := pratt_phiAt_le_sub n hn k
  have hp := phiAt_pos hn k
  omega

theorem pratt_lambdaAt_one_of_le (n : ℕ) (hn : 0<n) (k : ℕ) (hk : n≤k) :
    (groupCarmichael^[k]) n=1 := by
  have h := pratt_groupCarmichael_iterate_dvd_totient hn k
  change (groupCarmichael^[k]) n∣phiAt n k at h
  rw [pratt_phiAt_one_of_le n hn k hk,Nat.dvd_one] at h
  exact h

/-- Every true appearance of a prime, with no hit returned for a
composite or never-present label. The chosen cutoff is justified for
both actual dynamics, not supplied as a premise by the user. -/
def prattPrimeTimes (f : ℕ→ℕ) (n q : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun k=>q∈((f^[k]) n).primeFactors)

def prattFirstLast? (f : ℕ→ℕ) (n q : ℕ) : Option (ℕ×ℕ) :=
  if h : (prattPrimeTimes f n q).Nonempty then
    some ((prattPrimeTimes f n q).min' h,(prattPrimeTimes f n q).max' h)
  else none

def prattEulerFirstLast? (n q : ℕ) : Option (ℕ×ℕ) := prattFirstLast? Nat.totient n q

def prattCarmichaelFirstLast? (n q : ℕ) : Option (ℕ×ℕ) := prattFirstLast? groupCarmichael n q

theorem pratt_euler_prime_times_mem (n q k : ℕ) (hn : 0<n) :
    k∈prattPrimeTimes Nat.totient n q ↔ phiActive n k q := by
  simp only [prattPrimeTimes,Finset.mem_filter,Finset.mem_range]
  change (k<n ∧ phiActive n k q)↔phiActive n k q
  exact and_iff_right_of_imp (fun h=>by
    by_contra! hh
    unfold phiActive at h
    rw [pratt_phiAt_one_of_le n hn k hh] at h
    simpa using h)

theorem pratt_carmichael_prime_times_mem (n q k : ℕ) (hn : 0<n) :
    k∈prattPrimeTimes groupCarmichael n q ↔ q∈((groupCarmichael^[k]) n).primeFactors := by
  simp only [prattPrimeTimes,Finset.mem_filter,Finset.mem_range]
  exact and_iff_right_of_imp (fun h=>by
    by_contra! hh
    rw [pratt_lambdaAt_one_of_le n hn k hh] at h
    simpa using h)

theorem pratt_carmichael_prime_times_subset (n q : ℕ) (hn : 0<n) :
    prattPrimeTimes groupCarmichael n q⊆prattPrimeTimes Nat.totient n q := by
  intro k hk
  have H := (pratt_carmichael_prime_times_mem n q k hn).mp hk
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp H
  apply (pratt_euler_prime_times_mem n q k hn).mpr
  exact Nat.mem_primeFactors.mpr
    ⟨hp,hd.trans (pratt_groupCarmichael_iterate_dvd_totient hn k),(phiAt_pos hn k).ne'⟩

theorem pratt_first_last_some_iff (f : ℕ→ℕ) (n q a b : ℕ) :
    prattFirstLast? f n q=some (a,b) ↔
      a∈prattPrimeTimes f n q ∧ b∈prattPrimeTimes f n q ∧
      ∀ k∈prattPrimeTimes f n q,a≤k ∧ k≤b := by
  unfold prattFirstLast?
  split_ifs with H
  · constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := (Prod.mk.inj_iff.mp (Option.some.inj h)).symm
      exact ⟨Finset.min'_mem _ H,Finset.max'_mem _ H,fun k hk=>⟨Finset.min'_le _ _ hk,Finset.le_max' _ _ hk⟩⟩
    · rintro ⟨ha,hb,h⟩
      have he : (prattPrimeTimes f n q).min' H=a :=
        le_antisymm (Finset.min'_le _ _ ha) (h _ (Finset.min'_mem _ H)).1
      have he' : (prattPrimeTimes f n q).max' H=b :=
        le_antisymm (h _ (Finset.max'_mem _ H)).2 (Finset.le_max' _ _ hb)
      rw [he,he']
  · constructor
    · simp
    · rintro ⟨ha,_,_⟩
      exact (H ⟨a,ha⟩).elim

theorem pratt_euler_first_last_none_iff (n q : ℕ) (hn : 0<n) :
    prattEulerFirstLast? n q=none ↔ ∀ k, ¬phiActive n k q := by
  unfold prattEulerFirstLast? prattFirstLast?
  split_ifs with h
  · obtain ⟨k,hk⟩ := h
    simp only [Option.some_ne_none,false_iff]
    exact fun H=>H k ((pratt_euler_prime_times_mem n q k hn).mp hk)
  · simp only [true_iff]
    exact fun k hk=>h ⟨k,(pratt_euler_prime_times_mem n q k hn).mpr hk⟩

theorem pratt_euler_first_last_spec (n q a b : ℕ) (hn : 0<n) :
    prattEulerFirstLast? n q=some (a,b) ↔ phiActive n a q ∧ phiActive n b q ∧
      ∀ k,phiActive n k q → a≤k ∧ k≤b := by
  unfold prattEulerFirstLast?
  rw [pratt_first_last_some_iff]
  simp_rw [pratt_euler_prime_times_mem n q _ hn]

theorem pratt_carmichael_first_last_spec (n q a b : ℕ) (hn : 0<n) :
    prattCarmichaelFirstLast? n q=some (a,b) ↔
      q∈((groupCarmichael^[a]) n).primeFactors ∧
      q∈((groupCarmichael^[b]) n).primeFactors ∧
      ∀ k,q∈((groupCarmichael^[k]) n).primeFactors → a≤k ∧ k≤b := by
  unfold prattCarmichaelFirstLast?
  rw [pratt_first_last_some_iff]
  simp_rw [pratt_carmichael_prime_times_mem n q _ hn]

theorem pratt_carmichael_first_last_within_euler (n q a b c d : ℕ) (hn : 0<n)
    (hφ : prattEulerFirstLast? n q=some (a,b)) (hlam : prattCarmichaelFirstLast? n q=some (c,d)) :
    a≤c ∧ d≤b := by
  have E := (pratt_first_last_some_iff Nat.totient n q a b).mp hφ
  have L := (pratt_first_last_some_iff groupCarmichael n q c d).mp hlam
  exact ⟨(E.2.2 c (pratt_carmichael_prime_times_subset n q hn L.1)).1,
    (E.2.2 d (pratt_carmichael_prime_times_subset n q hn L.2.1)).2⟩

#print axioms pratt_euler_first_last_spec
#print axioms pratt_carmichael_first_last_within_euler
end
end Pratt
