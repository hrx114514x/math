import Suite.PrattResumeDyadicTwoStepSieve

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 6000000

def prattSeedOneClassMultipliers (M d : ℕ) : Finset ℕ :=
  (Finset.Ioc M (2*M)).filter (fun m=>(d*m+1).Prime)

/-- Genuine elementary one-class sieve on the multiplier dyad.
For source q prime hInit holds immediately; for pq it holds below
both genuine child primes. The first-separation large multiplier
branch therefore does not need an assumed full Brun--Titchmarsh. -/
theorem pratt_seed_one_class_multiplier_dyad (M d : ℕ) (t : ℝ)
    (hd : 0<d) (ht : Real.log 2≤t) (htM : 1952*t≤Real.log (M:ℝ))
    (hInit : ∀ p∈cutoffPrimes ⌊Real.exp t⌋₊,p∣d→p=d) :
    ((prattSeedOneClassMultipliers M d).card:ℝ)≤
      (M:ℝ)*Real.exp (4/3)*(8/t)+4*Real.exp (Real.log (M:ℝ)/4) := by
  let Test (x : ℕ) := (d*(M+1+x)+1).Prime
  let S := (Finset.range M).filter Test
  have ht0 : 0<t := (Real.log_pos (by norm_num)).trans_le ht
  have hMlog : 0 < Real.log (M:ℝ) := (show 0<1952*t by positivity).trans_le htM
  have hM0 : (0:ℝ)<M := by
    by_cases hM : M=0
    · subst M
      norm_num at hMlog
    · exact_mod_cast Nat.pos_of_ne_zero hM
  have hCut : ⌊Real.exp t⌋₊≤M := by
    apply Nat.floor_le_of_le
    rw [←Real.exp_log hM0]
    exact Real.exp_le_exp.mpr (by linarith)
  have H := pratt_dyadic_two_step_sieve M d 0 t ht htM hInit Test (by
    intro x hx hT r hr hr4 _;
    obtain ⟨hrI,_⟩ := Finset.mem_filter.mp hr
    have hrM := (Nat.le_of_lt_succ (Finset.mem_range.mp hrI)).trans hCut
    have H := Nat.le_mul_of_pos_left (M+1+x) hd
    have hR : M<d*(M+1+x)+1 := by omega
    rintro (hD|hD)
    · rcases (Nat.dvd_prime hT).mp hD with H'|H' <;> omega
    · have H' : r∣1 := by simpa using hD
      have := Nat.dvd_one.mp H'
      omega)
  rw [←Finset.sum_filter] at H
  simp only [Finset.sum_const,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,Int.cast_one,mul_one,
    if_pos rfl] at H
  change ((S.card:ℕ):ℝ)≤_ at H
  apply le_trans _ H
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun m=>m-(M+1))
  · intro m hm
    obtain ⟨hmI,hmP⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmL,hmU⟩ := Finset.mem_Ioc.mp hmI
    have he : M+1+(m-(M+1))=m := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
    change (d*(M+1+(m-(M+1)))+1).Prime
    rwa [he]
  · intro x hx y hy hE
    change x-(M+1)=y-(M+1) at hE
    have hxL := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1
    have hyL := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1).1
    omega

theorem pratt_seed_one_class_init_prime {d : ℕ} (hd : d.Prime) (t : ℝ) :
    ∀ p∈cutoffPrimes ⌊Real.exp t⌋₊,p∣d→p=d := by
  intro p hp hD
  have hpP := (Finset.mem_filter.mp hp).2
  rcases (Nat.dvd_prime hd).mp hD with H|H
  · exact (hpP.ne_one H).elim
  · exact H

theorem pratt_seed_one_class_init_prime_pair {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (t : ℝ)
    (hQ : ⌊Real.exp t⌋₊<q) (hR : ⌊Real.exp t⌋₊<r) :
    ∀ p∈cutoffPrimes ⌊Real.exp t⌋₊,p∣q*r→p=q*r := by
  intro p hp hD
  obtain ⟨hpI,hpP⟩ := Finset.mem_filter.mp hp
  have hpL := Nat.le_of_lt_succ (Finset.mem_range.mp hpI)
  rcases hpP.dvd_mul.mp hD with H|H
  · have H' := (Nat.dvd_prime hq).mp H
    rcases H' with HP|HP
    · exact (hpP.ne_one HP).elim
    · omega
  · have H' := (Nat.dvd_prime hr).mp H
    rcases H' with HP|HP
    · exact (hpP.ne_one HP).elim
    · omega

#print axioms pratt_seed_one_class_multiplier_dyad
#print axioms pratt_seed_one_class_init_prime_pair
end
end Pratt

