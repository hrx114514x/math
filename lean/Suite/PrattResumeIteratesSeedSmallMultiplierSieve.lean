import Suite.PrattResumeDyadicTwoStepSieve

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 6500000

def prattSeedTwoClassPrimes (M h : ℕ) : Finset ℕ :=
  (Finset.Ioc M (2*M)).filter (fun q=>q.Prime ∧ (h*q+1).Prime)

/-- Exact arithmetic of the singular m/φ(m) multiplier when the
first-separation coefficient also contains one prime p. -/
theorem pratt_seed_prime_multiplier_totient_ratio (m p : ℕ) (hm : 0<m) (hp : p.Prime) :
    ((m*p:ℕ):ℝ)/((m*p).totient:ℝ) ≤ 2*((m:ℝ)/(m.totient:ℝ)) := by
  have hmφ : (0:ℝ)<m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ)<p := zero_lt_one.trans hp1
  by_cases hd : p∣m
  · rw [mul_comm m p,Nat.totient_mul_of_prime_of_dvd hp hd,Nat.cast_mul,Nat.cast_mul]
    have hEq : (p:ℝ)*(m:ℝ)/((p:ℝ)*(m.totient:ℝ))=(m:ℝ)/(m.totient:ℝ) := by
      field_simp [hp0.ne',hmφ.ne']
      ring
    rw [hEq]
    have H : 0≤(m:ℝ)/(m.totient:ℝ) := by positivity
    linarith only [H]
  · rw [mul_comm m p,Nat.totient_mul_of_prime_of_not_dvd hp hd,Nat.cast_mul,Nat.cast_mul,
        Nat.cast_sub hp.one_lt.le,Nat.cast_one]
    have hpp : (2:ℝ)≤p := by exact_mod_cast hp.two_le
    have hR : (p:ℝ)/((p:ℝ)-1)≤2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hEq : (p:ℝ)*(m:ℝ)/(((p:ℝ)-1)*(m.totient:ℝ))=
        ((p:ℝ)/((p:ℝ)-1))*((m:ℝ)/(m.totient:ℝ)) := by
      field_simp [show (p:ℝ)-1≠0 by linarith,hmφ.ne']
    rw [hEq]
    exact mul_le_mul_of_nonneg_right hR (by positivity)

/-- Actual companion small-m two-class sieve row q and mpq+1.
Instantiates the already verified Selberg sieve with the true pair
of forms and coefficient m*p, including the dyad endpoint and finite
error. No use of P or external postulate. -/
theorem pratt_seed_small_multiplier_two_class_dyad (M m p : ℕ) (t : ℝ)
    (hm : 0<m) (hp : p.Prime) (ht : Real.log 2≤t)
    (htM : 1952*t≤Real.log (M:ℝ)) :
    ((prattSeedTwoClassPrimes M (m*p)).card:ℝ) ≤
      1+(M:ℝ)*Real.exp (4/3)*(8/t)^2*(2*((m:ℝ)/(m.totient:ℝ)))+
      4*Real.exp (Real.log (M:ℝ)/4) := by
  let h := m*p
  let Test (x : ℕ) := (M+2+x).Prime ∧ (h*(M+2+x)+1).Prime
  let S := (Finset.range M).filter Test
  have ht0 : 0<t := (Real.log_pos (by norm_num)).trans_le ht
  have hM0 : 0 < Real.log (M:ℝ) := (show 0<1952*t by positivity).trans_le htM
  have hM0' : (0:ℝ)<M := by
    by_cases hM : M=0
    · subst M
      norm_num at hM0
    · exact_mod_cast Nat.pos_of_ne_zero hM
  have hCut : ⌊Real.exp t⌋₊≤M := by
    apply Nat.floor_le_of_le
    rw [←Real.exp_log hM0']
    exact Real.exp_le_exp.mpr (by linarith)
  have hpos : 0<h := Nat.mul_pos hm hp.pos
  have hAvoid : ∀ x<M, Test x → ∀ r∈cutoffPrimes ⌊Real.exp t⌋₊,
      4≤r → ¬r∣1 →
        ¬(r∣1*(M+1+x)+1 ∨ r∣h*(1*(M+1+x)+1)+1) := by
    intro x hx hT r hr hr4 _
    obtain ⟨hrI,hrP⟩ := Finset.mem_filter.mp hr
    have hR := (Nat.le_of_lt_succ (Finset.mem_range.mp hrI)).trans hCut
    have hQ : M< M+2+x := by omega
    have hHQ : M<h*(M+2+x)+1 := by
      have H := Nat.le_mul_of_pos_left (M+2+x) hpos
      omega
    have hE : 1*(M+1+x)+1=M+2+x := by omega
    rw [hE]
    rintro (H|H)
    · rcases (Nat.dvd_prime hT.1).mp H with H1|H2 <;> omega
    · rcases (Nat.dvd_prime hT.2).mp H with H1|H2 <;> omega
  have H := pratt_dyadic_two_step_sieve M 1 h t ht htM (by
    intro q hq hd
    exact Nat.dvd_one.mp hd) Test hAvoid
  rw [←Finset.sum_filter] at H
  simp only [Finset.sum_const,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,Int.cast_one,mul_one,
    if_neg (Nat.ne_of_gt hpos)] at H
  change ((S.card:ℕ):ℝ)≤_ at H
  have hFig : ((prattSeedTwoClassPrimes M h).card:ℝ)≤1+(S.card:ℝ) := by
    let F := prattSeedTwoClassPrimes M h
    have hSub : (F.erase (M+1)).card≤S.card := by
      apply Finset.card_le_card_of_injOn (fun q=>q-(M+2))
      · intro q hq
        obtain ⟨hqne,hqF⟩ := Finset.mem_erase.mp hq
        obtain ⟨hqI,hqP,hHQ⟩ := Finset.mem_filter.mp hqF
        obtain ⟨hqL,hqU⟩ := Finset.mem_Ioc.mp hqI
        have hL : M+2≤q := by omega
        have hE : M+2+(q-(M+2))=q := by omega
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_range.mpr (by omega),?_⟩
        change (M+2+(q-(M+2))).Prime ∧ (h*(M+2+(q-(M+2)))+1).Prime
        rw [hE]
        exact ⟨hqP,hHQ⟩
      · intro q hq r hr H'
        change q-(M+2)=r-(M+2) at H'
        obtain ⟨hqne,hqF⟩ := Finset.mem_erase.mp hq
        obtain ⟨hrne,hrF⟩ := Finset.mem_erase.mp hr
        have hQ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqF).1).1
        have hR := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hrF).1).1
        omega
    have H' : F.card≤1+S.card := by
      by_cases hF : M+1∈F
      · have H := Finset.card_erase_add_one hF
        omega
      · rw [Finset.erase_eq_of_not_mem hF] at hSub
        omega
    exact_mod_cast H'
  have hRatio := pratt_seed_prime_multiplier_totient_ratio m p hm hp
  change (h:ℝ)/(h.totient:ℝ)≤_ at hRatio
  have HS := mul_le_mul_of_nonneg_left hRatio
    (show 0≤(M:ℝ)*Real.exp (4/3)*(8/t)^2 by positivity)
  exact hFig.trans (by linarith only [H,HS])

#print axioms pratt_seed_small_multiplier_two_class_dyad
end
end Pratt

