import Suite.PrattResumeIteratesSeedChoiceSuccess
import Suite.PrattResumeEulerLateGenuineStripe

namespace Pratt
noncomputable section

private theorem pratt_seed_prime_chain_first_prime {q p j : ℕ}
    (h : PrimeChain q p j) (hp : p.Prime) : q.Prime := by
  cases h with
  | empty => exact hp
  | descend h _ => exact Nat.prime_of_mem_primeFactors h

/-- A genuine chain whose bottom prime is odd gives the actual same
divisor at precisely that time in both iterates. -/
theorem pratt_seed_odd_chain_actual_both {q p j n : ℕ}
    (h : PrimeChain q p j) (hp : p.Prime) (hq : 3≤q)
    (hn : 0<n) (hnp : p∣n) :
    q∣phiAt n j ∧ q∣(groupCarmichael^[j]) n := by
  induction h with
  | empty => exact ⟨hnp,hnp⟩
  | @descend q r p j hqr hTail ih =>
    have rP := pratt_seed_prime_chain_first_prime hTail hp
    obtain ⟨_,hD,hrn⟩:=Nat.mem_primeFactors.mp hqr
    have r3 : 3≤r := by
      have K := Nat.le_of_dvd (Nat.pos_of_ne_zero hrn) hD
      omega
    obtain ⟨hφ,hLam⟩:=ih hp r3 hnp
    have Hφ := Nat.totient_dvd_of_dvd hφ
    rw [Nat.totient_prime rP] at Hφ
    have pos := groupCarmichael_iterate_pos hn j
    have HLam := groupCarmichael_odd_parent_dvd pos
      (Nat.mem_primeFactors.mpr ⟨rP,hLam,pos.ne'⟩) (by omega : r≠2)
    rw [phiAt_step,Function.iterate_succ_apply']
    exact ⟨hD.trans Hφ,hD.trans HLam⟩

/-- Every actual prime in a residue-1 progression of modulus ≥2 is
odd; its entire original modulus installs in both next iterates. -/
theorem pratt_seed_modulus_actual_both (X d k n : ℕ)
    (hD : 2≤d) (hk : 0<k) (hn : 0<n)
    (h : ∃ p∈n.primeFactors,PrattIteratesSeedAt X ⟨d,1,0,k⟩ k p) :
    d∣phiAt n k ∧ d∣(groupCarmichael^[k]) n := by
  obtain ⟨p,hp,i,_,hpC⟩:=h
  let S := prattLiteralProgressionPrimeSet X d
  let r := S.orderEmbOfFin rfl i
  have hpC' : PrimeChain r p (k-1) := hpC
  have rS : r∈S := Finset.orderEmbOfFin_mem S rfl i
  obtain ⟨_,rP,rmod⟩:=Finset.mem_filter.mp rS
  have hDiv : d∣r-1 := by
    have E := Nat.mod_add_div r d
    rw [rmod] at E
    exact ⟨r/d,by omega⟩
  have r3 : 3≤r := by
    have Q := Nat.le_of_dvd (by have := rP.two_le; omega : 0<r-1) hDiv
    omega
  obtain ⟨hφ,hLam⟩:=pratt_seed_odd_chain_actual_both hpC'
    (Nat.prime_of_mem_primeFactors hp) r3 hn (Nat.dvd_of_mem_primeFactors hp)
  have Hφ := Nat.totient_dvd_of_dvd hφ
  rw [Nat.totient_prime rP] at Hφ
  have pos := groupCarmichael_iterate_pos hn (k-1)
  have HLam := groupCarmichael_odd_parent_dvd pos
    (Nat.mem_primeFactors.mpr ⟨rP,hLam,pos.ne'⟩) (by omega : r≠2)
  rw [←show k-1+1=k by omega,phiAt_step,Function.iterate_succ_apply']
  exact ⟨hDiv.trans Hφ,hDiv.trans HLam⟩

/-- In the genuine original good-sample event, all moduli at the
chosen common finite cutoff divide both same-time iterates. -/
theorem pratt_seed_j_one_actual_lcm (P : Finset ℕ) (X B K n k : ℕ) (H : ℕ→Prop)
    (hn : 0<n) (hnP : n∈P) (hk : 2≤k) (hkK : k≤K) (hH : H k)
    (good : n∉prattIteratesSeedFailure P X B K H) :
    prattLcmUpTo B∣phiAt n k ∧ prattLcmUpTo B∣(groupCarmichael^[k]) n := by
  classical
  have E (d : ℕ) (h2 : 2≤d) (hd : d≤B) :
      ∃ p∈n.primeFactors,PrattIteratesSeedAt X ⟨d,1,0,k⟩ k p := by
    by_contra Hbad
    apply good
    apply Finset.mem_filter.mpr
    refine ⟨hnP,⟨d,1,0,k⟩,?_,Hbad⟩
    exact (pratt_iterates_seed_choices_mem _ _ _ _).mpr
      ⟨h2,show 0<(1:ℕ) by decide,by simpa only [mul_one],show 0<(1:ℕ) by decide,hk,hkK,hH⟩
  have both (d : ℕ) (h1 : 1≤d) (hB : d≤B) :
      d∣phiAt n k ∧ d∣(groupCarmichael^[k]) n := by
    by_cases H : 2≤d
    · exact pratt_seed_modulus_actual_both X d k n H (by omega) hn (E d H hB)
    · have eq : d=1 := by omega
      simp [eq]
  exact ⟨(pratt_lcm_up_to_dvd_iff _ _).mpr (fun d d1 db=>(both d d1 db).1),
    (pratt_lcm_up_to_dvd_iff _ _).mpr (fun d d1 db=>(both d d1 db).2)⟩

#print axioms pratt_seed_odd_chain_actual_both
#print axioms pratt_seed_modulus_actual_both
#print axioms pratt_seed_j_one_actual_lcm
end
end Pratt
