import Suite.PrattV40QuantitativeShiftedFiniteRoughMass
import Suite.PrattV40QuantitativeVariableFKLRow

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

theorem source_cutoff_rough_primes (P : Finset ℕ) (T m : ℕ)
    (hCover : ∀ p,p.Prime → p≤T → p∈P) (p : ℕ)
    (hp : p∈(Pratt.prattFKLRoughPart P m).primeFactors) : T<p := by
  classical
  have hp' := Nat.mem_primeFactors.mp hp
  obtain ⟨q,hq,hd⟩ := (hp'.1.prime.dvd_finset_prod_iff _).mp hp'.2.1
  have e := Nat.prime_eq_prime_of_dvd_pow hp'.1
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hd
  subst q
  exact lt_of_not_ge (fun h=> (Finset.mem_filter.mp hq).2 (hCover p hp'.1 h))

theorem source_cutoff_nonsmooth_rough_gt_one (P : Finset ℕ) (T m : ℕ) (hm : 0<m)
    (hExact : ∀ p,p∈P ↔ p.Prime ∧ p≤T)
    (hBad : ∃ p,p.Prime ∧ p∣m ∧ T<p) :
    1 < Pratt.prattFKLRoughPart P m := by
  obtain ⟨p,hp,hd,ht⟩:=hBad
  have hp₀ := Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩
  have hp₁ : p∈m.primeFactors.filter (fun p=>p∉P) :=
    Finset.mem_filter.mpr ⟨hp₀,fun h => (not_le_of_gt ht) ((hExact p).mp h).2⟩
  have he := (hp.factorization_pos_of_dvd hm.ne' hd).ne'
  have hdiv : p∣Pratt.prattFKLRoughPart P m :=
    (dvd_pow_self _ he).trans (Finset.dvd_prod_of_mem _ hp₁)
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Pratt.pratt_fkl_rough_part_pos P m) hdiv)

theorem source_shifted_prime_row_bounds
    (P S : Finset ℕ) (T : ℕ) (hT : 2≤T)
    (hExact : ∀ p,p∈P ↔ p.Prime ∧ p≤T) (hS : ∀ m∈S,2≤m)
    [Fintype (Pratt.PrattFKLState P)]
    (e : ℝ) (he : 0<e) (he1 : e≤1) (b : Pratt.PrattFKLState P) :
    let C := (56/5:ℝ)*Real.exp (-e*Real.log T)/(Real.log T*e)
    (∑ a : Pratt.PrattFKLState P,Pratt.prattFKLMatrix P S (1+e) b a)≤ Real.exp C ∧
    (∑ a : Pratt.PrattFKLState P,
      Pratt.prattFKLMatrix P (S.filter (fun m=>∃ p,p.Prime ∧ p∣m ∧ T<p)) (1+e) b a)≤ Real.exp C-1 := by
  intro C
  have hP : ∀ p∈P,p.Prime := fun p hp=>((hExact p).mp hp).1
  have h₂ : 2∈P := (hExact 2).mpr ⟨Nat.prime_two,hT⟩
  have hCover : ∀ p,p.Prime → p≤T → p∈P := fun p hp ht=>(hExact p).mpr ⟨hp,ht⟩
  have hLp : 0<Real.log T := Real.log_pos (by exact_mod_cast (show 1<T by omega))
  have hCp : 0≤C := by dsimp [C]; positivity
  constructor
  · apply Pratt.source_fkl_variable_row_from_rough P S _ _ hP h₂ (by linarith) (by positivity) hS
    change (∑ m∈S.image (Pratt.prattFKLRoughPart P),(m:ℝ)^(-(1+e))) ≤ Real.exp C
    simp_rw [neg_add]
    exact source_finite_unrestricted_rough_mass T hT _ (fun m hm=>by
      obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hm
      exact ⟨Pratt.pratt_fkl_rough_part_pos P n,fun p hp=>source_cutoff_rough_primes P T n hCover p hp⟩) he he1
  · let S' := S.filter (fun m=>∃ p,p.Prime ∧ p∣m ∧ T<p)
    have hC1 := Real.exp_le_exp.mpr hCp
    rw [Real.exp_zero] at hC1
    apply Pratt.source_fkl_variable_row_from_rough P S' _ _ hP h₂ (by linarith)
      (by linarith) (fun m hm=>hS m (Finset.mem_filter.mp hm).1)
    change (∑ m∈S'.image (Pratt.prattFKLRoughPart P),(m:ℝ)^(-(1+e))) ≤ Real.exp C-1
    simp_rw [neg_add]
    exact source_finite_only_nonsmooth_rough_mass T hT _ (fun m hm=>by
      obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hm
      obtain ⟨hn1,hn2⟩:=Finset.mem_filter.mp hn
      exact ⟨source_cutoff_nonsmooth_rough_gt_one P T n (by linarith [hS n hn1]) hExact hn2,
        fun p hp=>source_cutoff_rough_primes P T n hCover p hp⟩) he he1

#print axioms source_shifted_prime_row_bounds
end
end QuantitativePratt
