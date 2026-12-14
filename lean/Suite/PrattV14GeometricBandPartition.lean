import Suite.PrattV14SieveConstantUniform

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

theorem prime_mass_geometricBand_all (S : Finset ℕ) (A : ℝ)
    (hS : ∀ p∈S,p.Prime ∧ A<(p:ℝ) ∧ (p:ℝ)≤A^2) (hA0 : 0≤A) :
    (∑ p∈S,(p:ℝ)⁻¹) ≤ 6 := by
  by_cases hA : 2≤A
  · exact prime_mass_geometricBand S A hA hS
  · have hAA : A^2 < (4:ℝ) := by
      have HH := mul_pos (show 0<2-A by linarith) (show 0<2+A by linarith)
      nlinarith
    have hsub : S⊆Finset.range 4 := by
      intro p hp
      apply Finset.mem_range.mpr
      exact_mod_cast ((hS p hp).2.2.trans_lt hAA)
    have hcard : S.card≤4 := (Finset.card_le_card hsub).trans (Finset.card_range _).le
    calc
      _ ≤ ∑ _p∈S,(1:ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [← one_div,div_le_iff₀ (by exact_mod_cast (hS p hp).1.pos),one_mul]
        exact_mod_cast (hS p hp).1.one_lt.le
      _ = (S.card:ℝ) := by simp
      _ ≤ 6 := by exact_mod_cast (hcard.trans (by decide : 4≤6))

def actualGeometricBand (A : ℕ→ℝ) (J N : ℕ) (i : Fin J) : Finset ℕ :=
  (cutoffPrimes N).filter (fun p=>A (i.val+1)<p ∧ (p:ℝ)≤A i.val)

theorem actualGeometricBand_prime (A : ℕ→ℝ) (J N : ℕ) (i : Fin J)
    (p : ℕ) (hp : p∈actualGeometricBand A J N i) : p.Prime :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2

theorem actualGeometricBand_disjoint (A : ℕ→ℝ) (J N : ℕ) (hA : Antitone A) :
    ∀ i j : Fin J,i≠j→Disjoint (actualGeometricBand A J N i) (actualGeometricBand A J N j) := by
  intro i j hne
  apply Finset.disjoint_left.mpr
  intro p hi hj
  have H1 := (Finset.mem_filter.mp hi).2
  have H2 := (Finset.mem_filter.mp hj).2
  have H : i.val≠j.val := fun h=>hne (Fin.ext h)
  rcases lt_or_gt_of_ne H with h | h
  · exact (not_lt_of_ge (H2.2.trans (hA (by omega)))) H1.1
  · exact (not_lt_of_ge (H1.2.trans (hA (by omega)))) H2.1

theorem actualGeometricBand_cover (A : ℕ→ℝ) (J N : ℕ)
    (hTop : (N:ℝ)≤A 0) (hEnd : A J<2) :
    bandUnion (actualGeometricBand A J N) = cutoffPrimes N := by
  classical
  ext p
  rw [bandUnion,Finset.mem_biUnion]
  constructor
  · rintro ⟨i,_,hi⟩
    exact (Finset.mem_filter.mp hi).1
  · intro hp
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2
    have hpN : p≤N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    have H : ∃ k : ℕ,A k<(p:ℝ) := ⟨J,hEnd.trans_le (by exact_mod_cast hpP.two_le)⟩
    let k := Nat.find H
    have hK : k≤J := Nat.find_min' H (hEnd.trans_le (by exact_mod_cast hpP.two_le))
    have hPos : 0<k := by
      apply Nat.pos_of_ne_zero
      intro H0
      have ht : A k<(p:ℝ) := Nat.find_spec H
      rw [H0] at ht
      exact (not_lt_of_ge ((show (p:ℝ)≤N by exact_mod_cast hpN).trans hTop)) ht
    let i : Fin J := ⟨k-1,by omega⟩
    refine ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hp,?_⟩⟩
    have he : i.val+1=k := by dsimp [i]; omega
    refine ⟨by rw [he]; exact Nat.find_spec H,?_⟩
    exact le_of_not_gt (Nat.find_min H (by dsimp [i]; omega))

/-- Unconditional c₁ bound for an actual geometric partition: all
    denominator-density analytic inputs here are proved elementarily. -/
theorem actualGeometricBand_constant_upper (A : ℕ→ℝ) (J C N : ℕ) (hN : 0<N)
    (hTop : (N:ℝ)≤A 0) (hEnd : A J<2) (hA : Antitone A) (hp : ∀ i,0≤A i)
    (hSq : ∀ i<J,A i=(A (i+1))^2) :
    ‖sieveConductorCoefficient (B:=actualGeometricBand A J N) (K:=fun i=>C+i.val) 1‖ ≤
      (Real.log ((N+1:ℕ):ℝ))⁻¹ * Real.exp ((4/3:ℝ)*Real.exp 24/(4:ℝ)^C) := by
  apply sieveConductorCoefficient_one_uniform J C N hN _ (actualGeometricBand_prime A J N)
    (actualGeometricBand_disjoint A J N hA) (actualGeometricBand_cover A J N hTop hEnd)
  intro i
  apply prime_mass_geometricBand_all _ (A (i.val+1)) _ (hp _)
  intro p hp'
  obtain ⟨_,hL,hR⟩ := Finset.mem_filter.mp hp'
  rw [hSq _ i.isLt] at hR
  exact ⟨actualGeometricBand_prime A J N i p hp',hL,hR⟩

#print axioms actualGeometricBand_cover
#print axioms actualGeometricBand_constant_upper
end
end Pratt
