import Suite.PrattV14PrimeMassWindow
import Suite.PrattV14SieveCoefficientBound

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

/-- Elementary finite reciprocal-prime bound of the exact log-log order
    required in the denominator-pattern moment sum. -/
theorem prime_reciprocal_global_dyads (S : Finset ℕ) (J : ℕ)
    (hJ : 0<J) (hS : ∀ p∈S,p.Prime ∧ p≤2^(J+1)) :
    (∑ p∈S,(p:ℝ)⁻¹) ≤ 1/2+2*(1+Real.log (J:ℝ)) := by
  classical
  let S' := S.erase 2
  let B (j : ℕ) := S'.filter (fun p=>(p-1).log2=j+1)
  have hb (j : ℕ) : (∑ p∈B j,(p:ℝ)⁻¹)≤2/((j+1:ℕ):ℝ) := by
    have H := prime_mass_power_window (B j) (j+1) 1 (Nat.succ_pos j)
      (fun p hp => by
        have HH := Finset.mem_filter.mp hp
        have hP := (hS p (Finset.mem_of_mem_erase HH.1)).1
        have hp0 : p-1≠0 := by have := hP.two_le; omega
        have h1 := Nat.log2_self_le hp0
        have h2 := Nat.lt_log2_self (n:=p-1)
        rw [HH.2] at h1 h2
        exact ⟨hP,by omega,by omega⟩)
    simpa using H
  have hUnion : (Finset.range J).biUnion B=S' := by
    ext p
    simp only [Finset.mem_biUnion,Finset.mem_range,B,Finset.mem_filter]
    constructor
    · rintro ⟨j,_,hp,_⟩
      exact hp
    · intro hp
      have ha := Finset.mem_erase.mp hp
      have hh := hS p ha.2
      have hp2 : 2≤p := hh.1.two_le
      have hp0 : p-1≠0 := by omega
      have H₁ : 0<(p-1).log2 := (Nat.le_log2 hp0).mpr (by simp; omega)
      have H₂ : (p-1).log2<J+1 := (Nat.log2_lt hp0).mpr (by omega)
      exact ⟨(p-1).log2-1,by omega,hp,by omega⟩
  have hDis : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ) B := by
    intro j hj k hk hne
    apply Finset.disjoint_left.mpr
    intro p hp hpk
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hpk).2
    exact hne (by omega)
  have hSum :
      (∑ p∈S',(p:ℝ)⁻¹) ≤ 2*(1+Real.log (J:ℝ)) := by
    rw [← hUnion,Finset.sum_biUnion hDis]
    have HH := finite_harmonic_upper (J-1)
    rw [Nat.sub_add_cancel hJ] at HH
    calc
      _ ≤ ∑ j∈Finset.range J,2/((j+1:ℕ):ℝ) := Finset.sum_le_sum (fun j _=>hb j)
      _ = 2*(∑ j∈Finset.range J,((j+1:ℕ):ℝ)⁻¹) := by
        rw [Finset.mul_sum]
        simp_rw [div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left HH (by norm_num)
  by_cases h2 : 2∈S
  · rw [← Finset.sum_erase_add _ _ h2]
    unfold S' at hSum
    norm_num
    linarith
  · have H : S'=S := Finset.erase_eq_of_not_mem h2
    rw [H] at hSum
    linarith

#print axioms prime_reciprocal_global_dyads
end
end Pratt
