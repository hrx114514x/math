import Suite.PrattV14DyadicPrimeMass

namespace Pratt
open scoped BigOperators
noncomputable section

theorem pratt_prime_log_reciprocal_pow_two (S : Finset ℕ) (J : ℕ)
    (hS : ∀ p∈S,p.Prime ∧ p≤2^J) :
    (∑ p ∈ S,Real.log (p:ℝ)/(p:ℝ)) ≤ 2*(J:ℝ)*Real.log 2 := by
  classical
  induction J generalizing S with
  | zero =>
      have H : S=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun p hp => by
        have H := hS p hp
        have H' := H.1.two_le
        simp at H
        omega)
      simp [H]
  | succ J ih =>
      let n : ℕ := 2^J
      let A := S.filter (fun p => p≤n)
      let B := S.filter (fun p => ¬p≤n)
      have hn : 0<n := by positivity
      have H₁ := ih A (fun p hp => ⟨(hS p (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_filter.mp hp).2⟩)
      have HB (p : ℕ) (hp : p∈B) : p.Prime ∧ n<p ∧ p≤2*n := by
        obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hP,hle⟩ := hS p hm
        exact ⟨hP,lt_of_not_ge hlt,by simpa [n,pow_succ,mul_comm] using hle⟩
      have hnR : (0:ℝ)<n := by exact_mod_cast hn
      have H₂ : (∑ p ∈ B,Real.log (p:ℝ)/(p:ℝ))≤2*Real.log 2 := by
        calc
          _ ≤ ∑ p ∈ B,Real.log (p:ℝ)/(n:ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            have hE : (1:ℝ)≤p := by exact_mod_cast (HB p hp).1.one_lt.le
            have hd : (n:ℝ)≤p := by exact_mod_cast (HB p hp).2.1.le
            exact div_le_div_of_nonneg_left (Real.log_nonneg hE) hnR hd
          _ = (∑ p ∈ B,Real.log (p:ℝ))/(n:ℝ) := (Finset.sum_div _ _ _).symm
          _ ≤ (2*(n:ℝ)*Real.log 2)/(n:ℝ) :=
            div_le_div_of_nonneg_right (prime_dyad_log_mass B n hn HB) hnR.le
          _ = _ := by field_simp [hnR.ne'] <;> ring
      rw [← Finset.sum_filter_add_sum_filter_not S (fun p=>p≤n)]
      push_cast
      linarith only [H₁,H₂]

theorem pratt_prime_log_reciprocal (S : Finset ℕ) (N : ℕ) (hN : 2≤N)
    (hS : ∀ p∈S,p.Prime ∧ p≤N) :
    (∑ p ∈ S,Real.log (p:ℝ)/(p:ℝ)) ≤ 4*Real.log (N:ℝ) := by
  let J := N.log2
  have hNP : 0<N := (by decide : 0<2).trans_le hN
  have hPow : (2:ℕ)^J≤N := Nat.log2_self_le hNP.ne'
  have hBig : N≤(2:ℕ)^(J+1) := Nat.lt_log2_self.le
  have hL := Real.log_le_log (show (0:ℝ)<((2:ℕ)^J:ℕ) by positivity) (show (((2:ℕ)^J:ℕ):ℝ) ≤ (N:ℝ) by exact_mod_cast hPow)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hL
  have hN := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤N by exact_mod_cast hN)
  have H := pratt_prime_log_reciprocal_pow_two S (J+1)
    (fun p hp=>⟨(hS p hp).1,(hS p hp).2.trans hBig⟩)
  push_cast at H
  nlinarith

#print axioms pratt_prime_log_reciprocal
end
end Pratt
