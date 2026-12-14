import Suite.PrattV14DyadicPrimeMass

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

theorem pratt_label_theta_dyadic_bound (S : Finset ℕ) (j : ℕ)
    (hS : ∀ p∈S,p.Prime ∧ p≤2^j) :
    (∑ p∈S,Real.log (p:ℝ))≤2*((2:ℝ)^j-1)*Real.log 2 := by
  induction j generalizing S with
  | zero =>
    have H : S=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun p hp=>by
      have Hp := hS p hp
      have H₂ := Hp.1.two_le
      simp at Hp
      omega)
    simp [H]
  | succ j ih =>
    let n : ℕ := 2^j
    let P := S.filter (fun p=>p≤n)
    let Q := S.filter (fun p=>¬p≤n)
    have hN : 0<n := by unfold n; positivity
    have H1 := ih P (fun p hp=>⟨(hS p (Finset.mem_filter.mp hp).1).1,(Finset.mem_filter.mp hp).2⟩)
    have H2 := prime_dyad_log_mass Q n hN (fun p hp=>by
      obtain ⟨h₁,h₂⟩:=Finset.mem_filter.mp hp
      exact ⟨(hS p h₁).1,lt_of_not_ge h₂,by simpa [n,pow_succ,Nat.mul_comm] using (hS p h₁).2⟩)
    have HN : (n:ℝ)=(2:ℝ)^j := by unfold n; push_cast; rfl
    rw [HN] at H2
    rw [←Finset.sum_filter_add_sum_filter_not S (fun p=>p≤n)]
    change (∑ p∈P,Real.log (p:ℝ))+(∑ p∈Q,Real.log (p:ℝ))≤_
    rw [pow_succ]
    linarith only [H1,H2]

theorem pratt_label_theta_linear_bound (S : Finset ℕ) (N : ℕ) (hN : 0<N)
    (hS : ∀ p∈S,p.Prime ∧ p≤N) :
    (∑ p∈S,Real.log (p:ℝ))≤4*(N:ℝ)*Real.log 2 := by
  let j := N.log2
  have hj : (2:ℕ)^j≤N := Nat.log2_self_le hN.ne'
  have hj' : N≤(2:ℕ)^(j+1) := Nat.lt_log2_self.le
  have HH := pratt_label_theta_dyadic_bound S (j+1)
    (fun p hp=>⟨(hS p hp).1,(hS p hp).2.trans hj'⟩)
  rw [pow_succ] at HH
  have HJ : (2:ℝ)^j≤(N:ℝ) := by exact_mod_cast hj
  have Hlog : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  exact HH.trans (by nlinarith only [mul_le_mul_of_nonneg_right HJ Hlog,Hlog])

theorem pratt_label_log_factorial_elementary (N : ℕ) :
    (N:ℝ)*Real.log (N:ℝ)-(N:ℝ)≤Real.log (N.factorial:ℝ) ∧
    Real.log (N.factorial:ℝ)≤(N:ℝ)*Real.log (N:ℝ) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    by_cases hn : N=0
    · subst N; norm_num
    · have hN₀ : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hN₁ : 0<(N:ℝ)+1 := by positivity
      have hf : 0<(N.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos N
      have hc := Real.log_le_sub_one_of_pos (div_pos hN₁ hN₀)
      rw [Real.log_div hN₁.ne' hN₀.ne'] at hc
      have hB : (N:ℝ)*(Real.log ((N:ℝ)+1)-Real.log (N:ℝ))≤1 := by
        have H := mul_le_mul_of_nonneg_left hc hN₀.le
        rw [show (N:ℝ)*(((N:ℝ)+1)/(N:ℝ)-1)=1 by field_simp [hN₀.ne']] at H
        exact H
      have hA := mul_le_mul_of_nonneg_left (Real.log_le_log hN₀ (by linarith : (N:ℝ)≤(N:ℝ)+1)) hN₀.le
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul hN₁.ne' hf.ne']
      constructor <;> nlinarith only [ih.1,ih.2,hB,hA]

#print axioms pratt_label_theta_linear_bound
#print axioms pratt_label_log_factorial_elementary
end
end Pratt
