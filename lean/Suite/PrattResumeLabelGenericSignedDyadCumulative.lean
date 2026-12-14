import Mathlib.Tactic
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1700000

theorem pratt_label_complex_dyadic_half_cumulative (f : ℕ→ℂ) (N T : ℕ) (W : ℂ) (E A B : ℝ)
    (hE : 0≤E) (hA : 0≤A) (hB : 0≤B)
    (hSmall : ∀ n≤N,n/2<T→‖(∑ p∈Finset.Icc 1 n,f p)-(n:ℂ)*W‖≤E)
    (hDyad : ∀ x : ℕ,T≤x→2*x≤N→‖(∑ p∈Finset.Icc (x+1) (2*x),f p)-(x:ℂ)*W‖≤(x:ℝ)*A)
    (hOdd : ∀ n≤N,T≤n/2→n≠2*(n/2)→‖f n-W‖≤((n/2:ℕ):ℝ)*B) :
    ‖(∑ p∈Finset.Icc 1 N,f p)-(N:ℂ)*W‖≤(N:ℝ)*(A+B)+E := by
  let C := A+B
  have hC : 0≤C := add_nonneg hA hB
  have hAll (n : ℕ) (hn : n≤N) : ‖(∑ p∈Finset.Icc 1 n,f p)-(n:ℂ)*W‖≤(n:ℝ)*C+E := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn₀ : n=0
      · simpa [hn₀] using hE
      by_cases hT : n/2<T
      · exact (hSmall n hn hT).trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hC))
      let x := n/2
      have hx : x<n := Nat.div_lt_self (Nat.pos_of_ne_zero hn₀) (by norm_num)
      have hx' : x≤N := hx.le.trans hn
      have hx₂ : 2*x≤n := by dsimp [x]; omega
      have hx₃ : n≤2*x+1 := by dsimp [x]; omega
      have hX : T≤x := le_of_not_gt hT
      let P := Finset.Icc 1 x
      let Q := Finset.Icc (x+1) (2*x)
      let S : Finset ℕ := if n=2*x then ∅ else {n}
      have hPQ : Disjoint P Q := Finset.disjoint_left.mpr (by
        intro p ha hb
        have h₁ := (Finset.mem_Icc.mp ha).2
        have h₂ := (Finset.mem_Icc.mp hb).1
        omega)
      have hPQS : Disjoint (P∪Q) S := Finset.disjoint_left.mpr (by
        intro p hp hs
        by_cases hh : n=2*x
        · simp [S,hh] at hs
        · have hpN : p=n := by simpa [S,hh] using hs
          subst p
          rcases Finset.mem_union.mp hp with h | h
          · have H := (Finset.mem_Icc.mp h).2; omega
          · have H := (Finset.mem_Icc.mp h).2; omega)
      have hEq : Finset.Icc 1 n=(P∪Q)∪S := by
        ext p
        unfold P Q S
        by_cases hh : n=2*x
        · rw [if_pos hh,Finset.union_empty]
          simp only [Finset.mem_union,Finset.mem_Icc]
          omega
        · simp only [if_neg hh,Finset.mem_union,Finset.mem_singleton,Finset.mem_Icc]
          omega
      let L₁ := (∑ p∈P,f p)-(x:ℂ)*W
      let L₂ := (∑ p∈Q,f p)-(x:ℂ)*W
      let L₃ := if n=2*x then 0 else f n-W
      have hI : ‖L₁‖≤(x:ℝ)*C+E := ih x hx hx'
      have hQ : ‖L₂‖≤(x:ℝ)*A := hDyad x hX (hx₂.trans hn)
      have hS : ‖L₃‖≤(x:ℝ)*B := by
        by_cases h : n=2*x
        · simpa [L₃,h] using (mul_nonneg (Nat.cast_nonneg (α:=ℝ) x) hB)
        · simpa [L₃,h] using hOdd n hn hX h
      have hComb : (∑ p∈Finset.Icc 1 n,f p)-(n:ℂ)*W=L₁+L₂+L₃ := by
        rw [hEq,Finset.sum_union hPQS,Finset.sum_union hPQ]
        by_cases h : n=2*x
        · unfold S L₁ L₂ L₃
          rw [if_pos h,if_pos h,Finset.sum_empty,add_zero,add_zero,h,Nat.cast_mul,Nat.cast_ofNat]
          ring
        · have hh : n=2*x+1 := by omega
          unfold S L₁ L₂ L₃
          rw [if_neg h,if_neg h,Finset.sum_singleton,hh,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
          ring
      rw [hComb]
      have hs : ‖L₁+L₂+L₃‖≤‖L₁‖+‖L₂‖+‖L₃‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      have hnCast : (2:ℝ)*(x:ℝ)≤(n:ℝ) := by exact_mod_cast hx₂
      have hc := mul_le_mul_of_nonneg_right hnCast hC
      dsimp [C] at hI hc ⊢
      nlinarith only [hs,hI,hQ,hS,hc]
  exact hAll N le_rfl

#print axioms pratt_label_complex_dyadic_half_cumulative
end
end Pratt
