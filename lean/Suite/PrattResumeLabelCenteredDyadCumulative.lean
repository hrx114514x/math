import Mathlib.Tactic
namespace Pratt
open scoped BigOperators Classical
noncomputable section

theorem pratt_label_dyadic_half_cumulative (f : ℕ→ℝ) (N T : ℕ) (W G E : ℝ)
    (hW : 0≤W) (hG : 0≤G) (hE : 0≤E)
    (hSmall : ∀ n≤N,n/2<T→(∑ p∈Finset.Icc 1 n,f p)≤E)
    (hDyad : ∀ x : ℕ, T≤x→2*x≤N→(∑ p∈Finset.Icc (x+1) (2*x),f p)≤(x:ℝ)*W)
    (hOdd : ∀ n≤N,T≤n/2→n≠2*(n/2)→f n≤((n/2:ℕ):ℝ)*G) :
    (∑ p∈Finset.Icc 1 N,f p)≤(N:ℝ)*(W+G)+E := by
  have hAll (n : ℕ) (hn : n≤N) :
      (∑ p∈Finset.Icc 1 n,f p)≤(n:ℝ)*(W+G)+E := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn₀ : n=0
      · simpa [hn₀] using hE
      by_cases hT : n/2<T
      · exact (hSmall n hn hT).trans (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0≤W+G by linarith)])
      let x := n/2
      have hx : x<n := Nat.div_lt_self (Nat.pos_of_ne_zero hn₀) (by norm_num)
      have hx' : x≤N := hx.le.trans hn
      have hx₂ : 2*x≤n := by dsimp [x]; omega
      have hX : T≤x := le_of_not_gt hT
      let A := Finset.Icc 1 x
      let B := Finset.Icc (x+1) (2*x)
      let C : Finset ℕ := if n=2*x then ∅ else {n}
      have hAB : Disjoint A B := Finset.disjoint_left.mpr (by
        intro p ha hb
        have h₁ := (Finset.mem_Icc.mp ha).2
        have h₂ := (Finset.mem_Icc.mp hb).1
        omega)
      have hABC : Disjoint (A∪B) C := Finset.disjoint_left.mpr (by
        intro p hp hc
        by_cases hh : n=2*x
        · simp [C,hh] at hc
        · have hpN : p=n := by simpa [C,hh] using hc
          subst p
          rcases Finset.mem_union.mp hp with h | h
          · have H := (Finset.mem_Icc.mp h).2; omega
          · have H := (Finset.mem_Icc.mp h).2; omega)
      have hEq : Finset.Icc 1 n=(A∪B)∪C := by
        ext p
        unfold A B C
        by_cases hh : n=2*x
        · rw [if_pos hh,Finset.union_empty]
          simp only [Finset.mem_union,Finset.mem_Icc]
          omega
        · simp only [if_neg hh,Finset.mem_union,Finset.mem_singleton,Finset.mem_Icc]
          have hx'': n≤2*x+1 := by dsimp [x]; omega
          omega
      have hC : (∑ p∈C,f p)≤(x:ℝ)*G := by
        by_cases hh : n=2*x
        · simp [C,hh,mul_nonneg (Nat.cast_nonneg _) hG]
        · simpa [C,hh] using hOdd n hn hX hh
      have hCast : (2:ℝ)*(x:ℝ)≤(n:ℝ) := by exact_mod_cast hx₂
      rw [hEq,Finset.sum_union hABC,Finset.sum_union hAB]
      have hi := ih x hx hx'
      have hb := hDyad x hX (hx₂.trans hn)
      change (∑ p∈A,f p)≤(x:ℝ)*(W+G)+E at hi
      change (∑ p∈B,f p)≤(x:ℝ)*W at hb
      nlinarith only [hi,hb,hC,mul_le_mul_of_nonneg_right hCast (add_nonneg hW hG)]
  exact hAll N le_rfl

#print axioms pratt_label_dyadic_half_cumulative
end
end Pratt
