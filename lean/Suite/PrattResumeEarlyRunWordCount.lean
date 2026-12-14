import Suite.PrattResumeEarlyRunWordForms

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Sum the actual fixed-word growing-dimensional count over all
starting residue classes. No averaging over words or independence is used. -/
theorem pratt_early_run_word_count (Q a b : ℕ) (w : List ℕ)
    (hQ : Real.exp (10000+Real.exp 2)≤(Q:ℝ))
    (hDim : 100000*((w.length+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ))≤Real.log (Q:ℝ))
    (ha : 0<a) (hW : ∀ m∈w,2≤m)
    (hC₁ : ((w.prod*a:ℕ):ℝ)≤Real.exp ((Real.log (Q:ℝ))^3))
    (hC₂ : ((w.prod*(b+1):ℕ):ℝ)≤Real.exp ((Real.log (Q:ℝ))^3)) :
    (∑ x∈Finset.range Q, if ∀ i : Fin (w.length+1),
        (readPrimePath (a*(Q+1+x)+b) (w.take i.val)).Prime then (1:ℝ) else 0) ≤
      2*(Q:ℝ)*(((10000*Real.exp 12)*((w.length+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ)))/
        Real.log (Q:ℝ))^(w.length+1) := by
  classical
  let R := pratt_base_modulus (Real.log (Q:ℝ))
  have hRp : 0<R := pratt_base_modulus_pos _
  haveI : NeZero R := ⟨hRp.ne'⟩
  let OK (x : ℕ) := ∀ i : Fin (w.length+1),
    (readPrimePath (a*(Q+1+x)+b) (w.take i.val)).Prime
  let δ := (((10000*Real.exp 12)*((w.length+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ)))/
        Real.log (Q:ℝ))^(w.length+1)
  let Z (r : ZMod R) (x : ℕ) := ((Q+1+x:ℕ):ZMod R)=r
  have hOne (r : ZMod R) :
    (∑ x∈Finset.range Q, if Z r x ∧ OK x then (1:ℝ) else 0)≤
      2*((Q:ℝ)/(R:ℝ))*δ := by
    have H := pratt_early_run_word_affine_count Q a b w hQ hDim ha hW hC₁ hC₂ r
    change ((∑ x∈Finset.range Q, if Z r x ∧ OK x then (1:ℤ) else 0 : ℤ):ℝ)≤_ at H
    have HE : ((∑ x∈Finset.range Q, if Z r x ∧ OK x then (1:ℤ) else 0 : ℤ):ℝ) =
      ∑ x∈Finset.range Q, if Z r x ∧ OK x then (1:ℝ) else 0 := by
      push_cast
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : Z r x ∧ OK x <;> simp [h]
    rwa [HE] at H
  have hSum (x : ℕ) : (if OK x then (1:ℝ) else 0)=
      ∑ r : ZMod R, if Z r x ∧ OK x then (1:ℝ) else 0 := by
    by_cases h : OK x
    · simp [h,Z,eq_comm]
    · simp [h]
  calc
    _ = ∑ x∈Finset.range Q,∑ r : ZMod R, if Z r x ∧ OK x then (1:ℝ) else 0 :=
      Finset.sum_congr rfl (fun x _=>hSum x)
    _ = ∑ r : ZMod R,∑ x∈Finset.range Q, if Z r x ∧ OK x then (1:ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _r : ZMod R,2*((Q:ℝ)/(R:ℝ))*δ := Finset.sum_le_sum (fun r _=>hOne r)
    _ = 2*(Q:ℝ)*δ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,ZMod.card]
      field_simp [show (R:ℝ)≠0 by positivity]
      <;> ring

#print axioms pratt_early_run_word_count
end
end Pratt
