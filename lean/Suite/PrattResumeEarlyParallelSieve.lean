import Suite.PrattResumeEarlyRunWordCount

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 6000000

/-- Sum the genuine affine-form sieve over the starting residues
for any finite index, including parallel multiplier forms. -/
theorem pratt_early_affine_forms_uniform_sum {J : Type*} [Fintype J] [DecidableEq J]
    (Q : ℕ) (a b : J→ℕ)
    (hQ : Real.exp (10000+Real.exp 2)≤(Q:ℝ))
    (hk : 0<Fintype.card J)
    (hDim : 100000*(Fintype.card J:ℝ)*Real.log (Real.log (Q:ℝ))≤Real.log (Q:ℝ))
    (ha : ∀ i,0<a i)
    (hNon : ∀ i j,i≠j → a i*b j≠a j*b i)
    (hCoeff : ∀ i,(a i:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧
      (b i:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3)) :
    (∑ x∈Finset.range Q, if ∀ i : J,(a i*(Q+1+x)+b i).Prime then (1:ℝ) else 0) ≤
      2*(Q:ℝ)*(((10000*Real.exp 12)*(Fintype.card J:ℝ)*Real.log (Real.log (Q:ℝ)))/
        Real.log (Q:ℝ))^Fintype.card J := by
  classical
  let R := pratt_base_modulus (Real.log (Q:ℝ))
  have hRp : 0<R := pratt_base_modulus_pos _
  haveI : NeZero R := ⟨hRp.ne'⟩
  let OK (x : ℕ) := ∀ i : J,(a i*(Q+1+x)+b i).Prime
  let δ := (((10000*Real.exp 12)*(Fintype.card J:ℝ)*Real.log (Real.log (Q:ℝ)))/
        Real.log (Q:ℝ))^Fintype.card J
  let Z (r : ZMod R) (x : ℕ) := ((Q+1+x:ℕ):ZMod R)=r
  have hOne (r : ZMod R) :
    (∑ x∈Finset.range Q, if Z r x ∧ OK x then (1:ℝ) else 0)≤
      2*((Q:ℝ)/(R:ℝ))*δ := by
    have H := pratt_manuscript_affine_forms Q a b hQ hk hDim ha hNon hCoeff r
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


theorem pratt_early_parallel_prime_forms_count (Q : ℕ) (w : List ℕ)
    (hQ : Real.exp (10000+Real.exp 2)≤(Q:ℝ))
    (hDim : 100000*((w.length+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ))≤Real.log (Q:ℝ))
    (hW : w.Nodup)
    (hM : ∀ m∈w,0<m ∧ (m:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3)) :
    (∑ x∈Finset.range Q, if (Q+1+x).Prime ∧ ∀ m∈w,(m*(Q+1+x)+1).Prime then (1:ℝ) else 0) ≤
      2*(Q:ℝ)*(((10000*Real.exp 12)*((w.length+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ)))/
        Real.log (Q:ℝ))^(w.length+1) := by
  let J := Option (Fin w.length)
  let a : J→ℕ := fun i=>match i with
    | none => 1
    | some j => w.get j
  let b : J→ℕ := fun i=>match i with
    | none => 0
    | some _ => 1
  have hk : Fintype.card J=w.length+1 := by simp [J]
  have hOne := pratt_early_affine_forms_uniform_sum Q a b hQ (by omega)
    (by rwa [hk]) (by
      intro i
      cases i with
      | none => exact Nat.one_pos
      | some i => exact (hM _ (List.get_mem _ _)).1) (by
      intro i j hij
      cases i <;> cases j
      · exact (hij rfl).elim
      · simp [a,b]
      · simp [a,b]
      · simpa only [a,b,mul_one] using
          (fun h=>hij (congrArg some ((List.nodup_iff_injective_get.mp hW) h)))) (by
      have hQ1 : (1:ℝ)<Q := by
        have H : 0<(10000:ℝ)+Real.exp 2 := by positivity
        exact (Real.one_lt_exp_iff.mpr H).trans_le hQ
      have hR : 1≤Real.exp ((Real.log (Q:ℝ))^3) := Real.one_le_exp (by have := Real.log_pos hQ1; positivity)
      intro i
      cases i with
      | none => exact ⟨by simpa [a] using hR,by simpa [b] using zero_le_one.trans hR⟩
      | some i => exact ⟨(hM _ (List.get_mem _ _)).2,by simpa [b] using hR⟩)
  rw [hk] at hOne
  apply le_trans _ hOne
  apply Finset.sum_le_sum
  intro x hx
  have hEq : (∀ i : J,(a i*(Q+1+x)+b i).Prime) ↔
      (Q+1+x).Prime ∧ ∀ m∈w,(m*(Q+1+x)+1).Prime := by
    constructor
    · intro H
      refine ⟨by simpa [a,b] using H none,?_⟩
      intro m hm
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
      have H' := H (some i)
      change (w.get i*(Q+1+x)+1).Prime at H'
      exact hi ▸ H'
    · intro H i
      cases i with
      | none => simpa [a,b] using H.1
      | some i => exact H.2 _ (List.get_mem _ _)
  by_cases h : (Q+1+x).Prime ∧ ∀ m∈w,(m*(Q+1+x)+1).Prime
  · rw [if_pos h,if_pos (hEq.mpr h)]
  · rw [if_neg h,if_neg (fun H=>h (hEq.mp H))]

#print axioms pratt_early_parallel_prime_forms_count
end
end Pratt
