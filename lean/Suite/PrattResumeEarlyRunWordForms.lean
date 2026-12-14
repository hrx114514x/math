import Suite.PrattResumeManuscriptForms
import Suite.PrattResumePathCoefficients

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Affine forms for all vertices of a fixed multiplier word, starting
with the actual seed a*x+b. This represents both source modes:
(a,b)=(1,0) in row (2), (q,1) in row (3). -/
def prattEarlyRunPrefixForm (a b : ℕ) (w : List ℕ) (i : ℕ) : ℕ×ℕ :=
  let c := primePathForm (w.take i)
  (c.1*a,c.1*b+c.2)

theorem pratt_early_run_prefix_form_eval (a b x : ℕ) (w : List ℕ) (i : ℕ) :
    (prattEarlyRunPrefixForm a b w i).1*x+(prattEarlyRunPrefixForm a b w i).2 =
      readPrimePath (a*x+b) (w.take i) := by
  rw [primePathForm_read]
  unfold prattEarlyRunPrefixForm
  ring

theorem pratt_early_run_prefix_form_cross (a b : ℕ) (ha : 0<a) (w : List ℕ)
    (hW : ∀ m∈w,2≤m) (i j : ℕ) (hij : i<j) (hj : j≤w.length) :
    (prattEarlyRunPrefixForm a b w j).1*(prattEarlyRunPrefixForm a b w i).2 <
    (prattEarlyRunPrefixForm a b w i).1*(prattEarlyRunPrefixForm a b w j).2 := by
  let u := w.take i
  let v := (w.take j).drop i
  have ht : (w.take j).take i=u := by
    rw [List.take_take,min_eq_left hij.le]
  have hs : u++v=w.take j := by
    rw [← ht]
    exact List.take_append_drop _ _
  have hP (m : ℕ) (hm : m∈w) : 0<m := (by decide : 0<2).trans_le (hW m hm)
  have hv : v≠[] := by
    have hlen : 0<v.length := by
      unfold v
      rw [List.length_drop,List.length_take,min_eq_left hj]
      omega
    intro h
    simp [h] at hlen
  have hPre := primePathForm_prefix_cross_lt u v
    (fun m hm=>hP m (List.mem_of_mem_take hm))
    (fun m hm=>hP m (List.mem_of_mem_take (List.mem_of_mem_drop hm))) hv
  rw [hs] at hPre
  unfold prattEarlyRunPrefixForm
  dsimp only
  change ((primePathForm (w.take j)).1*a)*
      ((primePathForm u).1*b+(primePathForm u).2) <
    ((primePathForm u).1*a)*
      ((primePathForm (w.take j)).1*b+(primePathForm (w.take j)).2)
  convert Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hPre ha)
    (a*(primePathForm u).1*(primePathForm (w.take j)).1*b) using 1 <;> ring

theorem pratt_early_run_prefix_form_support (a b : ℕ) (w : List ℕ)
    (ha : 0<a) (hW : ∀ m∈w,2≤m) (i : ℕ) :
    0<(prattEarlyRunPrefixForm a b w i).1 ∧
    (prattEarlyRunPrefixForm a b w i).1≤w.prod*a ∧
    (prattEarlyRunPrefixForm a b w i).2≤w.prod*(b+1) := by
  let u := w.take i
  have hu : ∀ m∈u,2≤m := fun m hm=>hW m (List.mem_of_mem_take hm)
  have hPos : 0<(primePathForm u).1 :=
    primePathForm_positive u (fun m hm=>(by decide : 0<2).trans_le (hu m hm))
  have hLe : (primePathForm u).1≤w.prod := by
    rw [primePathForm_leading_product]
    have hp : 0<(w.drop i).prod := by
      rw [← primePathForm_leading_product]
      exact primePathForm_positive _ (fun m hm=>(by decide : 0<2).trans_le (hW m (List.mem_of_mem_drop hm)))
    have heq : u.prod*(w.drop i).prod=w.prod := by
      rw [← List.prod_append]
      unfold u
      rw [List.take_append_drop]
    rw [← heq]
    exact Nat.le_mul_of_pos_right _ hp
  have hc := primePathForm_constant_lt_leading u hu
  change 0<(primePathForm u).1*a ∧ (primePathForm u).1*a≤w.prod*a ∧
    (primePathForm u).1*b+(primePathForm u).2≤w.prod*(b+1)
  refine ⟨Nat.mul_pos hPos ha,Nat.mul_le_mul_right _ hLe,?_⟩
  rw [Nat.mul_add,mul_one]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hLe) (hc.le.trans hLe)

/-- The actual growing-dimensional sieve for any fixed retained-run word.
The root form and all j successor forms are counted together, not as
independent prime events; there is no retained-run assumption in this
bound because imposing retention only decreases the count. -/
theorem pratt_early_run_word_affine_count (Q a b : ℕ) (w : List ℕ)
    (hQ : Real.exp (10000+Real.exp 2)≤(Q:ℝ))
    (hDim : 100000*((w.length+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ))≤Real.log (Q:ℝ))
    (ha : 0<a) (hW : ∀ m∈w,2≤m)
    (hC₁ : ((w.prod*a:ℕ):ℝ)≤Real.exp ((Real.log (Q:ℝ))^3))
    (hC₂ : ((w.prod*(b+1):ℕ):ℝ)≤Real.exp ((Real.log (Q:ℝ))^3)) :
    let R := pratt_base_modulus (Real.log (Q:ℝ))
    ∀ r : ZMod R,
    (∑ x∈Finset.range Q,
      if ((Q+1+x:ℕ):ZMod R)=r ∧ ∀ i : Fin (w.length+1),
        (readPrimePath (a*(Q+1+x)+b) (w.take i.val)).Prime then (1:ℤ) else 0 : ℤ) ≤
      2*((Q:ℝ)/(R:ℝ))*(((10000*Real.exp 12)*((w.length+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ)))/
        Real.log (Q:ℝ))^(w.length+1) := by
  classical
  let R := pratt_base_modulus (Real.log (Q:ℝ))
  let A (i : Fin (w.length+1)) := (prattEarlyRunPrefixForm a b w i.val).1
  let B (i : Fin (w.length+1)) := (prattEarlyRunPrefixForm a b w i.val).2
  have hCross (i j : Fin (w.length+1)) (h : i≠j) : A i*B j≠A j*B i := by
    have hv : i.val≠j.val := fun e=>h (Fin.ext e)
    rcases lt_or_gt_of_ne hv with hi|hj
    · exact (pratt_early_run_prefix_form_cross a b ha w hW _ _ hi (Nat.le_of_lt_succ j.isLt)).ne.symm
    · exact (pratt_early_run_prefix_form_cross a b ha w hW _ _ hj (Nat.le_of_lt_succ i.isLt)).ne
  dsimp only
  intro r
  have H := pratt_manuscript_affine_forms Q A B hQ (by simp) (by simpa using hDim)
    (fun i=>(pratt_early_run_prefix_form_support a b w ha hW i.val).1) hCross
    (fun i=>by
      have h := (pratt_early_run_prefix_form_support a b w ha hW i.val).2
      exact ⟨(by exact_mod_cast h.1 : (A i:ℝ)≤((w.prod*a:ℕ):ℝ)).trans hC₁,
        (by exact_mod_cast h.2 : (B i:ℝ)≤((w.prod*(b+1):ℕ):ℝ)).trans hC₂⟩) r
  simpa only [A,B,R,pratt_early_run_prefix_form_eval,Fintype.card_fin] using H

#print axioms pratt_early_run_word_affine_count
end
end Pratt
