import Suite.PrattResumeAttachDistinctForms
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

namespace Pratt
noncomputable section

def prattAttachTuplePrefix {j k : ℕ} (w : Fin k→List ℕ) : Option (Fin k × Fin (j+1))→List ℕ
  | none => []
  | some (i,t) => (w i).take (t.val+1)

theorem pratt_attach_tuple_prefix_mem {j k : ℕ} (w : Fin k→List ℕ)
    (hM : ∀ i m, m∈w i → 0 < m) (d : Option (Fin k × Fin (j+1))) :
    ∀ m∈prattAttachTuplePrefix w d,0 < m := by
  cases d with
  | none => simp [prattAttachTuplePrefix]
  | some a => exact fun m hm=>hM _ _ (List.mem_of_mem_take hm)

theorem pratt_attach_tuple_prefix_prime (Q q j k : ℕ) (w : Fin k→List ℕ)
    (hq : q.Prime)
    (hLength : ∀ i,(w i).length=j+1)
    (hWin : ∀ i n, n ≤ (w i).length→Q<readPrimePath q ((w i).take n) ∧
      readPrimePath q ((w i).take n)≤Q*Q ∧ (readPrimePath q ((w i).take n)).Prime)
    (d : Option (Fin k × Fin (j+1))) :
    (readPrimePath q (prattAttachTuplePrefix w d)).Prime := by
  cases d with
  | none => exact hq
  | some a => exact (hWin a.1 (a.2.val+1)
      (by rw [hLength]; exact a.2.isLt)).2.2

/-- Distinct affine forms produced by a realized ordered tuple are
    pairwise nonproportional. This handles same-path prefixes, roots,
    and different-path prefixes separately. -/
theorem pratt_attach_tuple_forms_nonproportional (Q q j k : ℕ) (w : Fin k→List ℕ)
    (hq : q.Prime) (hLength : ∀ i,(w i).length=j+1)
    (hM : ∀ i m, m∈w i → 0 < m)
    (hSep : Function.Injective (fun i=>(w i).head?))
    (hWin : ∀ i n, n ≤ (w i).length→Q<readPrimePath q ((w i).take n) ∧
      readPrimePath q ((w i).take n)≤Q*Q ∧ (readPrimePath q ((w i).take n)).Prime)
    (u v : Option (Fin k × Fin (j+1))) (hne : u≠v) :
    (primePathForm (prattAttachTuplePrefix w u)).1*(primePathForm (prattAttachTuplePrefix w v)).2 ≠
      (primePathForm (prattAttachTuplePrefix w v)).1*(primePathForm (prattAttachTuplePrefix w u)).2 := by
  apply primePathForm_nonproportional_of_prime_values _ _ q
    (pratt_attach_tuple_prefix_mem w hM u) (pratt_attach_tuple_prefix_mem w hM v)
    (pratt_attach_tuple_prefix_prime Q q j k w hq hLength hWin u)
    (pratt_attach_tuple_prefix_prime Q q j k w hq hLength hWin v) _ hq.two_le
  cases u with
  | none =>
    cases v with
    | none => contradiction
    | some a =>
      exact (primePath_strict_prefix_growth q (w a.1) 0 (a.2.val+1) (by omega)
        (by rw [hLength]; exact a.2.isLt) (hM _)).ne
  | some u =>
    cases v with
    | none =>
      exact (primePath_strict_prefix_growth q (w u.1) 0 (u.2.val+1) (by omega)
        (by rw [hLength]; exact u.2.isLt) (hM _)).ne'
    | some v =>
      have hu : u.2.val+1 ≤ (w u.1).length := by rw [hLength]; exact u.2.isLt
      have hv : v.2.val+1 ≤ (w v.1).length := by rw [hLength]; exact v.2.isLt
      by_cases H : u.1=v.1
      · have Ht : u.2.val≠v.2.val := by
          intro E
          exact hne (congrArg some (Prod.ext H (Fin.ext E)))
        rcases lt_or_gt_of_ne Ht with HH|HH
        · have HH' := primePath_strict_prefix_growth q (w u.1) (u.2.val+1) (v.2.val+1)
            (by omega) (H.symm ▸ hv) (hM _)
          simpa only [prattAttachTuplePrefix,H] using HH'.ne
        · have HH' := primePath_strict_prefix_growth q (w v.1) (v.2.val+1) (u.2.val+1)
            (by omega) (H ▸ hu) (hM _)
          simpa only [prattAttachTuplePrefix,H] using HH'.ne'
      · obtain ⟨m,A,E₁⟩ : ∃ m A,w u.1=m::A := by
          cases h : w u.1 with
          | nil => have H₁:=hLength u.1; simp [h] at H₁
          | cons m A => exact ⟨m,A,rfl⟩
        obtain ⟨n,B,E₂⟩ : ∃ n B,w v.1=n::B := by
          cases h : w v.1 with
          | nil => have H₁:=hLength v.1; simp [h] at H₁
          | cons n B => exact ⟨n,B,rfl⟩
        have hmn : m≠n := by
          intro heq
          apply H
          apply hSep
          simp [E₁,E₂,heq]
        dsimp only [prattAttachTuplePrefix]
        rw [E₁,E₂]
        apply pratt_distinct_first_actual_prefixes Q q m n A B _ _ hq.pos hmn
        · omega
        · omega
        · rwa [←E₁]
        · rwa [←E₂]
        · simpa only [E₁] using hWin u.1
        · simpa only [E₂] using hWin v.1
        · simpa only [E₁] using hM u.1
        · simpa only [E₂] using hM v.1

#print axioms pratt_attach_tuple_forms_nonproportional
end
end Pratt
