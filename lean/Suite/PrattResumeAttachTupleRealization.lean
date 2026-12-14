import Suite.PrattResumeAttachTupleForms
import Suite.PrattResumeDistinctTupleBounds

namespace Pratt
noncomputable section

def prattAttachWordArray (l : List (List ℕ)) (k : ℕ) (i : Fin k) : List ℕ :=
  l[i.val]?.getD []

theorem pratt_attach_wordArray_mem (l : List (List ℕ)) (k : ℕ) (hl : l.length=k) (i : Fin k) :
    prattAttachWordArray l k i∈l := by
  unfold prattAttachWordArray
  rw [List.getElem?_eq_getElem (show i.val < l.length by rw [hl]; exact i.isLt)]
  exact List.getElem_mem _

theorem pratt_attach_wordArray_first_inj (l : List (List ℕ)) (k : ℕ) (hl : l.length=k)
    (hP : l.Pairwise (fun u v=>u.head?≠v.head?)) :
    Function.Injective (fun i=> (prattAttachWordArray l k i).head?) := by
  intro i j H
  by_contra! h
  have H' : i.val≠j.val := fun E=>h (Fin.ext E)
  have hi : i.val < l.length := by rw [hl]; exact i.isLt
  have hj : j.val < l.length := by rw [hl]; exact j.isLt
  simp only [prattAttachWordArray,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.getD_some] at H
  rcases lt_or_gt_of_ne H' with E|E
  · exact (List.pairwise_iff_getElem.mp hP _ _ hi hj E) H
  · exact (List.pairwise_iff_getElem.mp hP _ _ hj hi E) H.symm

def prattAttachTupleIndex (j k : ℕ) :
    Option (Fin k × Fin (j+1)) ≃ Fin ((j+1)*k+1) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_comm])

def prattAttachDescription (j k : ℕ) (l : List (List ℕ)) (i : Fin ((j+1)*k+1)) : ℕ×ℕ :=
  primePathForm (prattAttachTuplePrefix (prattAttachWordArray l k) ((prattAttachTupleIndex j k).symm i))

theorem pratt_attach_description_realized (Q q j k : ℕ) (l : List (List ℕ))
    (hq : q.Prime) (hl : l.length=k)
    (hLen : ∀ w∈l,w.length=j+1)
    (hPos : ∀ w∈l,∀ m∈w,0 < m)
    (hP : l.Pairwise (fun u v=>u.head?≠v.head?))
    (hWin : ∀ w∈l,∀ n ≤ w.length,Q<readPrimePath q (w.take n) ∧
        readPrimePath q (w.take n)≤Q*Q ∧ (readPrimePath q (w.take n)).Prime) :
    (∀ i, 0<(prattAttachDescription j k l i).1) ∧
    (∀ i, ((prattAttachDescription j k l i).1*q+(prattAttachDescription j k l i).2).Prime) ∧
    (∀ i i',i≠i'→(prattAttachDescription j k l i).1*(prattAttachDescription j k l i').2 ≠
      (prattAttachDescription j k l i').1*(prattAttachDescription j k l i).2) := by
  let w := prattAttachWordArray l k
  let F := (prattAttachTupleIndex j k).symm
  have hl' (i : Fin k) : (w i).length=j+1 := hLen _ (pratt_attach_wordArray_mem l k hl i)
  have hPos' (i : Fin k) (m : ℕ) (hm : m∈w i) : 0 < m :=
    hPos _ (pratt_attach_wordArray_mem l k hl i) _ hm
  have hW' (i : Fin k) (n : ℕ) (hn : n ≤ (w i).length) :=
    hWin _ (pratt_attach_wordArray_mem l k hl i) n hn
  have hSep := pratt_attach_wordArray_first_inj l k hl hP
  exact ⟨fun i=>primePathForm_positive _ (pratt_attach_tuple_prefix_mem w hPos' (F i)),
    fun i=>by
      change ((primePathForm (prattAttachTuplePrefix w (F i))).1*q+(primePathForm (prattAttachTuplePrefix w (F i))).2).Prime
      rw [←primePathForm_read]
      exact pratt_attach_tuple_prefix_prime Q q j k w hq hl' hW' _,
    fun i i' H=>pratt_attach_tuple_forms_nonproportional Q q j k w hq hl' hPos'
      hSep hW' _ _ (fun E=>H (F.injective E))⟩

theorem pratt_attach_description_coeff (Q j k : ℕ) (l : List (List ℕ))
    (hu : 0≤Real.log (Q:ℝ)) (hl : l.length=k)
    (hK : ∀ w∈l,∀ n ≤ w.length,
      ((primePathForm (w.take n)).1:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧
      ((primePathForm (w.take n)).2:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3))
    (i : Fin ((j+1)*k+1)) :
    ((prattAttachDescription j k l i).1:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧
      ((prattAttachDescription j k l i).2:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) := by
  let w := prattAttachWordArray l k
  let F := (prattAttachTupleIndex j k).symm
  change ((primePathForm (prattAttachTuplePrefix w (F i))).1:ℝ)≤_ ∧
    ((primePathForm (prattAttachTuplePrefix w (F i))).2:ℝ)≤_
  cases hd : F i with
  | none =>
    simp [prattAttachTuplePrefix,primePathForm,Real.one_le_exp (pow_nonneg hu _), (Real.exp_pos _).le]
  | some d =>
    by_cases he : d.2.val+1≤(w d.1).length
    · exact hK _ (pratt_attach_wordArray_mem l k hl d.1) _ he
    · dsimp only [prattAttachTuplePrefix]
      rw [List.take_of_length_le (by omega : (w d.1).length≤d.2.val+1)]
      have HH := hK _ (pratt_attach_wordArray_mem l k hl d.1) _ le_rfl
      rwa [List.take_length] at HH

#print axioms pratt_attach_description_realized
#print axioms pratt_attach_description_coeff
end
end Pratt
