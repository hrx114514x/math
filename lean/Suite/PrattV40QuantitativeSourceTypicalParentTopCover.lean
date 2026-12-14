import Suite.PrattV40QuantitativeSourceRawMiddleRecipients
import Suite.PrattV40QuantitativeSourceUpperGoodAbsence
import Suite.PrattV40QuantitativeSourceCarmichaelActualRecipients

namespace QuantitativePratt
open Classical
noncomputable section

def sourceProperPowerUpperTop (W T Y M : ℕ) (E : Finset ℕ) (G : ℕ→Prop) : Finset ℕ :=
  let Parents := sourcePowerBadParent W M
  let Q := Parents.filter (fun r=>T<r ∧ r≤Y)
  let Red := sourceRawMiddleRecipients Q Y
  Pratt.prattExceptionalTop M E G ∪
    Pratt.prattExceptionalTop M (Parents∪Red) G

theorem source_typical_proper_parent_top_cover
    (W T Y M p q : ℕ) (hT : 2≤T) (hY : 3≤Y) (hp : p.Prime) (hpM : p≤M)
    (hQT : T<q) (hQ : q∈sourcePowerBadParent W M)
    (hRel : Relation.ReflTransGen sourcePrimeChild p q)
    (E : Finset ℕ) (G : ℕ→Prop) (hG : ∀ (r : ℕ), G r → r.Prime ∧ r ≤ M)
    (hE : ∀ r, Y ≤ r → r ≤ M → r.Prime → ¬G r → r ∈ E) :
    p∈sourceProperPowerUpperTop W T Y M E G := by
  let Parents := sourcePowerBadParent W M
  let Q := Parents.filter (fun r=>T<r ∧ r≤Y)
  let Red := sourceRawMiddleRecipients Q Y
  let Top := Pratt.prattExceptionalTop M (Parents∪Red) G
  by_contra hNo
  have hNoUp : p∉Pratt.prattExceptionalTop M E G := fun h=>hNo (Finset.mem_union_left _ h)
  have hNoTop : p∉Top := fun h=>hNo (Finset.mem_union_right _ h)
  have H : Relation.ReflTransGen (Pratt.cutoffHighChild 2) p q := by
    clear hQT hQ
    induction hRel with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ e ih =>
      have e' : _ ∈ Pratt.children _ := e
      exact ih.tail ⟨(Pratt.child_prime e').two_le,e'⟩
  obtain ⟨u,hU⟩:=Pratt.cutoff_descendant_has_actual_word hp hp.two_le H
  obtain ⟨hU,hEnd⟩:=hU
  have hq : q.Prime := (hU.2 0 (by simp)).2
  have hStep (r m : ℕ) (v : List ℕ) (hr : r∈Parents∪Red) (hm : 1≤m) (hr0 : 0<r)
      (hY' : Y≤m*r+1) (hv : Pratt.cutoffPrimeWord 2 (m*r+1) v)
      (hVEnd : Pratt.readPrimePath (m*r+1) v=p) :
      p∈Top := by
    have hv' : Pratt.cutoffPrimeWord Y (m*r+1) v := by
      refine ⟨hv.1,fun i hi=>⟨hY'.trans (Pratt.pratt_read_prefix_monotone hv (Nat.zero_le i)),(hv.2 i hi).2⟩⟩
    have hGood := source_upper_path_good_of_not_exceptions Y M _ hY v hv' (hVEnd.symm ▸ hpM)
      G E hG hE (hVEnd.symm ▸ hNoUp)
    have hStart : G (m*r+1) := hGood.2 0 (by simp)
    have hmM : m≤M := ((Nat.le_mul_of_pos_right _ hr0).trans (Nat.le_add_right _ _)).trans (hG _ hStart).2
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_biUnion.mpr ⟨m,Finset.mem_Icc.mpr ⟨hm,hmM⟩,?_⟩⟩
    rw [if_pos hStart]
    exact Finset.mem_image.mpr ⟨v,Pratt.pratt_finite_good_word_mem hG hGood,hVEnd⟩
  by_cases hQY : Y≤q
  · cases u with
    | nil =>
      have hEq : q=p := hEnd
      exact hNoTop (Finset.mem_union_left _ (Finset.mem_union_left _ (hEq ▸ hQ)))
    | cons m v =>
      have hm : 0<m := hU.1 m List.mem_cons_self
      have hInc : q≤m*q+1 := by
        have H := Nat.mul_le_mul_right q (show 1≤m by omega)
        rw [Nat.one_mul] at H
        omega
      have hTail : Pratt.cutoffPrimeWord 2 (m*q+1) v :=
        ⟨fun n hn=>hU.1 n (List.mem_cons_of_mem _ hn),fun i hi=>hU.2 (i+1) (by simp; omega)⟩
      exact hNoTop (hStep q m v (Finset.mem_union_left _ hQ) hm hq.pos (hQY.trans hInc) hTail hEnd)
  · have hqQ : q∈Q := Finset.mem_filter.mpr ⟨hQ,hQT,(le_of_not_ge hQY)⟩
    by_cases hpY : p<Y
    · have hW := source_all_positive_prime_word_gt_two q (by omega) u
        hU.1 (fun i hi=>(hU.2 i hi).2)
      have hR := source_raw_middle_recipient_mem Q Y q hq hqQ u hW
        (fun i hi=>(hU.2 i hi).2) (hEnd.symm ▸ hpY.le)
      exact hNoTop (Finset.mem_union_left _ (Finset.mem_union_right _ (hEnd ▸ hR)))
    · obtain ⟨j,⟨hj,hLo,hHi⟩,_⟩:=Pratt.pratt_actual_cut_crossing (Y:=Y) hU (by omega) (hEnd.symm ▸ (le_of_not_gt hpY))
      let r := Pratt.readPrimePath q (u.take j)
      have hN : (u.drop j).length≠0 := by rw [List.length_drop]; omega
      cases hD : u.drop j with
      | nil => simp [hD] at hN
      | cons m v =>
        have hSplit : u=u.take j++m::v := by
          conv_lhs => rw [←List.take_append_drop j u]
          rw [hD]
        have hDrop : u.drop (j+1)=v := by
          have H := congrArg (List.drop 1) hD
          simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero,Nat.add_comm] using H
        have hTake : u.take (j+1)=u.take j++[m] := by
          rw [List.take_add,hD]
          simp
        have HR : Pratt.readPrimePath q (u.take (j+1))=m*r+1 := by
          rw [hTake,Pratt.readPrimePath_append]
          rfl
        obtain ⟨_,hUpper,hEq,_⟩:=Pratt.pratt_exact_word_cut hU (j+1) (by omega)
        obtain ⟨hLower,_,_,_⟩:=Pratt.pratt_exact_word_cut hU j (by omega)
        rw [hDrop,HR] at hUpper hEq
        have hM := source_all_positive_prime_word_gt_two q (by omega) (u.take j)
          hLower.1 (fun i hi=>(hLower.2 i hi).2)
        have hR := source_raw_middle_recipient_mem Q Y q hq hqQ (u.take j) hM
          (fun i hi=>(hLower.2 i hi).2) hLo.le
        have hrP : r.Prime := (hU.2 _ hj.le).2
        have hm : 0<m := hU.1 m (by rw [hSplit]; exact List.mem_append_right _ List.mem_cons_self)
        exact hNoTop (hStep r m v (Finset.mem_union_right _ hR) hm hrP.pos
          (HR ▸ hHi) hUpper (hEq.trans hEnd))

#print axioms source_typical_proper_parent_top_cover
end
end QuantitativePratt
