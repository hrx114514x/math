import Suite.PrattV40QuantitativeSourceUpperGoodAbsence
import Suite.PrattV40QuantitativeFixedLongHeightWordTwo

namespace QuantitativePratt
open Classical
noncomputable section

def sourceTypicalHeightTop (T Y H J M : ℕ) (E : Finset ℕ) (G : ℕ→Prop) : Finset ℕ :=
  Pratt.prattExceptionalTop M E G ∪ Pratt.prattDeepGoodTop Y J M G ∪
    Pratt.prattExceptionalTop M (sourceMiddleLastLabels T Y H) G

theorem source_full_height_top_cover (T Y H J M p : ℕ) (hT : 2≤T) (hY : 3≤Y)
    (hp : p.Prime) (hpM : p≤M) (E : Finset ℕ) (G : ℕ→Prop)
    (hG : ∀ (r : ℕ), G r → r.Prime ∧ r ≤ M)
    (hE : ∀ r, Y ≤ r → r ≤ M → r.Prime → ¬G r → r ∈ E)
    (hHeight : Nat.log 2 T+H+J+2 < Pratt.height p) :
    p∈sourceTypicalHeightTop T Y H J M E G := by
  obtain ⟨w,W,hEnd,hLen⟩:=source_height_word_from_two p hp
  by_contra hNo
  have hNoUpper : p∉Pratt.prattExceptionalTop M E G :=
    fun h=>hNo (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hNoDeep : p∉Pratt.prattDeepGoodTop Y J M G :=
    fun h=>hNo (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hNoMid : p∉Pratt.prattExceptionalTop M (sourceMiddleLastLabels T Y H) G :=
    fun h=>hNo (Finset.mem_union_right _ h)
  by_cases hSmall : p<Y
  · have hpMid : p∉sourceMiddleLastLabels T Y H :=
      fun h=>hNoMid (Finset.mem_union_left _ h)
    have Hlen := source_word_below_Y_length_of_not_red T Y H hT w W (hEnd.symm ▸ hSmall.le)
      (hEnd.symm ▸ hpMid)
    omega
  · have hHigh : Y≤Pratt.readPrimePath 2 w := by rw [hEnd]; omega
    obtain ⟨j,⟨hj,hLo,hHi⟩,_⟩ := Pratt.pratt_actual_cut_crossing (Y:=Y) W (by omega) hHigh
    let r := Pratt.readPrimePath 2 (w.take j)
    have hN : (w.drop j).length≠0 := by rw [List.length_drop]; omega
    cases hD : w.drop j with
    | nil => simp [hD] at hN
    | cons m v =>
      have hSplit : w=w.take j++m::v := by
        conv_lhs => rw [←List.take_append_drop j w]
        rw [hD]
      have hDrop : w.drop (j+1)=v := by
        have H := congrArg (List.drop 1) hD
        simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero,Nat.add_comm] using H
      have hTake : w.take (j+1)=w.take j++[m] := by
        rw [List.take_add,hD]
        simp
      have HR : Pratt.readPrimePath 2 (w.take (j+1))=m*r+1 := by
        rw [hTake,Pratt.readPrimePath_append]
        rfl
      obtain ⟨_,hUpper,hEq,_⟩:=Pratt.pratt_exact_word_cut W (j+1) (by omega)
      obtain ⟨hLower,_,_,_⟩:=Pratt.pratt_exact_word_cut W j (by omega)
      rw [hDrop,HR] at hUpper hEq
      have hUpperY : Pratt.cutoffPrimeWord Y (m*r+1) v := by
        refine ⟨hUpper.1,fun i hi=>⟨?_,(hUpper.2 i hi).2⟩⟩
        have H := Pratt.pratt_read_prefix_monotone hUpper (Nat.zero_le i)
        have HQ : Y≤m*r+1 := HR ▸ hHi
        exact HQ.trans H
      have hEnd' : Pratt.readPrimePath (m*r+1) v=p := hEq.trans hEnd
      have hNo' : Pratt.readPrimePath (m*r+1) v∉Pratt.prattExceptionalTop M E G := hEnd'.symm ▸ hNoUpper
      have HG := source_upper_path_good_of_not_exceptions Y M _ hY v hUpperY (hEnd'.symm ▸ hpM)
        G E hG hE hNo'
      have hGStart : G (m*r+1) := HG.2 0 (by simp)
      have hV : v.length<J := by
        by_contra! hv
        have hQ : Y≤m*r+1 := HR ▸ hHi
        apply hNoDeep
        refine Finset.mem_biUnion.mpr ⟨m*r+1,Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hQ,(hG _ hGStart).2⟩,hGStart⟩,?_⟩
        exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Pratt.pratt_finite_good_word_mem hG HG,hv⟩,hEnd'⟩
      have hRNot : r∉sourceMiddleLastLabels T Y H := by
        intro hRed
        apply hNoMid
        have hm : 1≤m := W.1 m (by rw [hSplit]; exact List.mem_append_right _ List.mem_cons_self)
        have hrP : r.Prime := (W.2 j hj.le).2
        have hmM : m≤M := by
          have H' := Nat.le_mul_of_pos_right m hrP.pos
          exact H'.trans ((Nat.le_add_right _ _).trans (hG _ hGStart).2)
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,hRed,?_⟩)
        refine Finset.mem_biUnion.mpr ⟨m,Finset.mem_Icc.mpr ⟨hm,hmM⟩,?_⟩
        rw [if_pos hGStart]
        exact Finset.mem_image.mpr ⟨v,Pratt.pratt_finite_good_word_mem hG HG,hEnd'⟩
      have hJ := source_word_below_Y_length_of_not_red T Y H hT (w.take j) hLower hLo.le hRNot
      have hWL : w.length=j+1+v.length := by
        have hPre := List.length_take_of_le hj.le
        conv_lhs => rw [hSplit,List.length_append,List.length_cons,hPre]
        omega
      rw [List.length_take_of_le hj.le] at hJ
      omega

#print axioms source_full_height_top_cover
end
end QuantitativePratt
