import Suite.RankV10ExteriorKoszulFockGradedSurj
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
namespace PPTRank
open scoped BigOperators

def koszulCoordinateUnit {I R : Type*} [DecidableEq I] [CommRing R] (i : I) : I→R :=
  fun j => if j=i then 1 else 0

/-- Actual ordered wedge of the coordinate units in a finite subset. -/
def exteriorKoszulSortedMonomial {I R : Type*} [LinearOrder I] [CommRing R] (S : Finset I) :
    ExteriorAlgebra R (I→R) :=
  ((S.sort (·≤·)).map (fun i => ExteriorAlgebra.ι R (koszulCoordinateUnit i))).prod

theorem exteriorKoszulSortedMonomial_insert_min
    {I R : Type*} [LinearOrder I] [CommRing R]
    (i : I) (S : Finset I) (hi : i∉S) (hmin : ∀ j∈S,i≤j) :
    exteriorKoszulSortedMonomial (R:=R) (insert i S) =
      ExteriorAlgebra.ι R (koszulCoordinateUnit i)*exteriorKoszulSortedMonomial S := by
  unfold exteriorKoszulSortedMonomial
  rw [Finset.sort_insert (r:=(·≤·)) hmin hi]
  rfl

private theorem exteriorKoszulCount_insert {I : Type*} [LinearOrder I]
    (S : Finset I) {i a : I} (ha : a∉S) (hlt : a < i) :
    cechPrecedingCount (insert a S) i = cechPrecedingCount S i+1 := by
  classical
  unfold cechPrecedingCount
  have H : (insert a S).filter (fun x => x < i)=insert a (S.filter (fun x=>x < i)) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨rfl|h,h'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h,h'⟩
    · rintro (rfl|⟨h,h'⟩)
      · exact ⟨Or.inl rfl,hlt⟩
      · exact ⟨Or.inr h,h'⟩
  rw [H,Finset.card_insert_of_not_mem]
  exact fun hm => ha (Finset.mem_filter.mp hm).1

theorem exteriorKoszulCount_insert_least {I : Type*} [LinearOrder I]
    (S : Finset I) (i : I) (hmin : ∀ j∈S,i≤j) :
    cechPrecedingCount (insert i S) i=0 := by
  classical
  unfold cechPrecedingCount
  have H : (insert i S).filter (fun x => x < i)=∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact (lt_irrefl _ hl)
    · exact (not_lt_of_ge (hmin x hm)) hl
  rw [H,Finset.card_empty]

/-- Sorting one new generator gives exactly the sign used in the
finite weighted Koszul complex, and a repeated generator gives zero. -/
theorem exterior_koszul_coordinate_multiplication_sorted
    {I R : Type*} [LinearOrder I] [CommRing R] (i : I) (S : Finset I) :
    ExteriorAlgebra.ι R (koszulCoordinateUnit i)*exteriorKoszulSortedMonomial S =
      if i∈S then 0 else
        (-1:R)^(cechPrecedingCount (insert i S) i) • exteriorKoszulSortedMonomial (insert i S) := by
  classical
  refine Finset.strongInductionOn S ?_
  intro S ih
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    let U := S.erase a
    have ha : a∈S := Finset.min'_mem _ _
    have hMin (j : I) (hj : j∈S) : a≤j := Finset.min'_le _ j hj
    have hU : U ⊂ S := Finset.erase_ssubset ha
    have haU : a∉U := Finset.not_mem_erase _ _
    have hSU : insert a U=S := Finset.insert_erase ha
    have hMon : exteriorKoszulSortedMonomial (R:=R) S=
        ExteriorAlgebra.ι R (koszulCoordinateUnit a)*exteriorKoszulSortedMonomial U := by
      rw [←hSU,exteriorKoszulSortedMonomial_insert_min a U haU]
      intro j hj
      exact hMin j (Finset.mem_of_mem_erase hj)
    rcases lt_trichotomy i a with h|h|h
    · have hNot : i∉S := fun H => (not_lt_of_ge (hMin i H)) h
      have hmin (j : I) (hj : j∈S) : i≤j := h.le.trans (hMin j hj)
      rw [if_neg hNot,exteriorKoszulCount_insert_least S i hmin,pow_zero,one_smul,
        exteriorKoszulSortedMonomial_insert_min i S hNot hmin]
    · subst i
      rw [if_pos ha,hMon,←mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul]
    · have hAnti : ExteriorAlgebra.ι R (koszulCoordinateUnit i)*
          ExteriorAlgebra.ι R (koszulCoordinateUnit a) =
        -(ExteriorAlgebra.ι R (koszulCoordinateUnit a)*ExteriorAlgebra.ι R (koszulCoordinateUnit i)) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R:=R) (koszulCoordinateUnit (R:=R) i) (koszulCoordinateUnit (R:=R) a))
      rw [hMon,←mul_assoc,hAnti,neg_mul,mul_assoc,ih U hU]
      by_cases hiU : i∈U
      · have hiS := Finset.mem_of_mem_erase hiU
        rw [if_pos hiU,if_pos hiS,mul_zero,neg_zero]
      · have hiS : i∉S := by
          intro h'
          exact hiU (Finset.mem_erase.mpr ⟨Ne.symm h.ne,h'⟩)
        have haIU : a∉insert i U := fun H =>
          (Finset.mem_insert.mp H).elim h.ne haU
        have hIU : insert a (insert i U)=insert i S := by
          rw [Finset.insert_comm,hSU]
        have hMinIU (j : I) (hj : j∈insert i U) : a≤j := by
          rcases Finset.mem_insert.mp hj with rfl|hj
          · exact h.le
          · exact hMin j (Finset.mem_of_mem_erase hj)
        have hCount := exteriorKoszulCount_insert (insert i U) haIU h
        rw [hIU] at hCount
        rw [if_neg hiU,if_neg hiS,hCount,pow_succ,mul_neg_one,neg_smul,←hIU,
          exteriorKoszulSortedMonomial_insert_min a (insert i U) haIU hMinIU,
          mul_smul_comm]
  · have h0 : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    simp [exteriorKoszulSortedMonomial,cechPrecedingCount,Finset.filter_singleton]

#print axioms exterior_koszul_coordinate_multiplication_sorted
end PPTRank
