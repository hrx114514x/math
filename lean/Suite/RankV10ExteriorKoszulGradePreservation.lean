import Suite.RankV10ExteriorKoszulFockGradedSurj
namespace PPTRank
open scoped BigOperators

/-- The concrete finite-subset grading agrees with exterior degrees,
without any assumption that the chosen wedge generators are independent. -/
theorem exterior_koszul_vacuum_evaluation_preserves_degree
    {I R : Type*} [LinearOrder I] [CommRing R] [NoZeroDivisors R] [CharZero R]
    (n : ℕ) (z : ExteriorAlgebra R (I→R)) (hz : z∈⋀[R]^n (I→R)) :
    ∀ s,s.card≠n→koszulVacuumEvaluation z s=0 := by
  let P (n : ℕ) : Submodule R (Finset I→R) :=
    { carrier := {a | ∀ s,s.card≠n→a s=0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb s h
        change a s+b s=0
        rw [ha _ h,hb _ h,add_zero]
      smul_mem' := by
        intro r a ha s h
        change r*a s=0
        rw [ha _ h,mul_zero] }
  have hW (k : ℕ) (u : Fin k→(I→R)) :
      koszulVacuumEvaluation (ExteriorAlgebra.ιMulti R k u) ∈ P k := by
    induction k with
    | zero =>
      rw [ExteriorAlgebra.ιMulti_zero_apply]
      intro s h
      unfold koszulVacuumEvaluation
      rw [map_one]
      change koszulSubsetDelta (R:=R) ∅ s=0
      unfold koszulSubsetDelta
      have hs : s≠(∅:Finset I) := fun hs => h (by rw [hs,Finset.card_empty])
      rw [if_neg hs]
    | succ k ih =>
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      change koszulVacuumEvaluation
        (exteriorKoszulDifferential (u 0) (ExteriorAlgebra.ιMulti R k (Matrix.vecTail u))) ∈ P (k+1)
      rw [koszul_vacuum_evaluation_commutes_with_exterior_differential]
      intro s hs
      unfold weightedKoszulDifferential
      apply Finset.sum_eq_zero
      intro i hi
      have hcard := Finset.card_erase_add_one hi
      have hNe : (s.erase i).card≠k := by omega
      have hv := ih (Matrix.vecTail u) (s.erase i) hNe
      rw [hv,mul_zero]
  have hSpan : Submodule.span R (Set.range (ExteriorAlgebra.ιMulti R n (M:=I→R))) ≤
      (P n).comap (koszulVacuumEvaluationLin (I:=I) (R:=R)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact hW _ u
  rw [ExteriorAlgebra.ιMulti_span_fixedDegree] at hSpan
  exact hSpan hz

#print axioms exterior_koszul_vacuum_evaluation_preserves_degree
end PPTRank
