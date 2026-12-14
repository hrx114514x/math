import Suite.RankV10ExteriorCoordinatePartition

namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2150000

/-- In the coordinate model, component wedge vectors have the exact
2-scaled orthonormal pairing. -/
theorem actual_exterior_coordinate_wedge_pairing_orthogonality
    {I J : Type*} [Fintype I] [Fintype J]
    (n : J → ℕ) (v : ∀ j, Fin (n j) → I → ℂ)
    (hON : ∀ j a b, coordinateHermitianPairing (v j a) (v j b) = if a=b then 1 else 0)
    (hCross : ∀ i j, i ≠ j → ∀ a b : Fin (n i), ∀ c d : Fin (n j),
      coordinateHermitianPairing (v i a) (v j c) * coordinateHermitianPairing (v i b) (v j d) =
      coordinateHermitianPairing (v i a) (v j d) * coordinateHermitianPairing (v i b) (v j c))
    [DecidableEq J] :
    let P := Σ j, UpperPair (Fin (n j))
    let w (p : P) : skewCoordinateSubspace I :=
      ⟨coordinateWedge (v p.1 p.2.1.1) (v p.1 p.2.1.2),coordinate_wedge_mem_skew _ _⟩
    ∀ p q, coordinateHermitianPairing (w p : I × I → ℂ) (w q : I × I → ℂ) =
      if p=q then 2 else 0 := by
  classical
  let P := Σ j, UpperPair (Fin (n j))
  let w (p : P) : skewCoordinateSubspace I :=
    ⟨coordinateWedge (v p.1 p.2.1.1) (v p.1 p.2.1.2),coordinate_wedge_mem_skew _ _⟩
  have hW (p q : P) : coordinateHermitianPairing (w p : I × I → ℂ) (w q : I × I → ℂ) =
      (if p=q then 2 else 0) := by
    obtain ⟨i,⟨⟨a,b⟩,hab⟩⟩ := p
    obtain ⟨j,⟨⟨c,d⟩,hcd⟩⟩ := q
    change coordinateHermitianPairing (coordinateWedge (v i a) (v i b))
      (coordinateWedge (v j c) (v j d)) = _
    rw [coordinate_wedge_pairing_is_twice_cross_determinant]
    by_cases hij : i=j
    · subst j
      simp only [hON]
      have hswap : ¬(a=d ∧ b=c) := by
        rintro ⟨rfl,rfl⟩
        exact lt_asymm hab hcd
      have fswap : (if a=d then (1:ℂ) else 0) * (if b=c then 1 else 0) = 0 := by
        by_cases H : a=d
        · have H' : b ≠ c := fun h => hswap ⟨H,h⟩
          simp [H,H']
        · simp [H]
      rw [fswap,sub_zero]
      by_cases H : a=c ∧ b=d
      · obtain ⟨rfl,rfl⟩ := H
        simp
      · have hneq : (⟨i,⟨(a,b),hab⟩⟩ : P) ≠ ⟨i,⟨(c,d),hcd⟩⟩ := by
          intro h
          have he := eq_of_heq (Sigma.mk.inj_iff.mp h).2
          exact H (Prod.mk.inj (congrArg Subtype.val he))
        rw [if_neg hneq]
        by_cases H' : a=c
        · have hb : b ≠ d := fun h => H ⟨H',h⟩
          simp [H',hb]
        · simp [H']
    · have hn : (⟨i,⟨(a,b),hab⟩⟩ : P) ≠ ⟨j,⟨(c,d),hcd⟩⟩ :=
        fun h => hij (congrArg Sigma.fst h)
      simp [hCross i j hij,hn]
  exact hW

#print axioms actual_exterior_coordinate_wedge_pairing_orthogonality
end PPTRank
