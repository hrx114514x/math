import Suite.PrattResumeLabelDivisorMasks
import Suite.PrattResumeLabelFactorWords

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Actual summed divisor-cube bound used in the high-divisor
    truncation, derived by injection into eight-factor words. -/
theorem pratt_divisor_cube_summatory (X : ℕ) :
    (∑ n∈Finset.Icc 1 X, (n.divisors.card:ℝ)^3)≤(X:ℝ)*(1+Real.log (X:ℝ))^7 := by
  classical
  letI : DecidableEq (Fin 3) := Classical.decEq _
  let T (n : ℕ) : Finset (Fin 3→{d // d∈n.divisors}) := Finset.univ
  let S := (Finset.Icc 1 X).sigma T
  let e : (Fin 3→Bool) ≃ Fin 8 :=
    Fintype.equivFinOfCardEq (by norm_num [Fintype.card_fun])
  let f (z : Σ n : ℕ,Fin 3→{d // d∈n.divisors}) : List ℕ :=
    List.ofFn (fun j=>prattDivisorMaskPieces z.1 z.2 (e.symm j))
  have hProd (z : Σ n : ℕ,Fin 3→{d // d∈n.divisors}) (hz : z∈S) : (f z).prod=z.1 := by
    have hn : 0<z.1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hz).1).1
    unfold f
    rw [List.prod_ofFn, e.symm.prod_comp]
    exact pratt_divisor_mask_pieces_prod z.1 hn z.2
  have hInj : Set.InjOn f (S:Set (Σ n : ℕ,Fin 3→{d // d∈n.divisors})) := by
    intro a ha b hb Eq
    cases a with
    | mk an ad =>
      cases b with
      | mk bn bd =>
        have HE := congrArg List.prod Eq
        rw [hProd _ ha,hProd _ hb] at HE
        change an=bn at HE
        subst bn
        have hn : 0<an := (Finset.mem_Icc.mp (Finset.mem_sigma.mp ha).1).1
        have Eq' := List.ofFn_injective Eq
        have E : prattDivisorMaskPieces an ad = prattDivisorMaskPieces an bd := by
          funext m
          have H := congrFun Eq' (e m)
          simpa [Equiv.symm_apply_apply] using H
        exact congrArg (Sigma.mk an) (pratt_divisor_mask_pieces_injective an hn E)
  have hSub : S.image f⊆prattFactProductWords 8 X := by
    intro w hw
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hw
    have Hlen : (f z).length=8 := by simp [f]
    rw [←Hlen]
    apply pratt_fact_product_word_mem
    · intro m hm
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hm
      exact pratt_divisor_mask_pieces_pos _ _ _
    · exact (hProd z hz).le.trans (Finset.mem_Icc.mp (Finset.mem_sigma.mp hz).1).2
  have hCard : ((S.image f).card:ℝ)≤(prattFactProductWords 8 X).card := by exact_mod_cast Finset.card_le_card hSub
  rw [Finset.card_image_of_injOn hInj] at hCard
  have HS : (S.card:ℝ)=(∑ n∈Finset.Icc 1 X, (n.divisors.card:ℝ)^3) := by
    unfold S
    rw [Finset.card_sigma,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro n hn
    simp [T,Fintype.card_fun]
  rw [HS] at hCard
  exact hCard.trans (pratt_fact_product_card_bound 7 X)

#print axioms pratt_divisor_cube_summatory
end
end Pratt
