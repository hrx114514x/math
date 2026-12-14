import Suite.PPTProductZerosNormalizedAntisym

namespace LeanSuite.PPTSlot
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {B : Type} [Fintype B] [LinearOrder B]
variable {r s : ℕ}

private theorem pencil_card_split (e : Fin r⊕Fin s ≃ B) : Fintype.card B=r+s := by
  simpa using (Fintype.card_congr e).symm

def pencilWedgeComplement (e : Fin r⊕Fin s ≃ B) :
    PencilWedgeIndex B r ≃ PencilWedgeIndex B s where
  toFun S := ⟨S.valᶜ,Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,by
      rw [Finset.card_compl,pencil_card_split e,(Finset.mem_powersetCard.mp S.property).2]
      omega⟩⟩
  invFun T := ⟨T.valᶜ,Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,by
      rw [Finset.card_compl,pencil_card_split e,(Finset.mem_powersetCard.mp T.property).2]
      omega⟩⟩
  left_inv S := Subtype.ext (compl_compl S.val)
  right_inv T := Subtype.ext (compl_compl T.val)

private theorem pencil_join_on_left (e : Fin r⊕Fin s ≃ B) (u : Fin r→B) (v : Fin s→B) (i : Fin r) :
    pencilJoinTensorLabels e (u,v) (e (Sum.inl i)) = u i := by
  simp [pencilJoinTensorLabels,Equiv.arrowCongr]

private theorem pencil_join_on_right (e : Fin r⊕Fin s ≃ B) (u : Fin r→B) (v : Fin s→B) (j : Fin s) :
    pencilJoinTensorLabels e (u,v) (e (Sum.inr j)) = v j := by
  simp [pencilJoinTensorLabels,Equiv.arrowCongr]

private theorem pencil_sorted_mem {n : ℕ} (S : PencilWedgeIndex B n) (i : Fin n) :
    pencilWedgeSorted S i ∈ S.val := Finset.orderEmbOfFin_mem _ _ _

theorem pencil_complement_join_bijective (e : Fin r⊕Fin s ≃ B) (S : PencilWedgeIndex B r) :
    Function.Bijective (pencilJoinTensorLabels e
      (pencilWedgeSorted S,pencilWedgeSorted (pencilWedgeComplement e S))) := by
  apply Finite.injective_iff_bijective.mp
  intro u v E
  let T := pencilWedgeComplement e S
  have E' : pencilJoinTensorLabels e (pencilWedgeSorted S,pencilWedgeSorted T) (e (e.symm u)) =
      pencilJoinTensorLabels e (pencilWedgeSorted S,pencilWedgeSorted T) (e (e.symm v)) := by simpa using E
  suffices h : e.symm u=e.symm v from e.symm.injective h
  rcases hu : e.symm u with i|i <;> rcases hv : e.symm v with j|j
  · rw [hu,hv,pencil_join_on_left,pencil_join_on_left] at E'
    exact congrArg Sum.inl ((pencilWedgeSorted S).injective E')
  · rw [hu,hv,pencil_join_on_left,pencil_join_on_right] at E'
    have hi := pencil_sorted_mem S i
    have hj := pencil_sorted_mem T j
    change pencilWedgeSorted T j ∈ S.valᶜ at hj
    rw [←E'] at hj
    exact False.elim ((Finset.mem_compl.mp hj) hi)
  · rw [hu,hv,pencil_join_on_right,pencil_join_on_left] at E'
    have hi := pencil_sorted_mem T i
    have hj := pencil_sorted_mem S j
    change pencilWedgeSorted T i ∈ S.valᶜ at hi
    rw [E'] at hi
    exact False.elim ((Finset.mem_compl.mp hi) hj)
  · rw [hu,hv,pencil_join_on_right,pencil_join_on_right] at E'
    exact congrArg Sum.inr ((pencilWedgeSorted T).injective E')

def pencilHodgeSign (e : Fin r⊕Fin s ≃ B) (S : PencilWedgeIndex B r) : ℂ :=
  pencilTensorVolume e (pencilWedgeSorted S) (pencilWedgeSorted (pencilWedgeComplement e S))

theorem pencil_hodge_sign_exact (e : Fin r⊕Fin s ≃ B) (S : PencilWedgeIndex B r) :
    pencilHodgeSign e S =
      ((Equiv.Perm.sign (Equiv.ofBijective _ (pencil_complement_join_bijective e S)):ℤ):ℂ) :=
  pencil_tensor_volume_of_bijective _ _ _ _

theorem pencil_hodge_sign_real_square (e : Fin r⊕Fin s ≃ B) (S : PencilWedgeIndex B r) :
    star (pencilHodgeSign e S)=pencilHodgeSign e S ∧ (pencilHodgeSign e S)^2=1 := by
  rw [pencil_hodge_sign_exact]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective _ (pencil_complement_join_bijective e S))) with v|v <;>
    rw [v] <;> norm_num

/-- Matrix of the actual signed complement unitary in the normalized
ordered bases: domain exterior degree s and codomain degree r. -/
def pencilComplementHodge (e : Fin r⊕Fin s ≃ B) :
    Matrix (PencilWedgeIndex B r) (PencilWedgeIndex B s) ℂ :=
  Matrix.of fun S T => if T=pencilWedgeComplement e S then pencilHodgeSign e S else 0

theorem pencil_complement_hodge_unitary (e : Fin r⊕Fin s ≃ B) :
    (pencilComplementHodge e)ᴴ * pencilComplementHodge e = 1 ∧
      pencilComplementHodge e * (pencilComplementHodge e)ᴴ = 1 := by
  classical
  let c := pencilWedgeComplement e
  constructor
  · ext T U
    simp only [pencilComplementHodge,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Matrix.one_apply]
    rw [Finset.sum_eq_single (c.symm T)]
    · have E : pencilWedgeComplement e (c.symm T) = T := c.apply_symm_apply T
      have Q := pencil_hodge_sign_real_square e (c.symm T)
      simp only [E,if_pos rfl,Q.1]
      by_cases h : T=U
      · subst U
        simp only [if_true,if_pos rfl]
        change star (pencilHodgeSign e (c.symm T)) * pencilHodgeSign e (c.symm T) = 1
        rw [Q.1,←pow_two,Q.2]
      · have h' : U≠T := Ne.symm h
        simp [h,h']
    · intro S _ hn
      have neq : T≠pencilWedgeComplement e S := fun h=>hn (c.injective (h.symm.trans (c.apply_symm_apply T).symm))
      simp [neq]
    · simp
  · ext S T
    simp only [pencilComplementHodge,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Matrix.one_apply]
    rw [Finset.sum_eq_single (c S)]
    · change (if c S=c S then pencilHodgeSign e S else 0) *
        star (if c S=c T then pencilHodgeSign e T else 0) = _
      by_cases h : S=T
      · subst T
        have Q := pencil_hodge_sign_real_square e S
        simpa [Q.1,pow_two] using Q.2
      · simp [h,c.injective.ne h]
    · intro U _ hn
      change (if U=c S then pencilHodgeSign e S else 0) * _ = 0
      simp [hn]
    · simp

theorem pencil_complement_hodge_eq_sorted_volume (e : Fin r⊕Fin s ≃ B)
    (S : PencilWedgeIndex B r) (T : PencilWedgeIndex B s) :
    pencilComplementHodge e S T = pencilTensorVolume e (pencilWedgeSorted S) (pencilWedgeSorted T) := by
  by_cases h : T=pencilWedgeComplement e S
  · subst T
    simp [pencilComplementHodge,pencilHodgeSign]
  · simp only [pencilComplementHodge,Matrix.of_apply,if_neg h]
    symm
    apply pencil_tensor_volume_of_repeated
    intro inj
    have inc : T.val ⊆ (pencilWedgeComplement e S).val := by
      intro x hx
      change x ∈ S.valᶜ
      rw [Finset.mem_compl]
      intro hS
      have l : x ∈ Set.range (pencilWedgeSorted S) := by
        rw [show Set.range (pencilWedgeSorted S)=(S.val:Set B) from Finset.range_orderEmbOfFin _ _]
        exact hS
      have rr : x ∈ Set.range (pencilWedgeSorted T) := by
        rw [show Set.range (pencilWedgeSorted T)=(T.val:Set B) from Finset.range_orderEmbOfFin _ _]
        exact hx
      obtain ⟨i,hi⟩ := l
      obtain ⟨j,hj⟩ := rr
      have E : pencilJoinTensorLabels e (pencilWedgeSorted S,pencilWedgeSorted T) (e (Sum.inl i)) =
          pencilJoinTensorLabels e (pencilWedgeSorted S,pencilWedgeSorted T) (e (Sum.inr j)) := by
        rw [pencil_join_on_left,pencil_join_on_right,hi,hj]
      exact Sum.noConfusion (e.injective (inj E))
    apply h
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le inc
    rw [(Finset.mem_powersetCard.mp T.property).2,
      (Finset.mem_powersetCard.mp (pencilWedgeComplement e S).property).2]

#print axioms pencil_complement_hodge_unitary
#print axioms pencil_complement_hodge_eq_sorted_volume
end
end LeanSuite.PPTSlot
