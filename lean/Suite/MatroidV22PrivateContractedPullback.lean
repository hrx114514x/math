import Suite.MatroidV22PrivateForcedParallelZero

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V C : Type} [DecidableEq E] [DecidableEq V]

/-- Fixed original parallel representatives preserve even rank after an
arbitrary common contraction; the original proof may contract labels
outside the support of all the slot families. -/
theorem private_original_parallel_rank_with_context
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (c : C)
    (rep : E → E) (hPar : ∀ e,r c {e,rep e}≤1) (S J : Finset E) :
    r c (S∪J)=r c (S.image rep∪J) := by
  classical
  revert J
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    intro J
    have hLeft : insert e S∪J=insert e (S∪J) := by ext v; simp [or_assoc]
    have hRight : insert (rep e) (S.image rep)∪J=S.image rep∪insert (rep e) J := by
      ext v; simp only [Finset.mem_union,Finset.mem_insert]; tauto
    have hMid : insert (rep e) (S∪J)=S∪insert (rep e) J := by
      ext v; simp only [Finset.mem_union,Finset.mem_insert]; tauto
    rw [hLeft,Finset.image_insert,hRight,← ih,← hMid]
    exact parallel_insert_rank_eq (r c) (hr.mono c) (hr.submod c)
      e (rep e) (hr.singleton c e) (hr.singleton c (rep e)) (hPar e) (S∪J)

/-- Verify the original independence certificate after adjoining the
entire prescribed set to a collection of residual independent slots. -/
theorem private_extend_with_original_rank_certificate
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (slot : C → E → V)
    (rep : C → V → E) (hPar : ∀ c e,r c {e,rep c (slot c e)}≤1)
    (J S : Finset E) (hJS : Disjoint S J) (hJ : ∀ c,r c J=J.card)
    (hInj : ∀ c,Set.InjOn (slot c) (↑S : Set E))
    (hR : ∀ c, finiteContractRank (r c) J ((S.image (slot c)).image (rep c))=(S.image (slot c)).card) :
    ∀ c,r c (S∪J)=(S∪J).card := by
  classical
  intro c
  have h := hR c
  unfold finiteContractRank at h
  rw [Finset.image_image] at h
  simp only [Function.comp_def] at h
  rw [(private_original_parallel_rank_with_context r hr c
    (fun e => rep c (slot c e)) (hPar c) S J).symm,Finset.card_image_of_injOn (hInj c), hJ c] at h
  have hLow : J.card≤r c (S∪J) := (hJ c).symm ▸ hr.mono c Finset.subset_union_right
  rw [Finset.card_union_of_disjoint hJS]
  omega

#print axioms private_original_parallel_rank_with_context
#print axioms private_extend_with_original_rank_certificate
end
end MatroidBounds
