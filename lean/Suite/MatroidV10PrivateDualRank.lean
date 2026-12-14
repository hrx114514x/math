import Suite.MatroidV10RefinementRealized

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E : Type} [Fintype E] [DecidableEq E]

def finiteDualRank (r : Finset E → ℕ) (A : Finset E) : ℕ :=
  A.card + r (Finset.univ \ A)-r Finset.univ

theorem finite_dual_rank_axioms (r : Finset E → ℕ)
    (h0 : r ∅=0) (hCard : ∀ F, r F≤F.card)
    (hMono : ∀ ⦃F G⦄, F⊆G → r F≤r G)
    (hSub : ∀ F G, r (F∪G)+r (F∩G)≤r F+r G) :
    (∀ A, finiteDualRank r A + r Finset.univ = A.card+r (Finset.univ\A)) ∧
    finiteDualRank r ∅=0 ∧ (∀ A, finiteDualRank r A≤A.card) ∧
    (∀ ⦃A B⦄, A⊆B → finiteDualRank r A ≤ finiteDualRank r B) ∧
    (∀ A B, finiteDualRank r (A∪B)+finiteDualRank r (A∩B)≤finiteDualRank r A+finiteDualRank r B) := by
  classical
  let U : Finset E := Finset.univ
  have hStep (A : Finset E) (e : E) : r (insert e A)≤r A+1 := by
    have hh := hSub A {e}
    have hS : r {e}≤1 := by simpa using hCard {e}
    have hU : A∪{e}=insert e A := by ext a; simp [or_comm]
    rw [hU] at hh
    omega
  have hV (A : Finset E) : finiteDualRank r A+r U=A.card+r (U\A) := by
    have h := rank_le_rank_add_card_extra r hStep (U\A) A
    have hu : (U\A)∪A=U := by ext e; simp [U]
    rw [hu] at h
    unfold finiteDualRank U at *
    omega
  refine ⟨hV,by simp [finiteDualRank],?_,?_,?_⟩
  · intro A
    have h : r (U\A) ≤ r U := hMono (Finset.subset_univ (U\A))
    have hv := hV A
    omega
  · intro A B hAB
    have hD := rank_le_rank_add_card_extra r hStep (U\B) (B\A)
    have hU : (U\B) ∪ (B\A) = U\A := by
      ext e
      have h : e∈A → e∈B := fun h => hAB h
      simp only [Finset.mem_union,Finset.mem_sdiff,U,Finset.mem_univ,true_and]
      tauto
    rw [hU,Finset.card_sdiff hAB] at hD
    have ha := hV A
    have hb := hV B
    have hc := Finset.card_le_card hAB
    omega
  · intro A B
    have hI : (U\A) ∩ (U\B) = U\(A∪B) := by ext e; simp [U]
    have hU : (U\A) ∪ (U\B) = U\(A∩B) := by ext e; simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff,U,Finset.mem_univ,true_and]; tauto
    have hh := hSub (U\A) (U\B)
    rw [hU,hI] at hh
    have hC := Finset.card_union_add_card_inter A B
    have h1 := hV A
    have h2 := hV B
    have h3 := hV (A∪B)
    have h4 := hV (A∩B)
    omega

theorem finite_dual_fractional_basis (r : Finset E → ℕ) (p : E → ℝ)
    (hj : r ∅=0) (hNon : ∀ e, p e≤1) (hP : ∀ A, rankLoad p A≤r A)
    (hFull : rankLoad p Finset.univ=r Finset.univ)
    (hDual : ∀ A, finiteDualRank r A+r Finset.univ=A.card+r (Finset.univ\A)) :
    let q e := 1-p e
    (∀ e, 0≤q e) ∧ (∀ A, rankLoad q A≤finiteDualRank r A) ∧
    rankLoad q Finset.univ=finiteDualRank r Finset.univ := by
  classical
  dsimp
  refine ⟨fun e => sub_nonneg.mpr (hNon e),?_,?_⟩
  · intro A
    have hframe : rankLoad p (Finset.univ\A)+rankLoad p A=rankLoad p Finset.univ :=
      Finset.sum_sdiff (Finset.subset_univ A)
    have hD : (finiteDualRank r A:ℝ)+r Finset.univ=A.card+r (Finset.univ\A) := by exact_mod_cast hDual A
    have hh := hP (Finset.univ\A)
    simp only [rankLoad,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
    change (A.card:ℝ)-rankLoad p A≤_
    linarith only [hframe,hD,hh,hFull]
  · unfold rankLoad at *
    simp only [finiteDualRank,Finset.sdiff_self,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
    have ht : r Finset.univ ≤ Fintype.card E + r ∅ := by
      have h := hDual (Finset.univ : Finset E)
      simp only [Finset.card_univ,Finset.sdiff_self] at h
      omega
    simp [hj,Nat.cast_sub (show r Finset.univ≤Fintype.card E by omega),hFull]

#print axioms finite_dual_rank_axioms
#print axioms finite_dual_fractional_basis
end
end MatroidBounds
