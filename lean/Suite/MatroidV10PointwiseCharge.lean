import Suite.MatroidV10ActualEqSix
import Suite.MatroidV10StructuredDecomposition

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E] [Fintype E] [Fintype C] [Nonempty C]

theorem pointwise_actual_matroid_charge
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q x : E → ℝ)
    (hx : x ∈ commonRankSet r) (hq : ∀ e, 0 < q e)
    (S I : Finset E) (hS : commonRankIndependent r S)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S)
    (c₀ c₁ : C) (hc : c₀ ≠ c₁) (hk : 1 < Fintype.card C)
    (n : C → ℕ) (part : ∀ c, E → Fin (n c+1))
    (localRank : ∀ c, Fin (n c+1) → Finset E → ℕ)
    (hd : ∀ c A, r c A = ∑ b : Fin (n c+1), localRank c b (A.filter (fun e => part c e=b)))
    (h0 : ∀ c b, localRank c b ∅ = 0) (hcard : ∀ c b F, localRank c b F ≤ F.card)
    (hsimple : ∀ c f, f ∉ I → ∀ F : Finset E,
      (∀ a ∈ F, part c a = part c f) → localRank c (part c f) F ≤ 1) :
    let d := (Fintype.card C : ℝ)-1
    let cover := fun (_ : Unit) c => actualRankClosure (r c) S
    (∑ e : E, x e) ≤ d * S.card +
      (∑ e ∈ S, if e ∈ I then 1-d*x e else 0) + closureSlack x (fun _ : Unit => S) cover () +
      duplicateMass x (fun _ : Unit => S) cover () + cheapParallelLoad r q x S := by
  classical
  dsimp only
  let k := (Fintype.card C : ℝ)
  let d := k-1
  let cover := fun (_ : Unit) c => actualRankClosure (r c) S
  let J := S ∩ I
  let slack := closureSlack x (fun _ : Unit => S) cover ()
  obtain ⟨kept,hpivot,hk',hOmit⟩ := select_actual_pivot_groups r hr q hq S I hS hopt
    n part localRank hd h0 hcard hsimple
  have hCov := actual_pivot_group_coverage r hr q x hx.1 hq S I hS hopt kept
    (fun e f h => (hk' e f h).1) hOmit
  have hGrp := actual_groups_bound_with_closure_slack r hr q x hq hx.1 hx.2 S I hS hopt c₀ c₁ hc hk kept hk'
  have hdc : ((Fintype.card C-1 : ℕ):ℝ) = d := by
    dsimp [d,k]
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card C), Nat.cast_one]
  rw [hdc] at hGrp
  have hslack : (∑ c : C, ((S.card : ℝ)-rankLoad x (actualRankClosure (r c) S))) = slack := by
    simp [slack,closureSlack,cover,Finset.sum_sub_distrib,rankLoad,nsmul_eq_mul]
  rw [hslack] at hGrp
  have hJ (c : C) : rankLoad x (actualRankClosure (r c) J) ≤ J.card := by
    have hInd := independent_rank_subsets (r c) (hr.cardLe c) (hr.step c) S J
      Finset.inter_subset_left (hS c)
    have hfeas := hx.2 c (actualRankClosure (r c) J)
    rw [actualRankClosure_rank (r c) (hr.mono c) (hr.submod c) J,hInd] at hfeas
    exact hfeas
  have hExc := exceptional_closure_union x hx.1 J (fun c => actualRankClosure (r c) J)
    (fun c => subset_actualRankClosure (r c) J) hJ
  change rankLoad x (exceptionCover r S I) ≤ k*J.card-d*rankLoad x J at hExc
  have hCard : ((S \ I).card : ℝ) + (J.card : ℝ) = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter S I
  have hMask : (∑ e ∈ S, if e∈I then 1-d*x e else 0) = J.card-d*rankLoad x J := by
    rw [← Finset.sum_filter]
    have hEq : S.filter (fun e => e∈I) = J := by ext e; simp [J]
    rw [hEq,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
    simp [rankLoad]
  have hParts : k*J.card-d*rankLoad x J + ((S \ I).card : ℝ)*d =
      d * S.card + (∑ e ∈ S, if e∈I then 1-d*x e else 0) := by
    rw [hMask,← hCard]
    dsimp [d]
    ring
  change rankLoad x Finset.univ ≤ d * S.card +
    (∑ e ∈ S, if e∈I then 1-d*x e else 0) + slack +
    duplicateMass x (fun _ : Unit => S) cover () + cheapParallelLoad r q x S
  linarith only [hParts,hExc,hGrp,hCov]

#print axioms pointwise_actual_matroid_charge
end
end MatroidBounds
