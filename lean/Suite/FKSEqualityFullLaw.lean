import Suite.FKSEqualityFullFace

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def pointMatchingLaw (m : Finset E) (t : Finset E) : ℝ := if t=m then 1 else 0

theorem pointMatchingLaw_law (ed : E → Finset V) (m : Finset E) (hm : Matching ed m) :
    Law ed (pointMatchingLaw m) := by
  classical
  refine ⟨fun t => by by_cases H : t=m <;> simp [pointMatchingLaw,H],by simp [pointMatchingLaw],?_⟩
  intro t ht
  by_cases H : t=m
  · rwa [H]
  · simp [pointMatchingLaw,H] at ht

theorem pointMatchingLaw_marginal (m : Finset E) (e : E) :
    marginal (pointMatchingLaw m) e = indicatorReal m e := by
  classical
  have H (t : Finset E) : (if e∈t then pointMatchingLaw m t else 0) =
      if t=m then indicatorReal m e else 0 := by
    by_cases h : t=m
    · subst t
      simp [pointMatchingLaw,indicatorReal]
    · simp [pointMatchingLaw,h]
  simp [marginal,H]

theorem law_add_scaled (ed : E → Finset V) (p q : Finset E → ℝ) (hp : Law ed p) (hq : Law ed q)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    Law ed (fun m => a*p m+b*q m) := by
  refine ⟨fun m => add_nonneg (mul_nonneg ha (hp.1 m)) (mul_nonneg hb (hq.1 m)),?_,?_⟩
  · simp only [Finset.sum_add_distrib,← Finset.mul_sum,hp.2.1,hq.2.1,mul_one,hab]
  · intro m H
    classical
    by_cases hM : Matching ed m
    · exact hM
    · have H0 := le_antisymm (le_of_not_gt (fun H => hM (hp.2.2 m H))) (hp.1 m)
      have H1 := le_antisymm (le_of_not_gt (fun H => hM (hq.2.2 m H))) (hq.1 m)
      simp [H0,H1] at H

theorem marginal_add_scaled (p q : Finset E → ℝ) (a b : ℝ) (e : E) :
    marginal (fun m => a*p m+b*q m) e = a*marginal p e+b*marginal q e := by
  unfold marginal
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases H : e∈m <;> simp [H]

theorem allowed_matching_positive_law (ed : E → Finset V) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x)
    (m : Finset E) (hm : Matching ed m) (hM : indicatorReal m∈supportedPrescribedFace ed x) :
    ∃ r, Law ed r ∧ (∀ e, marginal r e=edgeMass ed x e) ∧ 0 < r m := by
  classical
  obtain ⟨q,hq,⟨a,b,ha,hb,hab,hQ⟩⟩ :=
    supportedPrescribedFace_reverse_open_segment ed x he hx (indicatorReal m) hM
  obtain ⟨r,hr,hmarg⟩ := hq
  let P := pointMatchingLaw m
  refine ⟨fun t => a*P t+b*r t,law_add_scaled ed P r (pointMatchingLaw_law ed m hm) hr
    a b ha.le hb.le hab,fun e => ?_,?_⟩
  · rw [marginal_add_scaled,pointMatchingLaw_marginal,hmarg]
    exact congrFun hQ e
  · change 0 < a*P m+b*r m
    rw [show P m=1 by simp [P,pointMatchingLaw],mul_one]
    exact add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le (hr.1 m))

/-- A single exact FKS law is strictly positive on every permitted
    face matching, simultaneously. No nonempty-special-set premise. -/
theorem all_allowed_matchings_one_law (ed : E → Finset V) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x) :
    ∃ r, Law ed r ∧ (∀ e, marginal r e=edgeMass ed x e) ∧
      ∀ m, Matching ed m → indicatorReal m∈supportedPrescribedFace ed x → 0 < r m := by
  classical
  have H (m : Finset E) :
      ∃ r, Law ed r ∧ (∀ e, marginal r e=edgeMass ed x e) ∧
        (Matching ed m → indicatorReal m∈supportedPrescribedFace ed x → 0 < r m) := by
    by_cases h : Matching ed m ∧ indicatorReal m∈supportedPrescribedFace ed x
    · obtain ⟨r,hr,hm,hrm⟩ := allowed_matching_positive_law ed x he hx m h.1 h.2
      exact ⟨r,hr,hm,fun _ _ => hrm⟩
    · obtain ⟨r,hr,hm⟩ := general_nonuniform_FKS ed he x hx
      exact ⟨r,hr,hm,fun hm hM => (h ⟨hm,hM⟩).elim⟩
  choose P hP hMarg hPos using H
  let N : ℝ := Fintype.card (Finset E)
  have hN : 0 < N := by
    haveI : Nonempty (Finset E) := ⟨∅⟩
    change (0:ℝ) < (Fintype.card (Finset E):ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Finset E))
  let Q (m : Finset E) : ℝ := (∑ t,P t m)/N
  have hQ : Law ed Q := by
    refine ⟨fun m => div_nonneg (Finset.sum_nonneg (fun t _ => (hP t).1 m)) hN.le,?_,?_⟩
    · change (∑ m, (∑ t,P t m)/N)=1
      rw [← Finset.sum_div,Finset.sum_comm]
      simp only [(hP _).2.1,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one]
      exact div_self hN.ne'
    · intro m hm
      by_cases hm' : Matching ed m
      · exact hm'
      · have H0 (t : Finset E) : P t m=0 :=
          le_antisymm (le_of_not_gt (fun H => hm' ((hP t).2.2 m H))) ((hP t).1 m)
        simp [Q,H0] at hm
  refine ⟨Q,hQ,?_,?_⟩
  · intro e
    unfold marginal
    have H' (m : Finset E) : (if e∈m then Q m else 0) =
        (∑ t, if e∈m then P t m else 0)/N := by
      by_cases H : e∈m <;> simp [Q,H]
    simp_rw [H']
    rw [← Finset.sum_div,Finset.sum_comm]
    have HM (t : Finset E) : (∑ m, if e∈m then P t m else 0)=edgeMass ed x e := hMarg t e
    simp only [HM,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    exact mul_div_cancel_left₀ _ hN.ne'
  · intro m hm hM
    apply div_pos _ hN
    exact (hPos m hm hM).trans_le
      (Finset.single_le_sum (f:=fun t => P t m) (fun t _ => (hP t).1 m) (Finset.mem_univ m))

#print axioms all_allowed_matchings_one_law
end
end FKS
