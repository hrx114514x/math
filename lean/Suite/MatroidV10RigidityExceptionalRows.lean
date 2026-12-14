import Suite.MatroidV10StructuredRigidityMultiplicity
import Suite.MatroidV10RigidityExceptionMultiplicity

namespace MatroidBounds
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 0
variable {E C : Type} [Fintype E] [Fintype C] [DecidableEq E]

/-- Rank-one tight blocks, rather than arbitrary rank-one subsets, are the
    actual non-exceptional local summands in Part III. -/
def rigiditySummandOne (n : C → ℕ) (bRank : (Σ c : C, Fin (n c)) → ℕ)
    (c : C) (a : Fin (n c+1)) : Prop :=
  ∃ j : Fin (n c), j.val=a.val ∧ bRank ⟨c,j⟩=1

theorem rigidity_exceptional_rows_count
    (n : C → ℕ) (part : ∀ c,E → Fin (n c+1))
    (block : (Σ c : C, Fin (n c)) → Finset E)
    (top : C → Finset E) (bRank : (Σ c : C, Fin (n c)) → ℕ)
    (x : E → ℝ) (hx : ∀ e, 0≤x e)
    (hBlock : ∀ a, block a=Finset.univ.filter (fun e => (part a.1 e).val=a.2.val))
    (hMass : ∀ a, rankLoad x (block a)=bRank a ∧ 1≤bRank a)
    (hRange : ∀ a, block a⊆top a.1)
    (hCover : ∀ c e, e∈top c → ∃ j, e∈block ⟨c,j⟩)
    (hDis : ∀ c i j, i≠j → Disjoint (block ⟨c,i⟩) (block ⟨c,j⟩))
    (I : Finset E)
    (hI : ∀ e, e∈I ↔ (∃ c, e∉top c) ∨ ∃ a, 2≤bRank a ∧ e∈block a) :
    ∃ ex : E → ℝ,
      (∀ e, ex e = ∑ c : C, (if rigiditySummandOne n bRank c (part c e) then 0 else 1)) ∧
      (∀ e∈I, 1≤ex e) ∧ (∀ e∉I, ex e=0) ∧
      (∑ e : E, ex e*x e) ≤ 2*((Fintype.card C : ℝ)*rankLoad x Finset.univ-Fintype.card (Σ c : C, Fin (n c))) := by
  classical
  let D := Σ c : C, Fin (n c)
  let one (c : C) (e : E) := rigiditySummandOne n bRank c (part c e)
  let ex (e : E) := ∑ c : C, if one c e then (0:ℝ) else 1
  let R (c : C) := (Finset.univ : Finset E) \ top c
  let high := (Finset.univ : Finset D).filter (fun a => 2≤bRank a)
  let highC (c : C) := high.filter (fun a => a.1=c)
  have hIndex (c : C) (j : Fin (n c)) (e : E) :
      e∈block ⟨c,j⟩ ↔ (part c e).val=j.val := by
    rw [hBlock]
    simp
  have hNotOne (c : C) (e : E) : ¬one c e ↔ e∉top c ∨ ∃ j : Fin (n c), 2≤bRank ⟨c,j⟩ ∧ e∈block ⟨c,j⟩ := by
    constructor
    · intro hn
      by_cases ht : e∈top c
      · obtain ⟨j,hj⟩ := hCover c e ht
        refine Or.inr ⟨j,?_,hj⟩
        have hh := (hMass ⟨c,j⟩).2
        by_cases h1 : bRank ⟨c,j⟩=1
        · exact False.elim (hn ⟨j,((hIndex c j e).mp hj).symm,h1⟩)
        · omega
      · exact Or.inl ht
    · rintro (hn|⟨j,hj,hm⟩) ⟨i,hI',hOne⟩
      · exact hn (hRange ⟨c,i⟩ ((hIndex c i e).mpr hI'.symm))
      · have hij : i=j := Fin.ext (hI'.trans ((hIndex c j e).mp hm))
        subst i
        omega
  have hExI (e : E) : e∈I ↔ ∃ c, ¬one c e := by
    rw [hI]
    constructor
    · rintro (⟨c,hc⟩|⟨⟨c,j⟩,hj,he⟩)
      · exact ⟨c,(hNotOne c e).mpr (Or.inl hc)⟩
      · exact ⟨c,(hNotOne c e).mpr (Or.inr ⟨j,hj,he⟩)⟩
    · rintro ⟨c,hc⟩
      rcases (hNotOne c e).mp hc with h|⟨j,hj,hb⟩
      · exact Or.inl ⟨c,h⟩
      · exact Or.inr ⟨⟨c,j⟩,hj,hb⟩
  refine ⟨ex,fun _ => rfl,?_,?_,?_⟩
  · intro e he
    obtain ⟨c,hc⟩ := (hExI e).mp he
    have hh := Finset.single_le_sum (s := (Finset.univ : Finset C))
      (f := fun c => if one c e then (0:ℝ) else 1)
      (fun c _ => by by_cases h : one c e <;> simp [h]) (Finset.mem_univ c)
    simpa only [if_neg hc] using hh
  · intro e he
    have hh (c : C) : one c e := by
      by_cases h : one c e
      · exact h
      · exact False.elim (he ((hExI e).mpr ⟨c,h⟩))
    simp [ex,hh]
  · have hB (c : C) : Finset.univ.filter (fun e => ¬one c e) = R c ∪ (highC c).biUnion block := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,hNotOne,Finset.mem_union,R,
        Finset.mem_sdiff,Finset.mem_biUnion]
      constructor
      · rintro (h | ⟨j,hj,he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨⟨c,j⟩,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩,he⟩
      · rintro (h | ⟨⟨cc,j⟩,ha,he⟩)
        · exact Or.inl h
        · have hh : cc=c := (Finset.mem_filter.mp ha).2
          subst cc
          exact Or.inr ⟨j,(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2,he⟩
    have hRC (c : C) : Disjoint (R c) ((highC c).biUnion block) := by
      apply Finset.disjoint_left.mpr
      intro e he hB'
      obtain ⟨a,ha,hea⟩ := Finset.mem_biUnion.mp hB'
      have hh := hRange a hea
      rw [(Finset.mem_filter.mp ha).2] at hh
      exact (Finset.mem_sdiff.mp he).2 hh
    have hHC (c : C) : Set.PairwiseDisjoint (↑(highC c) : Set D) block := by
      rintro ⟨a,i⟩ ha ⟨b,j⟩ hb hne
      have ha' : a=c := (Finset.mem_filter.mp ha).2
      have hb' : b=c := (Finset.mem_filter.mp hb).2
      subst a
      subst b
      exact hDis c i j (fun h => hne (congrArg (Sigma.mk c) h))
    have hSumC (c : C) :
        (∑ e : E, (if one c e then (0:ℝ) else 1)*x e) =
          rankLoad x (R c) + ∑ a ∈ highC c,rankLoad x (block a) := by
      have hh : (∑ e : E, (if one c e then (0:ℝ) else 1)*x e) =
          rankLoad x (Finset.univ.filter (fun e => ¬one c e)) := by
        unfold rankLoad
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : one c e <;> simp [h]
      rw [hh,hB]
      unfold rankLoad
      rw [Finset.sum_union (hRC c),Finset.sum_biUnion (hHC c)]
    simp only [ex,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [hSumC]
    rw [Finset.sum_add_distrib]
    have hTot :
        (∑ c : C, ∑ a ∈ highC c,rankLoad x (block a)) = ∑ a ∈ high,rankLoad x (block a) :=
      Finset.sum_fiberwise high (fun a : D => a.1) (fun a => rankLoad x (block a))
    rw [hTot]
    exact rigidity_exception_multiplicity_budget x hx block Sigma.fst top bRank
      (fun a => (hMass a).1) (fun a => (hMass a).2) hRange
      (fun c e he => let ⟨j,hj⟩ := hCover c e he; ⟨⟨c,j⟩,rfl,hj⟩)
      (by rintro ⟨c,i⟩ ⟨b,j⟩ h hne; change c=b at h; subst b
          exact hDis c i j (fun h => hne (congrArg (Sigma.mk c) h)))

#print axioms rigidity_exceptional_rows_count
end
end MatroidBounds
