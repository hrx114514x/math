import Suite.MatroidV22RainbowOriginalEndpoint

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- Original one-percent rainbow theorem, without a no-loops assumption:
the full independent-set hull inclusion for actual sparse direct-sum
finite matroid ranks. Restriction removes all globally inactive labels,
and the resulting common independent law is lifted back by zero. -/
theorem sparse_rainbow_all_ranks_inclusion
    (r : C→Finset E→ℕ)
    (hr0 : ∀ c,r c ∅=0) (hrC : ∀ c S,r c S≤S.card)
    (hrM : ∀ c,∀ ⦃A T⦄,A⊆T → r c A≤r c T)
    (hrS : ∀ c A T,r c (A∪T)+r c (A∩T)≤r c A+r c T)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p T,loc p T≤T.card)
    (d : ℕ) (hd : 1000≤d+1) (hK : Fintype.card C=d+1)
    (hExc : ∀ a : E,((Finset.univ.filter (fun p : C×B =>
        part p.1 a=p.2 ∧ ¬sparseActualOrdinary part loc p)).card:ℝ)≤(Fintype.card C:ℝ)/100) :
    ∀ x∈commonRankSet r,(fun a => x a/((d:ℝ)+7000/((d:ℝ)+1)^2))∈Critical.LawHull (commonRankIndependent r) := by
  classical
  intro x hx
  let U := (Finset.univ : Finset E).filter (fun a => ∀ c,r c {a}=1)
  let F := {a // a∈U}
  let em : F ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  letI : Fintype F := Fintype.ofFinset U (fun _ => Iff.rfl)
  let R (c : C) (S : Finset F) := r c (S.map em)
  let p (c : C) (a : F) := part c a.val
  let L (i : C×B) (S : Finset F) := loc i (S.map em)
  have hR' : FiniteRankAxioms R := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro c; simpa [R] using hr0 c
    · intro c S; simpa [R] using hrC c (S.map em)
    · intro c a; simpa [R,em] using (Finset.mem_filter.mp a.property).2 c
    · intro c A S hh; exact hrM c (Finset.map_subset_map.mpr hh)
    · intro c A S; simpa [R,Finset.map_union,Finset.map_inter] using hrS c (A.map em) (S.map em)
  have hSum (c : C) (S : Finset F) :
      R c S=∑ j : B,L (c,j) (S.filter (fun a => p c a=j)) := by
    unfold R
    rw [hR]
    apply Finset.sum_congr rfl
    intro b _
    unfold L
    congr 1
    ext a
    simp only [Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,hj'⟩
      exact ⟨j,⟨hj,hj'⟩,rfl⟩
    · rintro ⟨j,⟨hj,hj'⟩,rfl⟩
      exact ⟨⟨j,hj,rfl⟩,hj'⟩
  have hSp (a : F) : ((Finset.univ.filter (fun i : C×B =>
      p i.1 a=i.2 ∧ ¬sparseActualOrdinary p L i)).card:ℝ)≤(Fintype.card C:ℝ)/100 := by
    have hSub : (Finset.univ.filter (fun i : C×B => p i.1 a=i.2 ∧ ¬sparseActualOrdinary p L i))⊆
        Finset.univ.filter (fun i : C×B => part i.1 a.val=i.2 ∧ ¬sparseActualOrdinary part loc i) := by
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,?_⟩
      intro ho
      apply h.2
      change L i ((Finset.univ : Finset F).filter (fun a => p i.1 a=i.2))≤1
      apply (hm i ?_).trans ho
      intro b hb
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
    exact (by exact_mod_cast Finset.card_le_card hSub :
      ((Finset.univ.filter (fun i : C×B => p i.1 a=i.2 ∧ ¬sparseActualOrdinary p L i)).card:ℝ)≤_).trans
      (hExc a.val)
  let M : SparseRainbowModel F C B :=
    ⟨R,hR',p,L,hSum,fun i => by simpa [L] using h0 i,
      fun i _ _ h => hm i (Finset.map_subset_map.mpr h),
      fun i S T => by simpa [L,Finset.map_union,Finset.map_inter] using hs i (S.map em) (T.map em),
      fun i S => by simpa [L] using hc i (S.map em),hSp⟩
  let y (a : F) := x a.val
  have hy : y∈commonRankSet M.r := by
    refine ⟨fun a => hx.1 a.val,?_⟩
    intro c S
    have hh := hx.2 c (S.map em)
    simpa [rankLoad,Finset.sum_map,em,y,M,R] using hh
  obtain ⟨w,hw,hMarg⟩ := sparse_rainbow_original_rank_inclusion M d hd hK y hy
  let lift (m : Finset F) := m.map em
  refine ⟨Critical.pushWeights lift w,Critical.pushWeights_law _ lift w hw.1 hw.2.1 ?_,?_⟩
  · intro m hm c
    have hh := hw.2.2 m hm c
    change r c (lift m)=m.card at hh
    simpa only [lift,Finset.card_map] using hh
  · intro e
    rw [Critical.pushWeights_marginal]
    by_cases he : e∈U
    · let j : F := ⟨e,he⟩
      have hm (m : Finset F) : e∈lift m ↔ j∈m := by
        constructor
        · intro hn
          obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hn
          have hh : a=j := em.injective he
          rwa [hh] at ha
        · intro hh; exact Finset.mem_map.mpr ⟨j,hh,rfl⟩
      simp only [hm]
      exact hMarg j
    · have hN : ¬∀ c,r c {e}=1 := fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      push_neg at hN
      obtain ⟨c,hc⟩ := hN
      have hR := hrC c ({e}:Finset E)
      simp only [Finset.card_singleton] at hR
      have hZ : r c {e}=0 := by omega
      have hX := hx.2 c {e}
      rw [hZ] at hX
      have h0 : x e=0 := le_antisymm (by simpa [rankLoad] using hX) (hx.1 e)
      have hNo (m : Finset F) : e∉lift m := by
        intro hm
        obtain ⟨a,ha,he'⟩ := Finset.mem_map.mp hm
        exact he (he' ▸ a.property)
      simp [hNo,h0]

#print axioms sparse_rainbow_all_ranks_inclusion
end
end MatroidBounds
