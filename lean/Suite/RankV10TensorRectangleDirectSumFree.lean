import Suite.RankV10LiteralMatrixEdgeBoundBase
namespace PPTRank
open scoped Matrix BigOperators Classical
set_option maxHeartbeats 4800000
/-- Copy each constituent into the identical-coordinate rectangle on
both local sides, and keep all off-rectangle entries zero. -/
noncomputable def tensorRectangleDirectSum {K I J : Type*} [DecidableEq K]
    (X : K→Matrix (I×J) (I×J) ℂ) : Matrix ((K×I)×(K×J)) ((K×I)×(K×J)) ℂ :=
  fun p q => if p.1.1=p.2.1 ∧ p.1.1=q.1.1 ∧ p.1.1=q.2.1 then
    X p.1.1 (p.1.2,p.2.2) (q.1.2,q.2.2) else 0

/-- Products cannot straddle two different supported rectangles.
This proves the product-free direction of the edge equality
classification directly in the literal matrix range. -/
theorem tensor_rectangle_direct_sum_product_free
    {K I J : Type*} [Fintype K] [Fintype I] [Fintype J] [DecidableEq K]
    (X : K→Matrix (I×J) (I×J) ℂ)
    (free : ∀ k (a : I→ℂ) (b : J→ℂ), (fun p : I×J => a p.1*b p.2)≠0 →
      (fun p : I×J => a p.1*b p.2)∉LinearMap.range (X k).mulVecLin)
    (a : K×I→ℂ) (b : K×J→ℂ)
    (hn : (fun p : (K×I)×(K×J) => a p.1*b p.2)≠0) :
    (fun p : (K×I)×(K×J) => a p.1*b p.2)∉LinearMap.range (tensorRectangleDirectSum X).mulVecLin := by
  classical
  intro H
  obtain ⟨z,hz⟩ := H
  have off (i j : K) (p : I) (q : J) (h : i≠j) : a (i,p)*b (j,q)=0 := by
    have hh := congrFun hz ((i,p),(j,q))
    change (∑ t,tensorRectangleDirectSum X ((i,p),(j,q)) t*z t)=_ at hh
    simpa [tensorRectangleDirectSum,h] using hh.symm
  have hOn : ∃ (i : K) (p : I) (q : J), a (i,p)*b (i,q)≠0 := by
    by_contra! h
    apply hn
    funext p
    rcases p with ⟨⟨i,p⟩,⟨j,q⟩⟩
    by_cases hh : i=j
    · subst j; exact h i p q
    · exact off i j p q hh
  obtain ⟨i,p,q,hpq⟩ := hOn
  let zi (s : I×J) := z ((i,s.1),(i,s.2))
  apply free i (fun p => a (i,p)) (fun q => b (i,q)) (fun h => hpq (congrFun h (p,q)))
  refine ⟨zi,funext fun s => ?_⟩
  have hh := congrFun hz ((i,s.1),(i,s.2))
  change (∑ t,tensorRectangleDirectSum X ((i,s.1),(i,s.2)) t*z t)=_ at hh
  change ∑ t : I×J,X i s t*zi t=_
  rw [←hh]
  let f : I×J ↪ (K×I)×(K×J) := ⟨fun t => ((i,t.1),(i,t.2)),fun u v h =>
    Prod.ext (congrArg (fun p : (K×I)×(K×J) => p.1.2) h) (congrArg (fun p : (K×I)×(K×J) => p.2.2) h)⟩
  let t : ((K×I)×(K×J))→ℂ := fun v => tensorRectangleDirectSum X ((i,s.1),(i,s.2)) v*z v
  have hTerm (v : I×J) : X i s v*zi v=t (f v) := by simp [t,f,tensorRectangleDirectSum,zi]
  simp_rw [hTerm]
  rw [←Finset.sum_map]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  by_cases h : i=v.1.1 ∧ i=v.2.1
  · exfalso
    apply hv
    refine Finset.mem_map.mpr ⟨(v.1.2,v.2.2),Finset.mem_univ _,?_⟩
    exact Prod.ext (Prod.ext h.1 rfl) (Prod.ext h.2 rfl)
  · simp [t,tensorRectangleDirectSum,h]
#print axioms tensor_rectangle_direct_sum_product_free
end PPTRank
