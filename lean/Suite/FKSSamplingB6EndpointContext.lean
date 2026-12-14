import Suite.FKSSamplingB6PhysicalPath

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The ordered physical six-path supplies both endpoint contexts:
the unique blocker, the absent outer point, the clean low budget,
and the price gap implied by actual positive rejection. -/
theorem actual_ordered_B6_endpoint_context (ed : E → Finset V) (h : E → ℝ) (τ σ : ℝ)
    (Bad : Finset E → Prop) (s t : Finset E)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t))
    (l : Fin 3 ≃ ↥(leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C))
    (r : Fin 3 ≃ ↥(rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C))
    (w : Fin 7 → V) (hw : Function.Injective w)
    (h₀ : ed (l 0).val={w 0,w 1}) (h₁ : ed (r 0).val={w 1,w 2})
    (h₄ : ed (l 2).val={w 4,w 5}) (h₅ : ed (r 2).val={w 5,w 6})
    (H : ∀ i j : Fin 3,(ed (l i).val∩ed (r j).val).Nonempty↔i=j∨i.val=j.val+1)
    (hClean : C∉actualDirtyComponents ed h τ σ Bad s t) (hh : ∀ e,0 ≤ h e)
    (hLeftRej : SamplingPositiveRejection ed h (priceHigh h τ t) (l 0).val)
    (hRightRej : SamplingPositiveRejection ed h (priceHigh h τ s) (r 2).val) :
    (blockers ed (priceHigh h τ t) (l 0).val={(r 0).val} ∧
      pointUncoveredHigh ed h τ (w 0) t ∧
      lowInterference ed h τ t (l 0).val ≤ σ*τ ∧
      2*h (l 0).val<h (r 0).val) ∧
    (blockers ed (priceHigh h τ s) (r 2).val={(l 2).val} ∧
      pointUncoveredHigh ed h τ (w 6) s ∧
      lowInterference ed h τ s (r 2).val ≤ σ*τ ∧
      2*h (r 2).val<h (l 2).val) := by
  classical
  let a := priceHigh h τ s
  let b := priceHigh h τ t
  let A := leftMatchingComponent ed a b C
  let B := rightMatchingComponent ed a b C
  obtain ⟨hLA,hRB,hCL,hCR⟩ := matchingComponent_closures ed a b C
  have hL₀ : blockers ed b (l 0).val={(r 0).val} := by
    ext g
    simp only [Finset.mem_singleton]
    constructor
    · intro hg
      have hg' : g∈B := hCL (Finset.mem_biUnion.mpr ⟨(l 0).val,(l 0).property,hg⟩)
      let j := r.symm ⟨g,hg'⟩
      have hgj : (r j).val=g :=
        congrArg (fun q : ↥B=>q.val) (r.apply_symm_apply ⟨g,hg'⟩)
      have hMeet := Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hg).2
      have HJ := (H 0 j).mp (by rwa [hgj])
      have Hj : j=0 := by rcases HJ with HJ|HJ <;> omega
      rw [Hj] at hgj
      exact hgj.symm
    · rintro rfl
      refine Finset.mem_filter.mpr ⟨hRB (r 0).property,Finset.not_disjoint_iff_nonempty_inter.mpr ?_⟩
      exact (H 0 0).mpr (Or.inl rfl)
  have hR₂ : blockers ed a (r 2).val={(l 2).val} := by
    ext g
    simp only [Finset.mem_singleton]
    constructor
    · intro hg
      have hg' : g∈A := hCR (Finset.mem_biUnion.mpr ⟨(r 2).val,(r 2).property,hg⟩)
      let j := l.symm ⟨g,hg'⟩
      have hgj : (l j).val=g :=
        congrArg (fun q : ↥A=>q.val) (l.apply_symm_apply ⟨g,hg'⟩)
      have hMeet := Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hg).2
      have HJ := (H j 2).mp (by rw [hgj,Finset.inter_comm]; exact hMeet)
      have Hj : j=2 := by
        rcases HJ with HJ|HJ
        · exact HJ
        · have Hbound := j.isLt
          omega
      rw [Hj] at hgj
      exact hgj.symm
    · rintro rfl
      refine Finset.mem_filter.mpr ⟨hLA (l 2).property,Finset.not_disjoint_iff_nonempty_inter.mpr ?_⟩
      rw [Finset.inter_comm]
      exact (H 2 2).mpr (Or.inl rfl)
  have hMiss₀ : pointUncoveredHigh ed h τ (w 0) t := by
    intro g hg hG
    have H' : g∈blockers ed b (l 0).val :=
      Finset.mem_filter.mpr ⟨hg,Finset.not_disjoint_iff_nonempty_inter.mpr
        ⟨w 0,Finset.mem_inter.mpr ⟨by simp [h₀],hG⟩⟩⟩
    rw [hL₀,Finset.mem_singleton] at H'
    rw [H',h₁,Finset.mem_insert,Finset.mem_singleton] at hG
    rcases hG with H|H <;> have F:=hw H <;> omega
  have hMiss₆ : pointUncoveredHigh ed h τ (w 6) s := by
    intro g hg hG
    have H' : g∈blockers ed a (r 2).val :=
      Finset.mem_filter.mpr ⟨hg,Finset.not_disjoint_iff_nonempty_inter.mpr
        ⟨w 6,Finset.mem_inter.mpr ⟨by simp [h₅],hG⟩⟩⟩
    rw [hR₂,Finset.mem_singleton] at H'
    rw [H',h₄,Finset.mem_insert,Finset.mem_singleton] at hG
    rcases hG with H|H <;> have F:=hw H <;> omega
  have hNC : ¬(Bad s∨Bad t∨σ*τ<pollingComponentInterference ed h τ s t C) :=
    fun H=>hClean (Finset.mem_filter.mpr ⟨every_actual_component_is_listed ed a b C,H⟩)
  push_neg at hNC
  rw [sampling_component_interference_sides] at hNC
  have hNL := Finset.sum_nonneg (s:=A) (f:=lowInterference ed h τ t)
    (fun _ _=>Finset.sum_nonneg (fun i _=>hh i))
  have hNR := Finset.sum_nonneg (s:=B) (f:=lowInterference ed h τ s)
    (fun _ _=>Finset.sum_nonneg (fun i _=>hh i))
  have hLow₀ : lowInterference ed h τ t (l 0).val ≤ σ*τ := by
    have H := Finset.single_le_sum (f:=lowInterference ed h τ t)
      (fun _ _=>Finset.sum_nonneg (fun i _=>hh i)) (l 0).property
    linarith only [H,hNR,hNC.2.2]
  have hLow₅ : lowInterference ed h τ s (r 2).val ≤ σ*τ := by
    have H := Finset.single_le_sum (f:=lowInterference ed h τ s)
      (fun _ _=>Finset.sum_nonneg (fun i _=>hh i)) (r 2).property
    linarith only [H,hNL,hNC.2.2]
  obtain ⟨f,hf,_,hRej₀⟩ := hLeftRej
  rw [hL₀,Finset.mem_singleton] at hf
  rw [hf,loss,hL₀,Finset.sum_singleton] at hRej₀
  obtain ⟨g,hg,_,hRej₅⟩ := hRightRej
  rw [hR₂,Finset.mem_singleton] at hg
  rw [hg,loss,hR₂,Finset.sum_singleton] at hRej₅
  exact ⟨⟨hL₀,hMiss₀,hLow₀,by linarith only [hRej₀]⟩,
    ⟨hR₂,hMiss₆,hLow₅,by linarith only [hRej₅]⟩⟩

#print axioms actual_ordered_B6_endpoint_context
end
end FKS
