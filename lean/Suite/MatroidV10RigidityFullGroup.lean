import Suite.MatroidV10RigidityExactPlane
import Suite.MatroidV10RigidityNoSmall

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C]
  [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- A near-optimum realization with distinct lines has no small labels,
    and every used slot has at most the full group's deficit as slack. -/
theorem rigidity_full_good_group
    (edge : E → Finset V) (col : V → C)
    (d : ℕ) (hd : 2 ≤ d) (hColors : Fintype.card C=d+1)
    (hEdge : ∀ e, (edge e).card=d+1)
    (hColor : ∀ e c, ∃! v, v ∈ edge e ∧ col v=c)
    (hInt : ∀ e g, ∃ v, v∈edge e ∧ v∈edge g)
    (hDistinct : Function.Injective edge)
    (w : E → ℝ) (hw : w ∈ FKS.fracSet edge)
    (hNear : (d:ℝ)-(∑ e : E,w e) < 1/(2*((d:ℝ)+1))) :
    (∀ e, 1/(2*((d:ℝ)+1)) < w e) ∧
    ∀ e v, v∈edge e → 1-((d:ℝ)-(∑ e : E,w e)) ≤ rankLoad w (FKS.vertexRow edge v) := by
  classical
  have hdR : (2:ℝ)≤d := by exact_mod_cast hd
  have hN : (d:ℝ)-1/(2*(d:ℝ)-1) < ∑ e : E,w e := by
    have hh : 1/(2*((d:ℝ)+1)) < 1/(2*(d:ℝ)-1) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    linarith only [hNear,hh]
  obtain ⟨z,hz,hW,hS,hUnif,hLin,hCover,hCounts,hPair⟩ :=
    near_extremal_partite_family_is_exact_plane edge col d hd hColors hEdge hColor hInt w hw hN
  have hPos (e : E) : 0 < z e := by
    obtain ⟨f,hf,hfe⟩ := hCover e
    rwa [← hDistinct hfe]
  have hLin' (e f : E) (h : e≠f) : ((edge e) ∩ (edge f)).card=1 :=
    hLin e f (hPos e) (hPos f) h
  let W := ∑ e : E,w e
  let Δ := (d:ℝ)-W
  let s (v : V) := 1-rankLoad w (FKS.vertexRow edge v)
  have hSlack (v : V) : 0 ≤ s v := sub_nonneg.mpr (hw.2 v)
  have hUsedEq (c : C) : usedColorPoints edge col c =
      usedColorPoints (fun e : {e : E // 0 < z e} => edge e.val) col c := by
    ext v
    simp only [usedColorPoints,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨e,he⟩,h⟩
      exact ⟨⟨⟨e,hPos e⟩,he⟩,h⟩
    · rintro ⟨⟨e,he⟩,h⟩
      exact ⟨⟨e.val,he⟩,h⟩
  have hUsedCount (c : C) : (usedColorPoints edge col c).card=d := by rw [hUsedEq,hCounts]
  have hSumUsed (c : C) : (∑ v ∈ usedColorPoints edge col c,rankLoad w (FKS.vertexRow edge v))=W := by
    change _ = ∑ e : E, w e
    rw [← rigidity_row_loads_per_color edge col hColor w c]
    apply Finset.sum_subset
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2.2⟩
    · intro v hv hn
      have h0 : FKS.vertexRow edge v=∅ := by
        ext e
        simp only [Finset.not_mem_empty,iff_false]
        intro he
        refine hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,(Finset.mem_filter.mp hv).2⟩)
        exact ⟨e,(Finset.mem_filter.mp he).2⟩
      simp [h0,rankLoad]
  have hSumSlack (c : C) : (∑ v ∈ usedColorPoints edge col c,s v)=Δ := by
    simp only [s,Finset.sum_sub_distrib,hSumUsed,Finset.sum_const,nsmul_eq_mul,hUsedCount,mul_one,Δ]
  have hUsedCap (e : E) (v : V) (hv : v∈edge e) : s v≤Δ := by
    rw [← hSumSlack (col v)]
    apply Finset.single_le_sum (fun a _ => hSlack a)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨e,hv⟩,rfl⟩
  have hId (e : E) : 1-(d:ℝ)*w e = (∑ v ∈ edge e,s v)-Δ := by
    let m (f : E) := ((edge e).filter (fun v => v∈edge f)).card
    have hDouble : (∑ v ∈ edge e,rankLoad w (FKS.vertexRow edge v)) =
        ∑ f : E, (m f : ℝ)*w f := by
      simp only [rankLoad,FKS.vertexRow,Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have hMU (f : E) (hf : f≠e) : m f=1 := by
      have heq : (edge e).filter (fun v => v∈edge f) = edge e ∩ edge f := by ext v; simp
      unfold m
      rw [heq]
      exact hLin' e f (Ne.symm hf)
    have hME : m e=d+1 := by
      unfold m
      rw [Finset.filter_eq_self.mpr (fun _ h => h),hEdge]
    calc
      _ = ((d:ℝ)+1) - (W+(d:ℝ)*w e) - Δ := by unfold Δ; ring
      _ = _ := by
        simp only [s,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hEdge,Nat.cast_add,Nat.cast_one,mul_one]
        rw [hDouble,← Finset.sum_erase_add _ _ (Finset.mem_univ e),hME,Nat.cast_add,Nat.cast_one]
        have hn : (∑ f ∈ Finset.univ.erase e, (m f : ℝ)*w f) = ∑ f ∈ Finset.univ.erase e,w f := by
          apply Finset.sum_congr rfl
          intro f hf
          simp [hMU f (Finset.mem_erase.mp hf).1]
        rw [hn]
        have hW' := Finset.sum_erase_add (Finset.univ : Finset E) w (Finset.mem_univ e)
        change _ = W at hW'
        linarith only [hW']
  refine ⟨?_,?_⟩
  · apply close_plane_lines_all_large edge w (fun v => if ∃ e, v∈edge e then s v else Δ)
       d Δ (by linarith) hNear
    · intro e; exact_mod_cast hEdge e
    · intro v; split
      next h => obtain ⟨e,he⟩ := h; exact hUsedCap e v he
      next _ => exact le_rfl
    · intro e
      rw [hId e]
      congr 1
      exact Finset.sum_congr rfl (fun v hv => (if_pos ⟨e,hv⟩).symm)
  · intro e v hv
    exact (sub_le_comm.mp (hUsedCap e v hv))

#print axioms rigidity_full_good_group
end
end MatroidBounds
