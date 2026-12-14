import Suite.MatroidV10PrivateMergePlane

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C]
  [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- The exact color and whole-group deficit ledger for a near-plane with
    duplicate labels allowed. Every used slot is nearly saturated. -/
theorem private_near_plane_group_loads
    (ed : E → Finset V) (col : V → C) (A : Finset E) (d : ℕ) (hd : 2≤d)
    (hC : Fintype.card C=d+1)
    (hEdge : ∀ e∈A,(ed e).card=d+1)
    (hColor : ∀ e∈A,∀ c,∃! v,v∈ed e ∧ col v=c)
    (hInt : ∀ e∈A,∀ f∈A,∃ v,v∈ed e ∧ v∈ed f)
    (x : E → ℝ) (hx : ∀ e,0≤x e)
    (p : V → ℝ) (hp : ∀ v, p v=rankLoad x (A.filter (fun e => v∈ed e)))
    (hCap : ∀ v,p v≤1)
    (hNear : (d:ℝ)-rankLoad x A<1/(2*((d:ℝ)+1))) :
    let U := A.biUnion ed
    rankLoad x A≤d ∧
    (∀ v∈U, 1-((d:ℝ)-rankLoad x A)≤p v) ∧
    (∑ v ∈ U,(1-p v))=((d:ℝ)+1)*((d:ℝ)-rankLoad x A) := by
  classical
  dsimp only
  let F := {e : E // e∈A}
  letI : Fintype F := Fintype.ofFinset A (fun _ => Iff.rfl)
  let edge (e : F) := ed e.val
  let w (e : F) := x e.val
  let U := A.biUnion ed
  have hu : (Finset.univ : Finset F) = A.subtype (fun e => e∈A) := by
    ext e
    simp only [Finset.mem_univ,Finset.mem_subtype,true_iff]
    exact (@Finset.mem_subtype E (fun e => e∈A) _ A e).2 e.property
  have hW : (∑ e : F,w e)=rankLoad x A := by
    change (∑ e : F,x e.val)=_
    rw [hu,Finset.sum_subtype_eq_sum_filter x]
    simp [rankLoad,Finset.filter_eq_self.mpr (fun _ h => h)]
  have hRow (v : V) : rankLoad w (FKS.vertexRow edge v)=p v := by
    unfold rankLoad FKS.vertexRow
    rw [Finset.sum_filter,hu,Finset.sum_subtype_eq_sum_filter (fun e : E => if v∈ed e then x e else 0),hp]
    simp [rankLoad,Finset.sum_filter,Finset.filter_eq_self.mpr (fun _ h => h)]
  have hFeas : w∈FKS.fracSet edge := by
    refine ⟨fun e => hx e.val,?_⟩
    intro v
    change rankLoad w (FKS.vertexRow edge v)≤1
    rw [hRow]
    exact hCap v
  obtain ⟨hLow,hCount⟩ := private_near_plane_slots_after_merging edge col d hd hC
    (fun e => hEdge e.val e.property) (fun e => hColor e.val e.property)
    (fun e f => hInt e.val e.property f.val f.property) w hFeas (by rwa [hW])
  let Vc (c : C) := U.filter (fun v => col v=c)
  have hSet (c : C) : Vc c=usedColorPoints edge col c := by
    ext v
    simp only [Vc,U,Finset.mem_filter,Finset.mem_biUnion,usedColorPoints,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨e,he,hv⟩,hc⟩
      exact ⟨⟨⟨e,he⟩,hv⟩,hc⟩
    · rintro ⟨⟨e,he⟩,hc⟩
      exact ⟨⟨e.val,e.property,he⟩,hc⟩
  have hTotal (c : C) : (∑ v ∈ Vc c,p v)=rankLoad x A := by
    rw [← hW,← rigidity_row_loads_per_color edge col (fun e => hColor e.val e.property) w c]
    simp_rw [hRow]
    apply Finset.sum_subset
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩
    · intro v hv hn
      have h0 : A.filter (fun e => v∈ed e)=∅ := by
        ext e
        simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false]
        rintro ⟨he,hev⟩
        exact hn (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e,he,hev⟩,(Finset.mem_filter.mp hv).2⟩)
      rw [hp,h0]
      simp [rankLoad]
  have hCount' (c : C) : (Vc c).card=d := by rw [hSet,hCount]
  refine ⟨?_,?_,?_⟩
  · have hNon : Nonempty C := Fintype.card_pos_iff.mp (by omega)
    let c : C := Classical.choice hNon
    have hh : (∑ v ∈ Vc c,p v)≤∑ v ∈ Vc c,(1:ℝ) :=
      Finset.sum_le_sum (fun v _ => hCap v)
    simpa [hTotal,hCount'] using hh
  · intro v hv
    obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp hv
    have h := hLow ⟨e,he⟩ v hv
    rwa [hRow,hW] at h
  · change (∑ v ∈ U,(1-p v))=_
    rw [← Finset.sum_fiberwise U col (fun v => 1-p v)]
    change (∑ c : C,∑ v ∈ Vc c,(1-p v))=_
    simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,hCount',hTotal,Finset.card_univ,
      hC,Nat.cast_add,Nat.cast_one]
    ring

#print axioms private_near_plane_group_loads
end
end MatroidBounds
