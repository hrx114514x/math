import Suite.FKSEqualityAllPositiveGroups

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem saturated_plane_group_mass (ed : E → Finset V) (x w : E → ℝ)
    (S : Finset E) (hS : IsSaturatedPlaneGroup ed x w S) :
    (∑ f ∈ S, edgeMass ed x f)=1 := by
  classical
  obtain ⟨k,⟨P,hPk⟩,hCopy,_,_⟩ := hS
  let shapes := S.image ed
  have hRank (B : Finset V) (hB : B∈shapes) : B.card=k := by
    exact (P.rank_exact ⟨B,hB⟩).trans hPk
  have hCount : shapes.card=k*(k-1)+1 := by
    have h := P.label_count
    change Fintype.card ↥shapes = _ at h
    simpa only [Fintype.card_coe,hPk] using h
  have hk : 2 ≤ k := hPk ▸ P.two_le
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast (show k≠0 by omega)
  have hkR : 0 < rankFactor k := rankFactor_pos (by omega)
  have hF : ∀ e∈S, ed e∈shapes := fun e he => Finset.mem_image_of_mem ed he
  rw [← Finset.sum_fiberwise_of_maps_to hF (edgeMass ed x)]
  have HF (B : Finset V) (hB : B∈shapes) :
      (∑ f ∈ S.filter (fun f => ed f=B),edgeMass ed x f)=discount k*(1/(k:ℝ)) := by
    calc
      _ = ∑ f∈S.filter (fun f => ed f=B),discount k*x f := by
        apply Finset.sum_congr rfl
        intro f hf
        simp only [edgeMass,(Finset.mem_filter.mp hf).2,hRank B hB]
      _ = _ := by rw [← Finset.mul_sum,hCopy B hB]
  rw [Finset.sum_congr rfl HF,Finset.sum_const,nsmul_eq_mul,hCount]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1≤k),Nat.cast_one,discount]
  have H : (k:ℝ) * rankFactor k = (k:ℝ)*(k-1)+1 := by
    unfold rankFactor
    field_simp
    <;> ring
  field_simp [hkR.ne',hn]
  all_goals nlinarith only [H]

theorem saturated_singleton_group_mass (ed : E → Finset V) (x w : E → ℝ)
    (S : Finset E) (hS : IsSaturatedSingletonGroup ed x w S) :
    (∑ f∈S,edgeMass ed x f)=1 := by
  obtain ⟨v,he,hLoad,_,_⟩ := hS
  calc
    _ = ∑ f∈S,x f := by
      apply Finset.sum_congr rfl
      intro f hf
      simp [edgeMass,he f hf,discount,rankFactor]
    _ = 1 := hLoad

theorem saturated_group_mass (ed : E → Finset V) (x w : E → ℝ)
    (S : Finset E) (hS : IsSaturatedGroup ed x w S) :
    (∑ f∈S,edgeMass ed x f)=1 :=
  hS.elim (saturated_singleton_group_mass ed x w S) (saturated_plane_group_mass ed x w S)

theorem saturated_plane_group_tight (ed : E → Finset V) (x w : E → ℝ)
    (S : Finset E) (hS : IsSaturatedPlaneGroup ed x w S)
    (f : E) (hf : f∈S) (v : V) (hv : v∈ed f) :
    (∑ g∈S.filter (fun g => v∈ed g),x g)=1 := by
  classical
  obtain ⟨k,⟨P,hK⟩,hCopy,_,_⟩ := hS
  let F := S.image ed
  let FV := F.filter (fun B => v∈B)
  let eF (B : ↥F) : Finset V := B.val
  have hvF : v∈usedVertices eF := by
    exact Finset.mem_biUnion.mpr
      ⟨⟨ed f,Finset.mem_image_of_mem ed hf⟩,Finset.mem_univ _,hv⟩
  have H := (P.tight_points v hvF).2
  change (∑ B ∈ vertexRow eF v, (1/(k:ℝ)))=1 at H
  have HRange : (∑ B∈FV,(1/(k:ℝ)))=1 := by
    have HC : (∑ B∈F,if v∈B then 1/(k:ℝ) else 0) =
        ∑ B : ↥F, if v∈B.val then 1/(k:ℝ) else 0 :=
      Finset.sum_subtype F (fun _ => Iff.rfl) _
    unfold FV
    rw [Finset.sum_filter,HC]
    simpa only [vertexRow,Finset.sum_filter] using H
  have hMap (g : E) (hg : g∈S.filter (fun g => v∈ed g)) : ed g∈FV :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ed (Finset.mem_filter.mp hg).1,
      (Finset.mem_filter.mp hg).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hMap x]
  have HF (B : Finset V) (hB : B∈FV) :
      (∑ f∈(S.filter (fun g => v∈ed g)).filter (fun g => ed g=B),x f)=1/(k:ℝ) := by
    have hF : (S.filter (fun g => v∈ed g)).filter (fun g => ed g=B) =
        S.filter (fun g => ed g=B) := by
      ext g
      simp only [Finset.mem_filter]
      refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
      rw [h.2]
      exact (Finset.mem_filter.mp hB).2
    rw [hF,hCopy B (Finset.mem_filter.mp hB).1]
  rwa [Finset.sum_congr rfl HF]

theorem saturated_group_tight (ed : E → Finset V) (x w : E → ℝ)
    (S : Finset E) (hS : IsSaturatedGroup ed x w S)
    (f : E) (hf : f∈S) (v : V) (hv : v∈ed f) :
    (∑ g∈S.filter (fun g => v∈ed g),x g)=1 := by
  classical
  rcases hS with h1|h2
  · obtain ⟨v',he,hLoad,_,_⟩ := h1
    have hv' : v=v' := by simpa [he f hf] using hv
    subst v'
    rw [Finset.filter_true_of_mem (fun g hg => by simp [he g hg])]
    exact hLoad
  · exact saturated_plane_group_tight ed x w S h2 f hf v hv

#print axioms saturated_group_mass
#print axioms saturated_group_tight
end
end FKS
