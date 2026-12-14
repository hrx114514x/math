import Suite.FKSSamplingPlaneActive
import Suite.FKSSamplingPlaneSampleEvents

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_plane_square (ed : E→Finset V) (S : Finset E) (k : ℕ)
    (P : SupportedPlane (fun e : ↥S=>ed e.1) (fun _=>1/(k:ℝ))) (hK : P.k=k) :
    S.card=k*(k-1)+1 ∧ (planeGround ed S).card=S.card := by
  have H : S.card=k*(k-1)+1 := by simpa only [hK,Fintype.card_coe] using P.label_count
  refine ⟨H,?_⟩
  rw [planeGround_eq_usedVertices,H]
  simpa only [hK] using P.point_count

theorem gain_plane_outside_has_private_point (ed : E→Finset V) (S : Finset E) (k : ℕ)
    (P : SupportedPlane (fun e : ↥S=>ed e.1) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (hi : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (f : E) (hf : f∉S) : (ed f \ planeGround ed S).Nonempty := by
  classical
  by_contra H
  have HE : ed f \ planeGround ed S=∅ := Finset.not_nonempty_iff_eq_empty.mp H
  have HC := confined_columns_card_le (fun e : E=>fun v : V=>incidence ed v e) (insert f S)
    (planeGround ed S) hi ?_
  · rw [Finset.card_insert_of_not_mem hf,(gain_plane_square ed S k P hK).2] at HC
    omega
  · intro e he v hv
    rcases Finset.mem_insert.mp he with rfl|he
    · have Hn : v∉ed e := by
        intro h
        have HC := Finset.mem_sdiff.mpr ⟨h,hv⟩
        rw [HE] at HC
        exact (Finset.not_mem_empty _ HC).elim
      simp [incidence,Hn]
    · have Hn : v∉ed e := fun H=>hv (Finset.mem_biUnion.mpr ⟨e,he,H⟩)
      simp [incidence,Hn]

theorem gain_plane_full_blocker_rank (ed : E→Finset V) (S : Finset E) (k : ℕ)
    (P : SupportedPlane (fun e : ↥S=>ed e.1) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (hi : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (f : E) (hf : f∉S) (hF : entirePlaneBlocker ed S f) :
    k+1≤(ed f).card := by
  have HF := full_blocker_consumes_at_least_rank ed S k P hK f hF
  have H₁ := Finset.card_pos.mpr (gain_plane_outside_has_private_point ed S k P hK hi f hf)
  have H₂ := Finset.card_sdiff_add_card_inter (ed f) (planeGround ed S)
  rw [Finset.inter_comm (ed f) (planeGround ed S)] at H₂
  omega

theorem gain_plane_lines_hit_count (ed : E→Finset V) (S : Finset E) (k : ℕ)
    (P : SupportedPlane (fun e : ↥S=>ed e.1) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (f : E) :
    (S.filter (fun e=>(ed f∩ed e).Nonempty)).card≤k*(planeGround ed S∩ed f).card := by
  classical
  let W := planeGround ed S∩ed f
  let L (v : V) := S.filter (fun g=>v∈ed g)
  have Hsub : S.filter (fun e=>(ed f∩ed e).Nonempty)⊆W.biUnion L := by
    intro e he
    obtain ⟨he,hMeet⟩ := Finset.mem_filter.mp he
    obtain ⟨v,hv⟩ := hMeet
    obtain ⟨hvf,hve⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨e,he,hve⟩,hvf⟩,Finset.mem_filter.mpr ⟨he,hve⟩⟩
  have HD (v : V) (hv : v∈W) : (L v).card=k := by
    have H := (Finset.mem_inter.mp hv).1
    rw [planeGround_eq_usedVertices] at H
    have hP := ((P.tight_points v H).1).trans hK
    have HC : (∑ e∈S,if v∈ed e then (1:ℕ) else 0)=
        ∑ e : ↥S,if v∈ed e.1 then (1:ℕ) else 0 :=
      Finset.sum_subtype S (fun _=>Iff.rfl) (fun e=>if v∈ed e then (1:ℕ) else 0)
    rw [Finset.sum_boole,Finset.sum_boole] at HC
    have hImage : (vertexRow (fun e : ↥S=>ed e.1) v).card=(L v).card := by
      unfold vertexRow L
      exact HC.symm
    omega
  calc
    _≤(W.biUnion L).card := Finset.card_le_card Hsub
    _≤∑ v∈W,(L v).card := Finset.card_biUnion_le
    _=k*W.card := by rw [Finset.sum_congr rfl HD]; simp [Nat.mul_comm]

#print axioms gain_plane_full_blocker_rank
#print axioms gain_plane_lines_hit_count
end
end FKS
