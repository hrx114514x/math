import Suite.FKSSamplingPlaneSlack
import Suite.FKSSamplingNearCliqueMoment

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def planeGround (ed : E→Finset V) (S : Finset E) : Finset V := S.biUnion ed

def planeTouches (ed : E→Finset V) (S : Finset E) (e : E) : Prop :=
  (planeGround ed S∩ed e).Nonempty

def entirePlaneBlocker (ed : E→Finset V) (S : Finset E) (e : E) : Prop :=
  ∀ j∈S,(ed e∩ed j).Nonempty

theorem outside_plane_incident_weight_budget (ed : E→Finset V) (x : E→ℝ)
    (S : Finset E) (k : ℕ) (hx : Feasible ed x)
    (P : SupportedPlane (fun e : ↥S => ed e.val) (fun _ => 1/(k:ℝ))) (hK : P.k=k) :
    (∑ f∈Finset.univ.filter (fun e => e∉S), ((planeGround ed S∩ed f).card:ℝ)*x f) ≤
      (k:ℝ)*(rankFactor k-∑ e∈S,x e) := by
  classical
  let ed' (j : ↥S) := ed j.val
  let x' (j : ↥S) := x j.val
  let W := planeGround ed S
  let T := (Finset.univ : Finset E).filter (fun e => e∉S)
  let Q (v : V) := ∑ e∈T.filter (fun e => v∈ed e),x e
  have hW : usedVertices ed'=W := by
    ext v
    constructor
    · intro hv
      obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨e.val,e.property,he⟩
    · intro hv
      obtain ⟨e,he,hvE⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨⟨e,he⟩,Finset.mem_univ _,hvE⟩
  have HP (v : V) : MatroidBounds.rankLoad x' (vertexRow ed' v) =
      ∑ e∈S.filter (fun e => v∈ed e),x e := by
    have H : (∑ e∈S,if v∈ed e then x e else 0) =
        ∑ e : ↥S,if v∈ed e.val then x e.val else 0 :=
      Finset.sum_subtype S (fun _ => Iff.rfl) _
    simpa only [MatroidBounds.rankLoad,vertexRow,Finset.sum_filter,ed',x'] using H.symm
  have HQ (v : V) : Q v+MatroidBounds.rankLoad x' (vertexRow ed' v)≤1 := by
    rw [HP]
    have H : Q v+∑ e∈S.filter (fun e => v∈ed e),x e =
        ∑ e∈vertexRow ed v,x e := by
      have HS : (∑ f∈S.filter (fun f => v∈ed f),x f) =
          ∑ f,if f∈S ∧ v∈ed f then x f else 0 := by
        rw [← Finset.sum_filter,← Finset.filter_filter]
        have H : (Finset.univ : Finset E).filter (fun f => f∈S)=S := by ext; simp
        rw [H]
      rw [HS]
      simp only [Q,T,vertexRow,Finset.filter_filter,Finset.sum_filter,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hs : e∈S <;> by_cases hv : v∈ed e <;> simp [hs,hv]
    rw [H]
    exact hx.2 v
  have HT : (∑ f∈T,((W∩ed f).card:ℝ)*x f)=∑ v∈W,Q v := by
    simp only [Q,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have H : W.filter (fun v => v∈ed e)=W∩ed e := by ext; simp
    rw [H]
  have Hslack := actual_plane_total_slack ed' x' k P hK
  rw [hW,← Finset.sum_subtype S (fun _ => Iff.rfl) x] at Hslack
  change (∑ f∈T,((W∩ed f).card:ℝ)*x f)≤_
  rw [HT,← Hslack]
  exact Finset.sum_le_sum (fun v _ => le_sub_iff_add_le.mpr (HQ v))

theorem full_blocker_consumes_at_least_rank (ed : E→Finset V) (S : Finset E) (k : ℕ)
    (P : SupportedPlane (fun e : ↥S => ed e.val) (fun _ => 1/(k:ℝ))) (hK : P.k=k)
    (e : E) (he : entirePlaneBlocker ed S e) :
    k≤(planeGround ed S∩ed e).card := by
  classical
  let ed' (e : ↥S) := ed e.val
  let W := planeGround ed S
  let T := W∩ed e
  by_contra! H
  have Hhit (g : ↥S) : (T∩ed' g).Nonempty := by
    obtain ⟨v,hv⟩ := he g.val g.property
    have hh := Finset.mem_inter.mp hv
    have hvW : v∈W := Finset.mem_biUnion.mpr ⟨g.val,g.property,hh.2⟩
    exact ⟨v,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvW,hh.1⟩,hh.2⟩⟩
  have hCard : Fintype.card ↥S=k*(k-1)+1 := by simpa only [hK] using P.label_count
  have hDeg (v : V) (hv : v∈usedVertices ed') : (vertexRow ed' v).card=k :=
    ((P.tight_points v hv).1).trans hK
  obtain ⟨hSize,_⟩ := min_hit_set_has_only_used_points ed' k hCard hDeg T (by change T.card < k at H; omega) Hhit
  exact (lt_irrefl k) (hSize ▸ H)

#print axioms outside_plane_incident_weight_budget
#print axioms full_blocker_consumes_at_least_rank
end
end FKS
