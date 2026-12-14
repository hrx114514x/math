import Suite.FKSSamplingContractionBasic
import Suite.FKSGroupCapacityGainTransfer

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_contracted_none_load_bound (ed : E→Finset V) (x : E→ℝ) (S : Finset E)
    (k : ℕ) (hx : Feasible ed x)
    (P : SupportedPlane (fun e : ↥S=>ed e.1) (fun _=>1/(k:ℝ))) (hK : P.k=k) :
    MatroidBounds.rankLoad (fun e : {e : E // e∉S}=>x e.1)
      (vertexRow (fun e=>contractPlaneEdge ed S e.1) none)≤
      (k:ℝ)*(rankFactor k-∑ e∈S,x e) := by
  classical
  let T := Finset.univ.filter (fun e=>e∉S)
  change (∑ e∈Finset.univ.filter (fun e : {e : E // e∉S}=>none∈contractPlaneEdge ed S e.1),x e.1)≤_
  simp_rw [Finset.sum_filter,none_mem_contractPlaneEdge]
  rw [← Finset.sum_subtype T (fun _=>by simp [T]) (fun e=>if planeTouches ed S e then x e else 0)]
  apply le_trans _ (outside_plane_incident_weight_budget ed x S k hx P hK)
  apply Finset.sum_le_sum
  intro e _
  by_cases H : planeTouches ed S e
  · rw [if_pos H]
    have HC : (1:ℝ)≤((planeGround ed S∩ed e).card:ℝ) := by exact_mod_cast H.card_pos
    exact le_mul_of_one_le_left (hx.1 e) HC
  · rw [if_neg H]
    exact mul_nonneg (Nat.cast_nonneg _) (hx.1 e)

theorem gain_plane_inheritance_after_contraction (ed : E→Finset V) (x : E→ℝ) (S : Finset E)
    (k : ℕ) (hx : Feasible ed x) (v₀ : V)
    (P : SupportedPlane (fun e : ↥S=>ed e.1) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (hleak : (k:ℝ)*(rankFactor k-∑ e∈S,x e)<1)
    (hBasic : (fun e : {e : E // e∉S}=>x e.1) ∈
      (fracSet (fun e=>contractPlaneEdge ed S e.1)).extremePoints ℝ)
    (hxp : ∀ e,0<x e)
    (e : {e : E // e∉S})
    (H : HasPositiveLiteralPlane (fun e=>contractPlaneEdge ed S e.1) (fun e=>x e.1) e) :
    HasPositiveLiteralPlane ed x e.1 := by
  classical
  let ec (e : {e : E // e∉S}) := contractPlaneEdge ed S e.1
  let xc (e : {e : E // e∉S}) := x e.1
  obtain ⟨T,he,hpos,j,⟨Q⟩⟩ := H
  have Hinv := Q.weight_exact (⟨e,he⟩ : ↥T)
  have HjR : (j:ℝ)=(Q.k:ℝ) := inv_injective (by simpa only [one_div] using Hinv)
  have Hj : Q.k=j := by exact_mod_cast HjR.symm
  have hTax := (actual_plane_eliminate_active ec xc T j Q Hj hBasic (fun e=>hxp e.1)).1
  have Hnot : none∉planeGround ec T := by
    intro h
    have HQ := hTax none h
    have HF := (gain_contracted_none_load_bound ed x S k hx P hK).trans_lt hleak
    change MatroidBounds.rankLoad xc (vertexRow ec none)<1 at HF
    linarith only [HQ,HF]
  let edT (j : ↥T) := ec j.1
  let φ (u : Option V) := u.getD v₀
  have Hno (u : Option V) (hu : u∈usedVertices edT) : u≠none := by
    intro H
    rw [H] at hu
    exact Hnot ((planeGround_eq_usedVertices ec T).symm ▸ hu)
  have hφ : Set.InjOn φ (usedVertices edT : Set (Option V)) := by
    intro a ha b hb H
    cases a with
    | none => exact (Hno _ ha rfl).elim
    | some a =>
      cases b with
      | none => exact (Hno _ hb rfl).elim
      | some b => exact congrArg some H
  have hProj (j : ↥T) : (edT j).image φ=ed j.1.1 := by
    have HH : ¬planeTouches ed S j.1.1 := fun H=>Hnot (Finset.mem_biUnion.mpr
      ⟨j.1,j.2,(none_mem_contractPlaneEdge ed S _).mpr H⟩)
    ext v
    constructor
    · rintro hv
      obtain ⟨u,hu,He⟩ := Finset.mem_image.mp hv
      cases u with
      | none => exact (HH ((none_mem_contractPlaneEdge ed S _).mp hu)).elim
      | some u =>
        have Hm := (some_mem_contractPlaneEdge ed S j.1.1 u).mp hu
        change u=v at He
        exact He ▸ Hm.1
    · intro hv
      have H₁ : v∉planeGround ed S := fun H=>HH ⟨v,Finset.mem_inter.mpr ⟨H,hv⟩⟩
      exact Finset.mem_image.mpr ⟨some v,(some_mem_contractPlaneEdge ed S _ _).mpr ⟨hv,H₁⟩,rfl⟩
  have HQ := Q.project_vertices edT (fun _=>1/(j:ℝ)) φ hφ
  have EE : (fun j : ↥T=>(edT j).image φ)=(fun j=>ed j.1.1) := funext hProj
  rw [EE] at HQ
  apply literal_plane_subtype_lift ed x (fun e=>e∉S) e
  exact ⟨T,he,hpos,j,⟨HQ⟩⟩

#print axioms gain_plane_inheritance_after_contraction
end
end FKS
