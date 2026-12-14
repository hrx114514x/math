import Suite.FKSGroupGainPlaneInheritance
import Suite.FKSSamplingPlaneSlack
import Suite.FKSSamplingPlaneDetection

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def GainSupportedSaturatedPlane (ed : E→Finset V) (x : E→ℝ) (e : E) : Prop :=
  ∃ T : Finset E,e∈T ∧ Nonempty (SupportedPlane (fun j : ↥T=>ed j.1) (fun j=>x j.1))

theorem gain_saturated_plane_subtype_lift (ed : E→Finset V) (x : E→ℝ)
    (Q : E→Prop) [DecidablePred Q] (e : {e // Q e})
    (H : GainSupportedSaturatedPlane (fun f : {e // Q e} => ed f.1) (fun f => x f.1) e) :
    GainSupportedSaturatedPlane ed x e.1 := by
  classical
  obtain ⟨T,hE,⟨S⟩⟩ := H
  let F := T.map (⟨Subtype.val,Subtype.val_injective⟩ : {e // Q e} ↪ E)
  let forward (f : T) : F := ⟨f.1.1,Finset.mem_map.mpr ⟨f.1,f.2,rfl⟩⟩
  have hBij : Function.Bijective forward := by
    refine ⟨fun a b H => Subtype.ext (Subtype.ext (congrArg (fun f : F => f.1) H)),?_⟩
    intro f
    obtain ⟨g,hg,Hg⟩ := Finset.mem_map.mp f.2
    exact ⟨⟨g,hg⟩,Subtype.ext Hg⟩
  let Eqv : T ≃ F := Equiv.ofBijective forward hBij
  refine ⟨F,Finset.mem_map.mpr ⟨e,hE,rfl⟩,?_⟩
  have HS := S.reindex _ _ Eqv.symm
  have HX (f : F) : (Eqv.symm f).1.1=f.1 := congrArg Subtype.val (Eqv.apply_symm_apply f)
  have HE : (fun f : F=>ed (Eqv.symm f).1.1)=(fun f=>ed f.1) := funext fun f=>congrArg ed (HX f)
  have Hx : (fun f : F=>x (Eqv.symm f).1.1)=(fun f=>x f.1) := funext fun f=>congrArg x (HX f)
  change SupportedPlane (fun f : F=>ed (Eqv.symm f).1.1) (fun f=>x (Eqv.symm f).1.1) at HS
  rw [HE,Hx] at HS
  exact ⟨HS⟩

theorem gain_saturated_plane_inheritance (ed : E→Finset V) (x : E→ℝ) (S : Finset E)
    (k : ℕ) (hx : Feasible ed x) (v₀ : V)
    (P : SupportedPlane (fun e : ↥S=>ed e.1) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (hleak : (k:ℝ)*(rankFactor k-∑ e∈S,x e)<1)
    (hBasic : (fun e : {e : E // e∉S}=>x e.1) ∈
      (fracSet (fun e=>contractPlaneEdge ed S e.1)).extremePoints ℝ)
    (hxp : ∀ e,0<x e)
    (e : {e : E // e∉S})
    (H : GainSupportedSaturatedPlane (fun e=>contractPlaneEdge ed S e.1) (fun e=>x e.1) e) :
    GainSupportedSaturatedPlane ed x e.1 := by
  classical
  let ec (e : {e : E // e∉S}) := contractPlaneEdge ed S e.1
  let xc (e : {e : E // e∉S}) := x e.1
  obtain ⟨T,he,⟨Q⟩⟩ := H
  have hWeight : (fun j : ↥T=>xc j.1)=(fun _=>1/(Q.k:ℝ)) := funext Q.weight_exact
  let P₀ : SupportedPlane (fun j : ↥T=>ec j.1) (fun _=>1/(Q.k:ℝ)) := hWeight ▸ Q
  have hCast (a b : ↥T→ℝ) (H : a=b) (P : SupportedPlane (fun j : ↥T=>ec j.1) a) :
      (show SupportedPlane (fun j : ↥T=>ec j.1) b from H ▸ P).k=P.k := by
    subst b
    rfl
  have hRank : P₀.k=Q.k := hCast _ _ hWeight Q
  have hTax := (actual_plane_eliminate_active ec xc T Q.k P₀ hRank hBasic (fun e=>hxp e.1)).1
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
  have HQ := Q.project_vertices edT (fun j=>xc j.1) φ hφ
  have EE : (fun j : ↥T=>(edT j).image φ)=(fun j=>ed j.1.1) := funext hProj
  rw [EE] at HQ
  apply gain_saturated_plane_subtype_lift ed x (fun e=>e∉S) e
  exact ⟨T,he,⟨HQ⟩⟩

theorem gain_literal_plane_zero_deficit_saturated (ed : E→Finset V) (x : E→ℝ)
    (S : Finset E) (k : ℕ) (P : SupportedPlane (fun j : ↥S=>ed j.1) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (hx : Feasible ed x) (hβ : rankFactor k-∑ j∈S,x j=0) (e : E) (he : e∈S) :
    GainSupportedSaturatedPlane ed x e := by
  classical
  have HW (j : ↥S) : x j.1=1/(k:ℝ) := by
    have H := actual_plane_each_line_near_uniform _ (fun j : ↥S=>x j.1) k P hK
      (plane_finset_restricted_feasible ed x S hx) j
    dsimp only at H
    rw [← Finset.sum_subtype S (fun _=>Iff.rfl) x,hβ] at H
    exact le_antisymm (by simpa using H.2) (by simpa using H.1)
  have H : (fun j : ↥S=>x j.1)=(fun _=>1/(k:ℝ)) := funext HW
  exact ⟨S,he,⟨H.symm ▸ P⟩⟩

#print axioms gain_saturated_plane_inheritance
#print axioms gain_literal_plane_zero_deficit_saturated
end
end FKS
