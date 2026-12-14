import Suite.FKSGroupGainStrictTheorem
import Suite.FKSSamplingBlockEliminate
import Suite.FKSEqualityRestriction

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- On a positive basic support, the singleton columns form an
independent square block on their own distinct tight point rows.
Deleting those columns leaves the nonsingleton restriction basic. -/
theorem gain_basic_nonsingleton_restriction (ed : E→Finset V) (x : E→ℝ)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hxp : ∀ e,0<x e)
    (hne : ∀ e,(ed e).Nonempty) :
    (fun e : BigEdge ed=>x e.1)∈(fracSet (fun e : BigEdge ed=>ed e.1)).extremePoints ℝ := by
  classical
  let R := activePlaneRow ed x
  letI : Fintype R := by unfold R activePlaneRow; infer_instance
  let I (e : E) (v : R) := incidence ed v.1 e
  let S := Finset.univ.filter (fun e : E=>(ed e).card=1)
  have hI : LinearIndependent ℝ I := feasible_active_columns_independent ed x hx hxp
  have hmem (e : ↥S) : ∃ v : R,v.1∈ed e.1 := by
    by_contra! H
    have HE : I e.1=0 := funext (fun v=>by simp [I,incidence,H v])
    exact hI.ne_zero e.1 HE
  let point (e : ↥S) : R := (hmem e).choose
  have hp (e : ↥S) : (point e).1∈ed e.1 := (hmem e).choose_spec
  have hLine (e : ↥S) : ed e.1={(point e).1} := by
    have H := (Finset.mem_filter.mp e.2).2
    exact (Finset.card_eq_one.mp H).choose_spec.trans (by
      have H' := (Finset.card_eq_one.mp H).choose_spec
      have J : (point e).1=(Finset.card_eq_one.mp H).choose :=
        Finset.mem_singleton.mp (H' ▸ hp e)
      rw [J])
  have hPinj : Function.Injective point := by
    intro e f H
    apply Subtype.ext
    apply hI.injective
    funext v
    simp [I,incidence,hLine,H]
  let W : Finset R := Finset.univ.image point
  have hc : S.card=W.card := by simp [W,Finset.card_image_of_injective _ hPinj]
  have hZero (e : E) (he : e∈S) (v : R) (hv : v∉W) : I e v=0 := by
    have H : v.1∉ed e := by
      intro h
      rw [hLine ⟨e,he⟩] at h
      exact hv (Finset.mem_image.mpr ⟨⟨e,he⟩,Finset.mem_univ _,Subtype.ext (Finset.mem_singleton.mp h).symm⟩)
    simp [I,incidence,H]
  have hResidual := complement_columns_independent_after_square_block I S W hI hZero hc
  let e' (e : BigEdge ed) : {e : E // e∉S} := ⟨e.1,fun h=>by have HH:=(Finset.mem_filter.mp h).2; have HR:=e.2; omega⟩
  have hNew := hResidual.comp e' (fun _ _ h=>Subtype.ext (congrArg (fun j : {e : E // e∉S}=>j.1) h))
  let ed' (e : BigEdge ed) := ed e.1
  let x' (e : BigEdge ed) := x e.1
  let RR := {v : R // v∉W}
  have hUn (v : RR) (e : E) (he : ¬2≤(ed e).card) : v.1.1∉ed e := by
    have hN := (hne e).card_pos
    have H : e∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    intro h
    have HH := hZero e H v.1 v.2
    simp [I,incidence,h] at HH
  have hTight (v : RR) : MatroidBounds.rankLoad x' (vertexRow ed' v.1.1)=1 := by
    have H := v.1.2
    change (∑ e∈vertexRow ed v.1.1,x e)=1 at H
    unfold MatroidBounds.rankLoad
    unfold vertexRow
    simp only [Finset.sum_filter]
    have HE : (∑ e : BigEdge ed,if v.1.1∈ed' e then x' e else 0)=
        ∑ e,if v.1.1∈ed e then x e else 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun e : E=>2≤(ed e).card))
        (fun _=>by simp) (fun e=>if v.1.1∈ed e then x e else 0)]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases HE : 2≤(ed e).card <;> simp [HE,hUn v e,ed',x']
    rw [HE]
    simpa [vertexRow,Finset.sum_filter] using H
  let f (v : RR) : activePlaneRow ed' x' := ⟨v.1.1,hTight v⟩
  let L : (activePlaneRow ed' x'→ℝ)→ₗ[ℝ](RR→ℝ) :=
    {toFun := fun a v=>a (f v), map_add' := fun _ _=>rfl, map_smul' := fun _ _=>rfl}
  apply active_columns_independent_implies_basic ed' x' (feasible_subtype ed x hx.1 _)
  apply LinearIndependent.of_comp L
  exact hNew

#print axioms gain_basic_nonsingleton_restriction
end
end FKS
