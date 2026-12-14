import Suite.FKSGroupCapacityGainCoeff
import Suite.FKSGroupCapacityOriginFull

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem literal_plane_subtype_lift (ed : E→Finset V) (x : E→ℝ)
    (Q : E→Prop) [DecidablePred Q] (e : {e // Q e})
    (H : HasPositiveLiteralPlane (fun f : {e // Q e} => ed f.1) (fun f => x f.1) e) :
    HasPositiveLiteralPlane ed x e.1 := by
  classical
  obtain ⟨T,hE,hPos,k,⟨S⟩⟩ := H
  let F := T.map (⟨Subtype.val,Subtype.val_injective⟩ : {e // Q e} ↪ E)
  let forward (f : T) : F := ⟨f.1.1,Finset.mem_map.mpr ⟨f.1,f.2,rfl⟩⟩
  have hBij : Function.Bijective forward := by
    refine ⟨fun a b H => Subtype.ext (Subtype.ext (congrArg (fun f : F => f.1) H)),?_⟩
    intro f
    obtain ⟨g,hg,Hg⟩ := Finset.mem_map.mp f.2
    exact ⟨⟨g,hg⟩,Subtype.ext Hg⟩
  let Eqv : T ≃ F := Equiv.ofBijective forward hBij
  refine ⟨F,Finset.mem_map.mpr ⟨e,hE,rfl⟩,?_,k,?_⟩
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp hf
    exact hPos g hg
  · have HS := S.reindex _ _ Eqv.symm
    have HX (f : F) : (Eqv.symm f).1.1=f.1 := congrArg Subtype.val (Eqv.apply_symm_apply f)
    have HE : (fun f : F => ed (Eqv.symm f).1.1)=(fun f => ed f.1) := funext fun f => congrArg ed (HX f)
    change SupportedPlane (fun f : F => ed (Eqv.symm f).1.1) (fun _ => 1/(k:ℝ)) at HS
    rw [HE] at HS
    exact ⟨HS⟩

theorem noPlaneGainCoefficient_subtype_mono (ω : ℝ) (hω : 0≤ω)
    (ed : E→Finset V) (x : E→ℝ) (Q : E→Prop) [DecidablePred Q]
    (e : {e // Q e}) (he : (ed e.1).Nonempty) :
    noPlaneGainCoefficient ω ed x e.1≤
      noPlaneGainCoefficient ω (fun f : {e // Q e} => ed f.1) (fun f => x f.1) e := by
  classical
  have hD : 0≤discount (ed e.1).card := (div_pos one_pos (rankFactor_pos he.card_pos)).le
  have hR : 0≤ω/((ed e.1).card:ℝ)^3 := by positivity
  unfold noPlaneGainCoefficient
  apply mul_le_mul_of_nonneg_left _ hD
  by_cases H : 2≤(ed e.1).card ∧ ¬HasPositiveLiteralPlane ed x e.1
  · have HM : ¬HasPositiveLiteralPlane (fun f : {e // Q e} => ed f.1) (fun f => x f.1) e :=
      fun HN => H.2 (literal_plane_subtype_lift ed x Q e HN)
    rw [if_pos H,if_pos ⟨H.1,HM⟩]
  · rw [if_neg H]
    split <;> linarith only [hR]

/-- The full integer-capacity relative-gain transfer, conditional only
on the corresponding unit-capacity gain. Exact ordinary targets and
the enhanced no-plane targets are attained concurrently; singleton
labels remain unchanged. -/
theorem integer_capacity_no_plane_gain_transfer (ω : ℝ) (h0 : 0≤ω) (h1 : ω≤1)
    (hGain : UnitNoPlaneGain ω)
    (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hx : CapacityFeasible ed b x) :
    ∃ p : Finset E→ℝ,CapacityLaw ed b p ∧
      ∀ e,marginal p e=noPlaneGainCoefficient ω ed x e*x e := by
  classical
  apply integer_capacity_of_origin_dominating ed b x (noPlaneGainCoefficient ω ed x) hne hx
    (fun e h => noPlaneGainCoefficient_rank_one ω ed x e h)
    (fun e => noPlaneGainCoefficient_bounds ω h0 h1 ed x e (hne e))
  intro B U P _ _ _ _ C
  have hC (p : P) : (C.cloned p).Nonempty := by
    apply Finset.card_pos.mp
    rw [C.origin_rank]
    exact (hne (C.origin p).1).card_pos
  obtain ⟨p,hp,hGain⟩ := hGain U P C.cloned C.weight hC C.weight_feasible
  refine ⟨p,hp,fun e => ?_⟩
  have Hembed := noPlaneGainCoefficient_subtype_mono ω h0 ed x (fun e => 2≤(ed e).card)
    (C.origin e) (hne (C.origin e).1)
  have Hclone := C.noPlaneGainCoefficient_mono ω h0 e (hne (C.origin e).1)
  exact (mul_le_mul_of_nonneg_right (Hembed.trans Hclone) (C.weight_feasible.1 e)).trans (hGain e)

#print axioms integer_capacity_no_plane_gain_transfer
end
end FKS
