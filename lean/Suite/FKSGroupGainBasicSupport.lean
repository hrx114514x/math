import Suite.FKSGroupGainRigidityClosed
import Suite.FKSGroupGainBasicRational
import Suite.FKSGroupCapacityRestrictBasic

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3300000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_fracSet_eq_unit_capacity (ed : E→Finset V) (hne : ∀ e,(ed e).Nonempty) :
    fracSet ed=capacitySet ed (fun _=>1) := by
  ext x
  constructor
  · intro hx
    exact ⟨fun e=>⟨hx.1 e,feasible_coordinate_le_one ed hne x hx e⟩,fun v=>by simpa using hx.2 v⟩
  · intro hx
    exact ⟨fun e=>(hx.1 e).1,fun v=>by simpa using hx.2 v⟩

theorem gain_positive_support_extreme (ed : E→Finset V) (x : E→ℝ)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hne : ∀ e,(ed e).Nonempty) :
    (fun e : {e : E // 0<x e}=>x e.1)∈
      (fracSet (fun e : {e : E // 0<x e}=>ed e.1)).extremePoints ℝ := by
  classical
  let P (e : E) := 0<x e
  have H₀ (e : E) (he : ¬P e) : x e=0 := le_antisymm (le_of_not_gt he) (hx.1.1 e)
  have Hx : x∈(capacitySet ed (fun _=>1)).extremePoints ℝ := gain_fracSet_eq_unit_capacity ed hne ▸ hx
  have H := capacity_restricted_extreme ed (fun _=>1) P x Hx (fun e he=>Or.inl (H₀ e he))
  have HE : capacityForcedOutside P x=∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨_,hE,hX⟩ := Finset.mem_filter.mp he
    have := H₀ e hE
    linarith only [hX,this]
  dsimp only at H
  rw [HE] at H
  have HQ : (fun v : V=>1-projectedDegree ed ∅ v)=(fun _=>1) := by funext v; simp [projectedDegree]
  rw [HQ,← gain_fracSet_eq_unit_capacity (fun e : {e // P e}=>ed e.1) (fun e=>hne e.1)] at H
  exact H

theorem gain_basic_nonnegative_support_law (ed : E→Finset V) (x : E→ℝ)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hr : ∀ e,2≤(ed e).card) :
    ∃ law,Law ed law ∧
      ∀ e,noPlaneGainCoefficient (1/10^28) ed x e*x e≤marginal law e := by
  classical
  let P (e : E) := 0<x e
  let A := {e : E // P e}
  let ed' (e : A) := ed e.1
  let x' (e : A) := x e.1
  have hne (e : E) : (ed e).Nonempty := Finset.card_pos.mp ((by decide : 0<2).trans_le (hr e))
  have HX : x'∈(fracSet ed').extremePoints ℝ := gain_positive_support_extreme ed x hx hne
  obtain ⟨w,hw⟩ := gain_positive_basic_rational ed' x' HX (fun e=>e.2)
  obtain ⟨p,hp,hMarg⟩ := gain_basic_recursive_law gain_rank_rigidity_certificate V A ed' x' w hw HX
    (fun e=>e.2) (fun e=>hr e.1)
  let f : A ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let sample (m : Finset A) : Finset E := m.map f
  let q := pushWeights sample p
  have HQ : Law ed q := pushWeights_law ed sample p hp.1 hp.2.1 (fun m hm=>by
    intro i hi j hj hij
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
    exact hp.2.2 m hm a ha b hb (fun H=>hij (congrArg f H)))
  refine ⟨q,HQ,fun e=>?_⟩
  by_cases he : P e
  · let e' : A := ⟨e,he⟩
    have HM : marginal q e=marginal p e' := by
      rw [pushWeights_marginal]
      unfold marginal
      apply Finset.sum_congr rfl
      intro m _
      have H : e∈sample m ↔ e'∈m := by
        constructor
        · rintro H
          obtain ⟨g,hg,hE⟩ := Finset.mem_map.mp H
          have H' : g=e' := Subtype.ext hE
          exact H' ▸ hg
        · intro H
          exact Finset.mem_map.mpr ⟨e',H,rfl⟩
      simp [H]
    have Hmono := noPlaneGainCoefficient_subtype_mono (1/10^28) (by norm_num) ed x P e' (hne e)
    exact (mul_le_mul_of_nonneg_right Hmono (hx.1.1 e)).trans ((hMarg e').trans_eq HM.symm)
  · have HE : x e=0 := le_antisymm (le_of_not_gt he) (hx.1.1 e)
    rw [HE,mul_zero]
    exact Finset.sum_nonneg (fun m _=>by split <;> simp [HQ.1])

#print axioms gain_basic_nonnegative_support_law
end
end FKS
