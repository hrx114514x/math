import Suite.FKSGroupGainBasicSupport
import Suite.FKSEqualityRestriction
import Suite.FKSGroupCapacityGainSharpExponent

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_nonsingleton_law_positive (ed : E→Finset V) (x : E→ℝ)
    (hr : ∀ e,2≤(ed e).card) (hx : Feasible ed x) (hxp : ∀ e,0<x e) :
    ∃ law,Law ed law ∧ ∀ e,marginal law e=noPlaneGainCoefficient (1/10^28) ed x e*x e := by
  classical
  let g := noPlaneGainCoefficient (1/10^28) ed x
  let L : (E→ℝ)→ₗ[ℝ](E→ℝ) :=
    { toFun := fun y e=>g e*y e
      map_add' := fun y z=>funext (fun e=>mul_add _ _ _)
      map_smul' := fun a y=>funext (fun e=>mul_left_comm _ _ _) }
  have hne (e : E) : (ed e).Nonempty := Finset.card_pos.mp ((by decide : 0<2).trans_le (hr e))
  let OK := (L : (E→ℝ)→(E→ℝ)) ⁻¹' LawHull ed
  have hCont : Continuous L := continuous_pi (fun e=> continuous_const.mul (continuous_apply e))
  have hConv : Convex ℝ OK := (lawHull_convex ed).linear_preimage L
  have hClosed : IsClosed OK := (lawHull_compact ed).isClosed.preimage hCont
  have hSub : (fracSet ed).extremePoints ℝ⊆OK := by
    intro y hy
    have hMono (e : E) : g e≤noPlaneGainCoefficient (1/10^28) ed y e := by
      unfold g noPlaneGainCoefficient
      apply mul_le_mul_of_nonneg_left _ (sampling_discount_nonneg (hne e).card_pos)
      by_cases H : HasPositiveLiteralPlane ed x e
      · rw [if_neg (fun J=>J.2 H)]
        have Hω : (0:ℝ)≤(1/10^28)/((ed e).card:ℝ)^3 := by positivity
        split
        · linarith only [Hω]
        · exact le_rfl
      · have HY : ¬HasPositiveLiteralPlane ed y e := by
          rintro ⟨T,hE,hP,k,hS⟩
          exact H ⟨T,hE,fun i _=>hxp i,k,hS⟩
        rw [if_pos ⟨hr e,H⟩,if_pos ⟨hr e,HY⟩]
    obtain ⟨p,hp,hMarg⟩ := gain_basic_nonnegative_support_law ed y hy hr
    obtain ⟨q,hq,hQ⟩ := matching_law_thin_to_targets ed p hp (L y) (fun e=>⟨
      mul_nonneg (noPlaneGainCoefficient_bounds _ (by norm_num) (by norm_num) ed x e (hne e)).1 (hy.1.1 e),
      (mul_le_mul_of_nonneg_right (hMono e) (hy.1.1 e)).trans (hMarg e)⟩)
    exact ⟨q,hq,hQ⟩
  have H := closure_minimal (convexHull_min hSub hConv) hClosed
  rw [closure_convexHull_extremePoints (fracSet_compact ed hne) (fracSet_convex ed)] at H
  exact H hx

theorem gain_nonsingleton_law (ed : E→Finset V) (x : E→ℝ)
    (hr : ∀ e,2≤(ed e).card) (hx : Feasible ed x) :
    ∃ law,Law ed law ∧ ∀ e,noPlaneGainCoefficient (1/10^28) ed x e*x e≤marginal law e := by
  classical
  let P (e : E) := 0<x e
  let A := {e : E // P e}
  let ed' (e : A) := ed e.1
  let x' (e : A) := x e.1
  have hne (e : E) : (ed e).Nonempty := Finset.card_pos.mp ((by decide : 0<2).trans_le (hr e))
  obtain ⟨p,hp,hMarg⟩ := gain_nonsingleton_law_positive ed' x' (fun e=>hr e.1)
    (feasible_subtype ed x hx P) (fun e=>e.2)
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
    exact (mul_le_mul_of_nonneg_right Hmono (hx.1 e)).trans_eq ((hMarg e').symm.trans HM.symm)
  · have HE : x e=0 := le_antisymm (le_of_not_gt he) (hx.1 e)
    rw [HE,mul_zero]
    unfold marginal
    exact Finset.sum_nonneg (fun m _=>by split <;> simp [HQ.1])

theorem gain_integer_capacity_all_cases (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hx : CapacityFeasible ed b x) :
    ∃ p : Finset E→ℝ,CapacityLaw ed b p ∧
      ∀ e,marginal p e=noPlaneGainCoefficient (1/10^28) ed x e*x e := by
  classical
  apply integer_capacity_of_origin_dominating ed b x (noPlaneGainCoefficient (1/10^28) ed x) hne hx
    (fun e h=>noPlaneGainCoefficient_rank_one _ ed x e h)
    (fun e=>noPlaneGainCoefficient_bounds _ (by norm_num) (by norm_num) ed x e (hne e))
  intro B U P _ _ _ _ C
  have hRank (p : P) : 2≤(C.cloned p).card := by
    rw [C.origin_rank]
    exact (C.origin p).2
  obtain ⟨p,hp,hGain⟩ := gain_nonsingleton_law C.cloned C.weight hRank C.weight_feasible
  refine ⟨p,hp,fun e=>?_⟩
  have Hembed := noPlaneGainCoefficient_subtype_mono (1/10^28) (by norm_num) ed x (fun e=>2≤(ed e).card)
    (C.origin e) (hne (C.origin e).1)
  have Hclone := C.noPlaneGainCoefficient_mono (1/10^28) (by norm_num) e (hne (C.origin e).1)
  exact (mul_le_mul_of_nonneg_right (Hembed.trans Hclone) (C.weight_feasible.1 e)).trans (hGain e)

theorem gain_unit_capacity_all_cases : UnitNoPlaneGain (1/10^28) := by
  classical
  intro V E _ _ _ _ ed x hne hx
  have Hcap : CapacityFeasible ed (fun _=>1) x := by
    refine ⟨fun e=>⟨hx.1 e,feasible_coordinate_le_one ed hne x hx e⟩,fun v=>?_⟩
    simpa using hx.2 v
  obtain ⟨p,hp,hM⟩ := gain_integer_capacity_all_cases ed (fun _=>1) x hne Hcap
  refine ⟨p,⟨hp.1,hp.2.1,?_⟩,fun e=>(hM e).ge⟩
  intro m hm e he f hf hEF
  apply Finset.disjoint_left.mpr
  intro v hE hF
  have HD := (hp.2.2 m hm) v
  exact hEF (Finset.card_le_one.mp HD e (Finset.mem_filter.mpr ⟨he,hE⟩) f (Finset.mem_filter.mpr ⟨hf,hF⟩))

#print axioms gain_integer_capacity_all_cases
#print axioms gain_unit_capacity_all_cases
end
end FKS
