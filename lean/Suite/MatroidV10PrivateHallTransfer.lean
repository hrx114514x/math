import Suite.MatroidV10PrivateAvailability

namespace MatroidBounds
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E G Ω : Type} [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] [Fintype Ω]

private theorem private_eval_objective (f : (E → ℝ) →L[ℝ] ℝ) (y : E → ℝ) :
    f y = Critical.objective (fun e => f (Pi.single e 1)) y := by
  classical
  have e : (∑ e : E, y e • ((Pi.single e 1) : E → ℝ)) = y := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero]
    simp [Finset.sum_ite_eq,Finset.sum_ite_eq']
  calc
    _ = f (∑ e : E, y e • ((Pi.single e 1) : E → ℝ)) := congrArg f e.symm
    _ = _ := by
      rw [map_sum, Critical.objective]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]

/-- Exact marginal transfer from group Hall inequalities. We construct
    objective-maximizing legal choices in every sample, then use separation
    to obtain a single exact marginal law for all coordinates. -/
theorem private_group_hall_transfer
    (x : E → ℝ) (hx : ∀ e,0≤x e) (group : E → G)
    (μ : Ω → ℝ) (hμ : ∀ o,0≤μ o) (hSum : ∑ o : Ω,μ o=1)
    (avail : Ω → E → Prop) (valid : Finset E → Prop)
    (hValid : ∀ o, 0<μ o → ∀ S : Finset E, (∀ e∈S,avail o e) →
      (∀ g, (S.filter (fun e => group e=g)).card≤1) → valid S)
    (hHall : ∀ g A, A⊆Finset.univ.filter (fun e => group e=g) →
      rankLoad x A ≤ ∑ o : Ω, if ∃ e∈A,avail o e then μ o else 0) :
    x∈Critical.LawHull valid := by
  classical
  let groupSet (g : G) := (Finset.univ : Finset E).filter (fun e => group e=g)
  have hObj (w : E → ℝ) :
      ∃ p, Critical.Law valid p ∧ Critical.objective w x≤∑ S : Finset E,p S*Critical.matchingScore w S := by
    have hxg (g : G) := private_weighted_hall_objective (groupSet g) x w hx μ hμ avail (hHall g)
    choose P hP using hxg
    let S (o : Ω) := (Finset.univ : Finset G).biUnion (fun g => P g o)
    have hDis (o : Ω) : Set.PairwiseDisjoint (↑(Finset.univ : Finset G) : Set G) (fun g => P g o) := by
      intro g _ h _ hne
      apply Finset.disjoint_left.mpr
      intro e heg heh
      have hg := Finset.mem_filter.mp (((hP g).1 o).2.1 heg)
      have hh := Finset.mem_filter.mp (((hP h).1 o).2.1 heh)
      exact hne (hg.2.symm.trans hh.2)
    have hF (o : Ω) (g : G) : (S o).filter (fun e => group e=g)=P g o := by
      ext e
      constructor
      · intro h
        obtain ⟨he,hg⟩ := Finset.mem_filter.mp h
        obtain ⟨j,_,hej⟩ := Finset.mem_biUnion.mp he
        have hj := (Finset.mem_filter.mp (((hP j).1 o).2.1 hej)).2
        have hEq : j=g := hj.symm.trans hg
        exact hEq ▸ hej
      · intro h
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,h⟩,
          (Finset.mem_filter.mp (((hP g).1 o).2.1 h)).2⟩
    let p := Critical.pushWeights S μ
    have hp : Critical.Law valid p := by
      apply Critical.pushWeights_law valid S μ hμ hSum
      intro o ho
      apply hValid o ho
      · intro e he
        obtain ⟨g,_,h⟩ := Finset.mem_biUnion.mp he
        exact ((hP g).1 o).2.2 _ h
      · intro g
        rw [hF]
        exact ((hP g).1 o).1
    refine ⟨p,hp,?_⟩
    have hxSum : (∑ g : G,∑ e ∈ groupSet g,w e*x e)=Critical.objective w x :=
      Finset.sum_fiberwise Finset.univ group (fun e => w e*x e)
    have hPsum := Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun g _ => (hP g).2)
    rw [hxSum,Finset.sum_comm] at hPsum
    have hSsum (o : Ω) : (∑ g : G,μ o*rankLoad w (P g o))=μ o*Critical.matchingScore w (S o) := by
      rw [← Finset.mul_sum]
      congr 1
      unfold rankLoad Critical.matchingScore S
      rw [Finset.sum_biUnion (hDis o)]
    simp_rw [hSsum] at hPsum
    have hPush : (∑ F : Finset E,p F*Critical.matchingScore w F) =
        ∑ o : Ω,μ o*Critical.matchingScore w (S o) := by
      simp only [p,Critical.pushWeights,Finset.sum_mul,ite_mul,zero_mul]
      rw [Finset.sum_comm]
      simp
    rwa [hPush]
  apply Classical.byContradiction
  intro hBad
  obtain ⟨f,z,hf,hz⟩ := geometric_hahn_banach_closed_point
    (Critical.lawHull_convex valid) (Critical.lawHull_compact valid).isClosed hBad
  let w (e : E) := f (Pi.single e 1)
  obtain ⟨p,hp,hw⟩ := hObj w
  have hm : Critical.marginal p∈Critical.LawHull valid := ⟨p,hp,fun _ => rfl⟩
  have hsep := hf (Critical.marginal p) hm
  rw [private_eval_objective] at hsep hz
  change Critical.objective w (Critical.marginal p)<z at hsep
  change z<Critical.objective w x at hz
  rw [Critical.mean_matchingScore] at hw
  linarith only [hsep,hz,hw]

#print axioms private_group_hall_transfer
end
end MatroidBounds
