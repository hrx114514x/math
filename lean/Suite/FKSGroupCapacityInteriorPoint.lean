import Suite.FKSGroupCapacityInterior
import Suite.FKSGroupCapacityPrescribedFace
import Suite.FKSEqualityExposedDirections

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacityLawHull_convex (ed : E→Finset V) (b : V→ℕ) :
    Convex ℝ (CapacityLawHull ed b) := by
  intro x hx y hy a d ha hd had
  obtain ⟨p,hp,hx⟩ := hx
  obtain ⟨q,hq,hy⟩ := hy
  let r (m : Finset E) := a*p m+d*q m
  refine ⟨r,⟨fun m => add_nonneg (mul_nonneg ha (hp.1 m)) (mul_nonneg hd (hq.1 m)),?_,?_⟩,?_⟩
  · simp [r,Finset.sum_add_distrib,← Finset.mul_sum,hp.2.1,hq.2.1,had]
  · intro m hm
    by_contra hbad
    have hpz : p m=0 := le_antisymm (le_of_not_gt fun h => hbad (hp.2.2 m h)) (hp.1 m)
    have hqz : q m=0 := le_antisymm (le_of_not_gt fun h => hbad (hq.2.2 m h)) (hq.1 m)
    simpa [r,hpz,hqz] using hm
  · intro e
    change marginal r e=a*x e+d*y e
    rw [← hx,← hy]
    simp only [marginal,r]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases he : e∈m <;> simp_all

theorem capacityLawHull_interior_nonempty (ed : E→Finset V) (b : V→ℕ) (hb : ∀ v,1≤b v) :
    (interior (CapacityLawHull ed b)).Nonempty := by
  classical
  let U : Set (E→ℝ) := {x | (∀ e,0<x e) ∧ (∑ e,x e)<1}
  have hU : IsOpen U := by
    have HE : U=(⋂ e : E,{x : E→ℝ | 0<x e}) ∩ {x | (∑ e,x e)<1} := by
      ext x
      simp [U]
    rw [HE]
    exact (isOpen_iInter_of_finite (fun e => isOpen_lt continuous_const (continuous_apply e))).inter
      (isOpen_lt (continuous_finset_sum _ fun e _ => continuous_apply e) continuous_const)
  have hsub : U⊆CapacityLawHull ed b := by
    intro x hx
    have hX : (∀ e,0<x e) ∧ (∑ e,x e)<1 := hx
    have hb₀ (e : E) : 0≤x e ∧ x e≤1 := by
      refine ⟨(hX.1 e).le,?_⟩
      exact (Finset.single_le_sum (f:=x) (fun f _ => (hX.1 f).le) (Finset.mem_univ e)).trans hX.2.le
    obtain ⟨p,hp,hm⟩ := uniform_capacity_marginal_law 1 x hb₀ (by simpa only [Nat.cast_one] using hX.2.le)
    refine ⟨p,⟨hp.1,hp.2.1,?_⟩,hm⟩
    intro m hp₀ v
    exact ((Finset.card_filter_le m _).trans (hp.2.2 _ hp₀)).trans (hb v)
  let x : E→ℝ := fun _ => 1/((Fintype.card E:ℝ)+1)
  have hX : x∈U := by
    change (∀ e,0<x e) ∧ (∑ e,x e)<1
    constructor
    · intro e
      exact div_pos one_pos (by positivity)
    · simp only [x,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div]
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<(Fintype.card E:ℝ)+1)).mpr
      linarith only
  exact ⟨x,interior_maximal hsub hU hX⟩

/-- The manuscript's actual topological interior conclusion, not
only vanishing of candidate supporting-price vectors. -/
theorem integer_capacity_FKS_interior_all_ge_two
    (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (hr : ∀ e,2≤(ed e).card) (hb : ∀ v,2≤b v)
    (hx : CapacityFeasible ed b x) (hPos : ∀ e,0<x e) :
    edgeMass ed x∈interior (CapacityLawHull ed b) := by
  classical
  let K := CapacityLawHull ed b
  let y := edgeMass ed x
  have hK := capacityLawHull_convex ed b
  have hI : (interior K).Nonempty :=
    capacityLawHull_interior_nonempty ed b (fun v => (by decide : 1≤2).trans (hb v))
  by_contra h
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hK.interior isOpen_interior h
  have hclosed : ∀ z∈K,f z≤f y := by
    intro z hz
    have HF : closure (interior K)⊆{z : E→ℝ | f z≤f y} :=
      closure_minimal (fun z hz => (hf z hz).le) (isClosed_le f.continuous continuous_const)
    have HZ : z∈closure (interior K) := by
      rw [hK.closure_interior_eq_closure_of_nonempty_interior hI]
      exact subset_closure hz
    exact HF HZ
  let w (e : E) := f (Pi.single e 1)
  have hSupp : SupportsCapacityPrice ed b w (edgeMass ed x) := by
    intro m hm
    have HZ : indicatorReal m∈K := by
      let p (n : Finset E) : ℝ := if n=m then 1 else 0
      refine ⟨p,⟨fun n => by unfold p; split <;> norm_num,by simp [p],?_⟩,?_⟩
      · intro n hn
        by_cases H : n=m
        · exact H.symm ▸ hm
        · simp [p,H] at hn
      · intro e
        unfold marginal indicatorReal
        rw [show (∑ n,if e∈n then p n else 0)=(∑ n,if n=m then (if e∈n then (1:ℝ) else 0) else 0) from ?_]
        · simp
        · apply Finset.sum_congr rfl
          intro n _
          by_cases he : e∈n <;> by_cases H : n=m <;> simp [p,he,H]
    have HS := hclosed _ HZ
    rw [contLinear_price_representation f (indicatorReal m),contLinear_price_representation f y,
      objective_indicator] at HS
    exact HS
  have hZero : ∀ e,w e=0 := capacity_nonsingleton_boundary_price_zero ed b x w hr hb hx hPos hSupp
  have Hf0 (z : E→ℝ) : f z=0 := by
    rw [contLinear_price_representation]
    change (∑ e,w e*z e)=0
    simp [hZero]
  obtain ⟨z,hz⟩ := hI
  have Hbad := hf z hz
  rw [Hf0 z,Hf0 y] at Hbad
  exact (lt_irrefl _) Hbad

#print axioms integer_capacity_FKS_interior_all_ge_two
end
end FKS
