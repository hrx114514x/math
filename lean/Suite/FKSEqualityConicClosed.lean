import Suite.FKSEqualityConicReduction
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {I X : Type} [DecidableEq I] [NormedAddCommGroup X] [NormedSpace ℝ X]

def listCone (v : I → X) (S : Finset I) : Set X :=
  {z | ∃ a : I → ℝ, (∀ i∈S, 0 ≤ a i) ∧ ∑ i∈S,a i • v i=z}

theorem independent_listCone_closed (v : I → X) (S : Finset I)
    (hi : LinearIndependent ℝ (fun i : ↥S => v i.val)) :
    IsClosed (listCone v S) := by
  classical
  let L : (↥S → ℝ) →ₗ[ℝ] X :=
    ∑ i : ↥S, LinearMap.smulRight (LinearMap.proj i) (v i.val)
  have hL (a : ↥S → ℝ) : L a=∑ i : ↥S,a i • v i.val := by
    simp [L,LinearMap.sum_apply]
  have hInj : LinearMap.ker L=(⊥ : Submodule ℝ (↥S → ℝ)) := by
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    rw [hL] at ha
    exact funext ((Fintype.linearIndependent_iff.mp hi) a ha)
  have hClosed := (LinearMap.isClosedEmbedding_of_injective hInj).isClosedMap (Set.Ici 0)
    isClosed_Ici
  have hImage : listCone v S = L '' Set.Ici 0 := by
    ext z
    constructor
    · rintro ⟨a,ha,hz⟩
      refine ⟨fun i : ↥S => a i.val,fun i => ha i.val i.property,?_⟩
      rw [hL]
      exact (Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => a i • v i)).symm.trans hz
    · rintro ⟨a,ha,rfl⟩
      let A (i : I) := if h : i∈S then a ⟨i,h⟩ else 0
      refine ⟨A,fun i hi => ?_,?_⟩
      · simpa only [A,dif_pos hi] using ha ⟨i,hi⟩
      · rw [Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => A i • v i),hL]
        apply Finset.sum_congr rfl
        intro i _
        simp only [A,dif_pos i.property]
  rwa [hImage]

theorem mem_listCone_mono (v : I → X) (S T : Finset I) (hST : S⊆T) {z : X}
    (hz : z∈listCone v S) : z∈listCone v T := by
  classical
  obtain ⟨a,ha,hA⟩ := hz
  let A (i : I) := if i∈S then a i else 0
  refine ⟨A,fun i hi => ?_,?_⟩
  · by_cases h : i∈S
    · simpa [A,h] using ha i h
    · simp [A,h]
  · simp only [A,ite_smul,zero_smul,← Finset.sum_filter]
    have H : T.filter (fun i => i∈S)=S := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun hi => ⟨hST hi,hi⟩⟩
    rwa [H]

/-- The actual finite conic hull is closed: it is a finite union of
    closed images of nonnegative orthants on independent sublists. -/
theorem listCone_closed [Fintype I] (v : I → X) (S : Finset I) :
    IsClosed (listCone v S) := by
  classical
  let Good := {T : Finset I // T⊆S ∧ LinearIndependent ℝ (fun i : ↥T => v i.val)}
  let H (T : Good) := listCone v T.val
  have hU : listCone v S = ⋃ T : Good,H T := by
    ext z
    constructor
    · rintro ⟨a,ha,hz⟩
      obtain ⟨T,hTS,hInd,b,hb,hB⟩ := nonnegative_cone_reduce v S a ha
      exact Set.mem_iUnion.mpr ⟨⟨T,hTS,hInd⟩,b,hb,hB.trans hz⟩
    · intro hz
      obtain ⟨T,hT⟩ := Set.mem_iUnion.mp hz
      exact mem_listCone_mono v T.val S T.property.1 hT
  rw [hU]
  exact isClosed_iUnion_of_finite (fun T => independent_listCone_closed v T.val T.property.2)

theorem listCone_convex (v : I → X) (S : Finset I) : Convex ℝ (listCone v S) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨u,hu,hEq⟩ := hp
  obtain ⟨r,hr,hEr⟩ := hq
  refine ⟨fun i => a*u i+b*r i,fun i hi => add_nonneg (mul_nonneg ha (hu i hi))
    (mul_nonneg hb (hr i hi)),?_⟩
  simp_rw [add_smul,mul_smul]
  rw [Finset.sum_add_distrib,← Finset.smul_sum,← Finset.smul_sum,hEq,hEr]

theorem listCone_zero (v : I → X) (S : Finset I) : 0∈listCone v S :=
  ⟨fun _ => 0,fun _ _ => le_rfl,by simp⟩

theorem listCone_smul (v : I → X) (S : Finset I) (r : ℝ) (hr : 0≤r)
    {z : X} (hz : z∈listCone v S) : r • z∈listCone v S := by
  obtain ⟨a,ha,hEq⟩ := hz
  refine ⟨fun i => r*a i,fun i hi => mul_nonneg hr (ha i hi),?_⟩
  simp_rw [mul_smul]
  rw [← Finset.smul_sum,hEq]

#print axioms listCone_closed
end
end FKS
