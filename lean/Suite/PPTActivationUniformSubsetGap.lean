import Suite.PPTActivationMeanGap

namespace PPTActivationProjectionGap
open PPTActivationOperator
open scoped InnerProductSpace BigOperators
noncomputable section

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [ProperSpace H] [Fintype I] [DecidableEq I]

def UniformSubsetMean (Q : I→Op H) (S : Finset I) : Op H :=
  (S.card:ℂ)⁻¹•∑ i∈S,Q i

def SpanningProjectionSubset (Q : I→Op H) (S : Finset I) : Prop :=
  S.Nonempty ∧ ∀ x : H,(∀ i∈S,Q i x=x)→x=0

theorem good_subset_projection_mean_norm_lt_one (Q : I→Op H) (S : Finset I)
    (hQ : ∀ i,IsProjection (Q i)) (good : SpanningProjectionSubset Q S) :
    ‖UniformSubsetMean Q S‖<1 := by
  obtain ⟨i,hi⟩:=good.1
  letI : Nonempty {i : I // i∈S} := ⟨⟨i,hi⟩⟩
  have H := uniform_projection_mean_norm_lt_one
    (fun j : {i : I // i∈S}=>Q j) (fun j=>hQ j)
      (fun x h=>good.2 x (fun a ha=>h ⟨a,ha⟩))
  have E : (∑ j : {i : I // i∈S},Q j) = ∑ j∈S,Q j := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach S Q
  simpa only [UniformSubsetMean,Fintype.card_coe,Complex.ofReal_natCast,E] using H

/-- A single strict gap works for every true spanning subset of the
finite label list, regardless of what Bob vector and earlier
internal state selected that subset. -/
theorem uniform_gap_all_spanning_projection_subsets (Q : I→Op H)
    (hQ : ∀ i,IsProjection (Q i)) :
    ∃ c : ℝ,0≤c ∧ c<1 ∧ ∀ S,SpanningProjectionSubset Q S→‖UniformSubsetMean Q S‖≤c := by
  classical
  let G := Finset.univ.filter (SpanningProjectionSubset Q)
  let V := insert (0:ℝ) (G.image (fun S=>‖UniformSubsetMean Q S‖))
  have zeroV : (0:ℝ)∈V := Finset.mem_insert_self _ _
  let c := V.max' ⟨0,zeroV⟩
  refine ⟨c,Finset.le_max' _ _ zeroV,?_,?_⟩
  · have cV := Finset.max'_mem V ⟨0,zeroV⟩
    rcases Finset.mem_insert.mp cV with c0|cs
    · change c=0 at c0
      rw [c0]
      exact zero_lt_one
    · obtain ⟨S,hS,eS⟩:=Finset.mem_image.mp cs
      change ‖UniformSubsetMean Q S‖=c at eS
      rw [←eS]
      exact good_subset_projection_mean_norm_lt_one Q S hQ (Finset.mem_filter.mp hS).2
  · intro S hS
    have inG : S∈G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS⟩
    have hv : ‖UniformSubsetMean Q S‖∈V :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨S,inG,rfl⟩)
    exact Finset.le_max' V _ hv

#print axioms uniform_gap_all_spanning_projection_subsets
end
end PPTActivationProjectionGap
