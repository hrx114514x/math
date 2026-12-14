import Suite.FKSCriticalSetup

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E : Type} [DecidableEq E] [Fintype E]

def uniformCapacitySet (k : ℕ) : Set (E → ℝ) :=
  {x | (∀ e, 0≤x e ∧ x e≤1) ∧ (∑ e,x e)≤(k:ℝ)}

def singletonBasis (e : E) (j : E) : ℝ := if j=e then 1 else 0

theorem singletonBasis_sum (e : E) : ∑ j,singletonBasis e j = (1:ℝ) := by
  simp [singletonBasis]

theorem uniform_capacity_not_extreme_direction (k : ℕ) (x d : E → ℝ) (e : E)
    (hn : d e≠0) (hplus : (fun j => x j+d j)∈uniformCapacitySet k)
    (hminus : (fun j => x j-d j)∈uniformCapacitySet k) :
    x ∉ (uniformCapacitySet k).extremePoints ℝ := by
  classical
  intro H
  let u := fun j => x j+d j
  let v := fun j => x j-d j
  have HO : x∈openSegment ℝ u v := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext j
    change (1/2:ℝ)*(x j+d j)+(1/2)*(x j-d j)=x j
    ring
  have HE := congrFun (H.2 hplus hminus HO).1 e
  change x e+d e=x e at HE
  exact hn (by linarith only [HE])

theorem uniform_capacity_extreme_binary (k : ℕ) (x : E → ℝ)
    (H : x∈(uniformCapacitySet k).extremePoints ℝ) :
    ∀ e, x e=0 ∨ x e=1 := by
  classical
  have Hx : (∀ e, 0≤x e ∧ x e≤1) ∧ (∑ e,x e)≤(k:ℝ) := H.1
  intro e
  by_contra! He
  have he₀ : 0 < x e := lt_of_le_of_ne (Hx.1 e).1 (Ne.symm He.1)
  have he₁ : x e < 1 := lt_of_le_of_ne (Hx.1 e).2 He.2
  by_cases H₂ : ∃ f : E, f≠e ∧ 0<x f ∧ x f<1
  · obtain ⟨f,hfe,hf₀,hf₁⟩ := H₂
    let δ := min (min (x e) (1-x e)) (min (x f) (1-x f))
    have hδ : 0<δ := lt_min (lt_min he₀ (by linarith)) (lt_min hf₀ (by linarith))
    have de₀ : δ≤x e := (min_le_left _ _).trans (min_le_left _ _)
    have de₁ : δ≤1-x e := (min_le_left _ _).trans (min_le_right _ _)
    have df₀ : δ≤x f := (min_le_right _ _).trans (min_le_left _ _)
    have df₁ : δ≤1-x f := (min_le_right _ _).trans (min_le_right _ _)
    let d (j : E) := δ*(singletonBasis e j-singletonBasis f j)
    have hde : d e=δ := by simp [d,singletonBasis,Ne.symm hfe]
    have hdf : d f= -δ := by simp [d,singletonBasis,hfe]
    have hb (j : E) : (0≤x j+d j ∧ x j+d j≤1) ∧
        (0≤x j-d j ∧ x j-d j≤1) := by
      by_cases HJ : j=e
      · subst j
        rw [hde]
        constructor <;> constructor <;> linarith only [de₀,de₁,he₀,he₁,hδ]
      · by_cases HK : j=f
        · subst j
          rw [hdf]
          constructor <;> constructor <;> linarith only [df₀,df₁,hf₀,hf₁,hδ]
        · simp [d,singletonBasis,HJ,HK,(Hx.1 j).1,(Hx.1 j).2]
    have hsum : ∑ j,d j = 0 := by
      simp only [d,← Finset.mul_sum,Finset.sum_sub_distrib,singletonBasis_sum,sub_self,mul_zero]
    exact uniform_capacity_not_extreme_direction k x d e
      (by rw [hde]; exact hδ.ne')
      ⟨fun j => (hb j).1,by rw [Finset.sum_add_distrib,hsum,add_zero]; exact Hx.2⟩
      ⟨fun j => (hb j).2,by rw [Finset.sum_sub_distrib,hsum,sub_zero]; exact Hx.2⟩ H
  · let S := (Finset.univ : Finset E).erase e
    let A := S.filter (fun j => x j = 1)
    have bool_other (j : E) (hj : j ∈ S) : x j=1 ∨ x j=0 := by
      by_cases h0 : x j=0
      · exact Or.inr h0
      · by_cases h1 : x j=1
        · exact Or.inl h1
        · exact (H₂ ⟨j,(Finset.mem_erase.mp hj).1,
            lt_of_le_of_ne (Hx.1 j).1 (Ne.symm h0),lt_of_le_of_ne (Hx.1 j).2 h1⟩).elim
    have hsum : (∑ j ∈ S,x j) = (A.card:ℝ) := by
      unfold A
      rw [← Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro j hj
      rcases bool_other j hj with J | J <;> simp [J]
    have HEq := Finset.sum_erase_add (Finset.univ : Finset E) x (Finset.mem_univ e)
    change (∑ j ∈ S,x j)+x e=∑ j,x j at HEq
    rw [hsum] at HEq
    have hK : A.card < k := by
      have H' : (A.card:ℝ)<k := by linarith only [HEq,Hx.2,he₀]
      exact_mod_cast H'
    have Hk : (A.card:ℝ)+1≤k := by exact_mod_cast (show A.card+1≤k by omega)
    have hslack : (∑ j,x j)<k := by linarith only [HEq,he₁,Hk]
    let δ := min (min (x e) (1-x e)) ((k:ℝ)-∑ j,x j)
    have hδ : 0<δ := lt_min (lt_min he₀ (by linarith)) (sub_pos.mpr hslack)
    have de₀ : δ≤x e := (min_le_left _ _).trans (min_le_left _ _)
    have de₁ : δ≤1-x e := (min_le_left _ _).trans (min_le_right _ _)
    have ds : δ≤(k:ℝ)-∑ j,x j := min_le_right _ _
    let d (j : E) := δ*singletonBasis e j
    have hde : d e=δ := by simp [d,singletonBasis]
    have hb (j : E) : (0≤x j+d j ∧ x j+d j≤1) ∧
        (0≤x j-d j ∧ x j-d j≤1) := by
      by_cases HJ : j=e
      · subst j
        rw [hde]
        constructor <;> constructor <;> linarith only [de₀,de₁,he₀,he₁,hδ]
      · simp [d,singletonBasis,HJ,(Hx.1 j).1,(Hx.1 j).2]
    have Hd : ∑ j,d j=δ := by
      simp only [d,← Finset.mul_sum,singletonBasis_sum,mul_one]
    exact uniform_capacity_not_extreme_direction k x d e
      (by rw [hde]; exact hδ.ne')
      ⟨fun j => (hb j).1,by rw [Finset.sum_add_distrib,Hd]; linarith only [ds]⟩
      ⟨fun j => (hb j).2,by rw [Finset.sum_sub_distrib,Hd]; linarith only [Hx.2,hδ]⟩ H

#print axioms uniform_capacity_not_extreme_direction
#print axioms uniform_capacity_extreme_binary
end
end FKS
