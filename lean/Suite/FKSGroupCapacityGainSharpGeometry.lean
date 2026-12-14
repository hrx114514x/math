import Suite.FKSGroupCapacityGainPlane
import Suite.FKSGroupCapacityScore

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def enlargePlaneLine (ed : E→Finset V) (special e : E) : Finset (Option V) :=
  if e=special then insert none ((ed e).image some) else (ed e).image some

theorem enlargePlaneLine_rank (ed : E→Finset V) (special e : E) :
    (enlargePlaneLine ed special e).card=(ed e).card+(if e=special then 1 else 0) := by
  by_cases he : e=special
  · simp only [enlargePlaneLine,if_pos he]
    have H : none∉(ed e).image some := by simp
    rw [Finset.card_insert_of_not_mem H,Finset.card_image_of_injective _ (Option.some_injective V)]
  · simp [enlargePlaneLine,he,Finset.card_image_of_injective _ (Option.some_injective V)]

theorem enlargePlaneLine_incidence_some (ed : E→Finset V) (special e : E) (v : V) :
    some v∈enlargePlaneLine ed special e ↔ v∈ed e := by
  by_cases H : e=special <;> simp [enlargePlaneLine,H]

theorem enlargePlaneLine_incidence_none (ed : E→Finset V) (special e : E) :
    none∈enlargePlaneLine ed special e ↔ e=special := by
  by_cases H : e=special <;> simp [enlargePlaneLine,H]

theorem enlarged_plane_is_intersecting (ed : E→Finset V) (x : E→ℝ) (S : SupportedPlane ed x)
    (special e f : E) (hEF : e≠f) :
    ¬Disjoint (enlargePlaneLine ed special e) (enlargePlaneLine ed special f) := by
  have HC := S.line_intersection e f hEF
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(ed e∩ed f).card by omega)
  obtain ⟨he,hf⟩ := Finset.mem_inter.mp hv
  exact fun H => (Finset.disjoint_left.mp H) ((enlargePlaneLine_incidence_some ed special e v).mpr he)
    ((enlargePlaneLine_incidence_some ed special f v).mpr hf)

theorem enlarged_plane_feasible (ed : E→Finset V) (x : E→ℝ) (S : SupportedPlane ed x)
    (special : E) : Feasible (enlargePlaneLine ed special) x := by
  classical
  have Hk : (1:ℝ)≤(S.k:ℝ) := by exact_mod_cast (show 1≤S.k by have := S.two_le; omega)
  have Hx (e : E) : 0≤x e ∧ x e≤1 := by
    rw [S.weight_exact]
    refine ⟨div_nonneg one_pos.le (by positivity),?_⟩
    exact (div_le_iff₀ (by positivity : (0:ℝ)<(S.k:ℝ))).mpr (by simpa using Hk)
  refine ⟨fun e => (Hx e).1,?_⟩
  intro u
  rcases u with _|v
  · simp_rw [enlargePlaneLine_incidence_none]
    simpa only [Finset.sum_filter,Finset.sum_ite_eq',Finset.mem_univ,if_true] using (Hx special).2
  · simp_rw [enlargePlaneLine_incidence_some]
    by_cases Hv : v∈usedVertices ed
    · exact (S.tight_points v Hv).2.le
    · have HE : (Finset.univ.filter (fun e => v∈ed e))=∅ := by
        ext e
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.not_mem_empty,iff_false]
        exact fun h => Hv (Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,h⟩)
      simp [HE]

/-- Enlarging just one line of a plane destroys every literal plane
subfamily, while retaining the pairwise intersections. -/
theorem enlarged_plane_has_no_positive_literal_plane (ed : E→Finset V) (x : E→ℝ)
    (S : SupportedPlane ed x) (special e : E) :
    ¬HasPositiveLiteralPlane (enlargePlaneLine ed special) x e := by
  classical
  rintro ⟨T,_,_,j,⟨H⟩⟩
  have Hcount : T.card=H.k*(H.k-1)+1 := by simpa using H.label_count
  have Hk2 := H.two_le
  have Htwo : 2≤T.card := by
    rw [Hcount]
    have Hm := Nat.mul_le_mul_left H.k (show 1≤H.k-1 by omega)
    simp only [Nat.mul_one] at Hm
    omega
  by_cases hS : special∈T
  · have Hrk := H.rank_exact ⟨special,hS⟩
    change (enlargePlaneLine ed special special).card=H.k at Hrk
    rw [enlargePlaneLine_rank,if_pos rfl,S.rank_exact] at Hrk
    have Hsub : T⊆{special} := by
      intro f hf
      by_cases HF : f=special
      · simp [HF]
      · have Hf := H.rank_exact ⟨f,hf⟩
        change (enlargePlaneLine ed special f).card=H.k at Hf
        rw [enlargePlaneLine_rank,if_neg HF,S.rank_exact,add_zero] at Hf
        omega
    have HB := Finset.card_le_card Hsub
    simp at HB
    omega
  · obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0<T.card)
    have Hf := H.rank_exact ⟨f,hf⟩
    change (enlargePlaneLine ed special f).card=H.k at Hf
    have hfs : f≠special := fun h => hS (h ▸ hf)
    rw [enlargePlaneLine_rank,if_neg hfs,S.rank_exact,add_zero] at Hf
    have Hcards : T.card=Fintype.card E := by rw [Hcount,← Hf,S.label_count]
    have Hlt : T.card<(Finset.univ : Finset E).card :=
      Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.subset_univ T) |>.mpr
        ⟨special,Finset.mem_univ _,hS⟩)
    rw [Finset.card_univ,Hcards] at Hlt
    exact (lt_irrefl _) Hlt

#print axioms enlarged_plane_has_no_positive_literal_plane
#print axioms enlarged_plane_feasible
end
end FKS
