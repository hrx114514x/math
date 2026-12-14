import Suite.RankV10ActualNormalDirectionsAffineParameters
import Suite.RankV10ActualNeighborAngle
namespace PPTRank
open scoped BigOperators Classical
set_option maxHeartbeats 3300000
/-- A group of genuinely different neighbor labels on the same actual
projective line uses at most the line cap minus the old node's weight. -/
theorem actual_neighbor_group_weight_le_line_cap_minus_pivot
    {A I F : Type*} [AddCommGroup A] [Module ℂ A] [Fintype I] [Fintype F]
    (x : I → A) (weight : I → ℕ) (n : ℕ) (i : I) (P : Submodule ℂ A)
    (hi : x i∈P) (f : F ↪ I) (hNot : ∀ j, f j≠i) (hGroup : ∀ j, x (f j)∈P)
    (hCap : (∑ j, if x j∈P then weight j else 0)≤n) :
    (∑ j,weight (f j))+weight i≤n := by
  classical
  let T := Finset.univ.image f
  let S := Finset.univ.filter (fun j => x j∈P)
  have hi' : i∉T := fun H => by
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp H
    exact hNot j h
  have hSub : insert i T⊆S := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hGroup j⟩
  have hS := Finset.sum_le_sum_of_subset_of_nonneg hSub (f:=weight) (fun j _ _ => Nat.zero_le _)
  rw [Finset.sum_insert hi',show T=Finset.univ.image f from rfl,
    Finset.sum_image (fun a _ b _ h => f.injective h)] at hS
  rw [add_comm] at hS
  exact hS.trans (by simpa only [S,Finset.sum_filter] using hCap)

/-- Each actual finite slope at a node spans a literal projective plane
with that node's old first line. -/
theorem actual_sheared_neighbor_direction_plane_rank_two
    {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (e : Basis (Fin 3) ℂ A) (s t : ℂ) :
    Module.finrank ℂ (Submodule.span ℂ ({e 0,e 1+t • (e 2+s • e 1)}:Set A))=2 := by
  classical
  let x := e 0
  let y := e 1+t • (e 2+s • e 1)
  have hLI : LinearIndependent ℂ (![x,y] : Fin 2 → A) := by
    apply LinearIndependent.pair_iff.mpr
    intro a b H
    have h0 := congrArg (e.coord 0) H
    have h1 := congrArg (e.coord 1) H
    have h2 := congrArg (e.coord 2) H
    simp [x,y,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,smul_eq_mul] at h0 h1 h2
    refine ⟨h0,?_⟩
    rcases h2 with hb|ht
    · exact hb
    · rw [ht,zero_mul,mul_zero,add_zero] at h1
      exact h1
  have hRange : Set.range (![x,y] : Fin 2 → A)={x,y} := by
    ext z
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  have H := finrank_span_eq_card hLI
  rwa [hRange,Fintype.card_fin] at H
#print axioms actual_neighbor_group_weight_le_line_cap_minus_pivot
#print axioms actual_sheared_neighbor_direction_plane_rank_two
end PPTRank

