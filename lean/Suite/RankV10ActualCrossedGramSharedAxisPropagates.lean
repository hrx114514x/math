import Suite.RankV10ActualNeighborBinaryPencilNormalCurve
import Suite.RankV10ActualFiniteNeighborParameterGrouping
import Suite.RankV10ActualDistinctNeighborParametersOffLine
import Suite.RankV10ActualNeighborGroupLineCap
import Suite.RankV10ActualCrossedNormalLineProjectiveIncidenceIff
namespace PPTRank
open scoped InnerProductSpace BigOperators Classical
set_option maxHeartbeats 5700000
/-- The original local shared-axis propagation rule is obtained on
actual crossed Gram old fibers: choose a finite pencil slope chart,
derive its normal curve, group true nonzero neighbors, and use the
literal projective line weight cap. -/
theorem actual_crossed_gram_shared_axis_propagates
    {A B E E' J : Type*} [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E') (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A=3) (hE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (htwo : ∀ b : B, b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (x : J → A) (hx : ∀ i,x i≠0)
    (hx' : ∀ i j, i≠j → x j∉Submodule.span ℂ {x i})
    (hPair : ∀ i j, i≠j → LinearIndependent ℂ (![x i,x j] : Fin 2 → A))
    (hK : ∀ i, LinearMap.ker (C (x i))≠⊥)
    (hSmall : ∀ i, Module.finrank ℂ (LinearMap.ker (C (x i)))<Module.finrank ℂ B)
    (hLineMass : ∀ P : Submodule ℂ A, Module.finrank ℂ P=2 →
      (∑ i, if x i∈P then Module.finrank ℂ (LinearMap.ker (C (x i))) else 0)≤Module.finrank ℂ B)
    (hCross : ∀ i j, i≠j → Module.finrank ℂ (LinearMap.range
       ((gramSpan C ⊤ (LinearMap.ker (C (x j)))).orthogonalProjection.toLinearMap.comp
        (gramSpan C ⊤ (LinearMap.ker (C (x i)))).subtype))≤1)
    (hCount : (∑ i, (Module.finrank ℂ (gramSpan C ⊤ (LinearMap.ker (C (x i))))).choose 2)=
      (Module.finrank ℂ E).choose 2) :
    let L (j : J) := gramSpan C ⊤ (LinearMap.ker (C (x j)))
    ∀ i j k, i≠j → i≠k →
      (∃ x∈L i, x∈L j ∧ x≠0) →
      (∃ x∈L i, ∃ y∈L k, ⟪x,y⟫_ℂ≠0) → ∃ x∈L i, x∈L k ∧ x≠0 := by
  classical
  dsimp only
  let L (j : J) := gramSpan C ⊤ (LinearMap.ker (C (x j)))
  let k (j : J) := Module.finrank ℂ (LinearMap.ker (C (x j)))
  let n := Module.finrank ℂ B
  have hDim (j : J) : Module.finrank ℂ (L j)=k j+1 := by
    obtain ⟨e,he⟩ := actual_old_label_extends_to_first_basis_coordinate hA (x j) (hx j)
    have K := three_by_n_zero_component_image_dimension C Cp g e hE htwo (by rw [he]; exact hK j)
    rw [he] at K
    exact K
  have hPos (j : J) : 0<k j := by
    letI : Nontrivial (LinearMap.ker (C (x j))) := Submodule.nontrivial_iff_ne_bot.mpr (hK j)
    exact Module.finrank_pos
  have hWeight (j : J) : 1<Module.finrank ℂ (L j) := by rw [hDim]; have h := hPos j; omega
  have hDsmall (j : J) : Module.finrank ℂ (L j)<Module.finrank ℂ E := by rw [hE,hDim]; exact Nat.succ_lt_succ (hSmall j)
  have hLaw (i j l : J) (hij : actualGramNeighbor L i j) (hil : actualGramNeighbor L i l) :
      projectedGramSubspace (L i) (L j)=projectedGramSubspace (L i) (L l) ↔
      x l∈Submodule.span ℂ ({x i,x j}:Set A) := by
    obtain ⟨e,he⟩ := actual_old_label_extends_to_first_basis_coordinate hA (x i) (hx i)
    have H := actual_crossed_normal_line_projective_incidence_iff C Cp g e hE htwo
      (by rw [he]; exact hK i) (x j) (x l)
      (by rw [he]; exact hx' i j hij.1) (by rw [he]; exact hx' i l hil.1)
      (by rw [he]; exact (actual_gram_neighbor_is_symmetric L hij).2)
      (by rw [he]; exact (actual_gram_neighbor_is_symmetric L hil).2)
    dsimp only at H
    rw [he] at H
    exact H
  intro i j l hij hil hAxis hEdge
  let N := {j : J // actualGramNeighbor L i j}
  have hNI : actualGramNeighbor L i j := by
    obtain ⟨v,hvi,hvj,hv0⟩ := hAxis
    exact ⟨hij,(actual_gram_inner_incidence_iff_nonzero_cross_projection _ _).mpr
      ⟨v,hvi,v,hvj,fun H => hv0 (inner_self_eq_zero.mp H)⟩⟩
  have hNL : actualGramNeighbor L i l := ⟨hil,(actual_gram_inner_incidence_iff_nonzero_cross_projection _ _).mpr hEdge⟩
  obtain ⟨e,s,u,t,U,V,w,he,hu,ht,_,_,_,_,hCurve⟩ :=
    actual_old_neighbor_binary_pencil_and_normal_curve C Cp g hA hE htwo x hx hx' hK i
  let p (j : N) := star (t j)
  have hline (r : ℂ) :
      (∑ j : {j : N // p j=r}, ((Module.finrank ℂ (L j.1.1):ℝ)-1))
        ≤ (Module.finrank ℂ E:ℝ)-(Module.finrank ℂ (L i):ℝ) := by
    let K := {j : N // p j=r}
    let D := e 1+star r • (e 2+s • e 1)
    let P := Submodule.span ℂ ({e 0,D}:Set A)
    let f : K ↪ J := ⟨fun j => j.1.1,fun _ _ H => Subtype.ext (Subtype.ext H)⟩
    have hi : x i∈P := by rw [←he]; exact Submodule.subset_span (by simp)
    have hGroup (j : K) : x (f j)∈P := by
      have hp : t j.1=star r := by
        have H := congrArg star j.2
        simpa [p] using H
      change x j.1.1∈P
      rw [ht j.1,hp]
      exact P.add_mem (P.smul_mem _ (Submodule.subset_span (by simp)))
        (P.smul_mem _ (Submodule.subset_span (by simp [D])))
    have hm := actual_neighbor_group_weight_le_line_cap_minus_pivot x k n i P hi f
      (fun j => Ne.symm j.1.2.1) hGroup (hLineMass P
        (actual_sheared_neighbor_direction_plane_rank_two e s (star r)))
    have H : (∑ j : K, (k (f j):ℝ))+(k i:ℝ)≤(n:ℝ) := by exact_mod_cast hm
    have Hcast (j : J) : (Module.finrank ℂ (L j):ℝ)-1=(k j:ℝ) := by rw [hDim]; push_cast; ring
    have Ecast : (Module.finrank ℂ E:ℝ)-(Module.finrank ℂ (L i):ℝ)=(n:ℝ)-(k i:ℝ) := by
      rw [hE,hDim]
      push_cast
      change (n:ℝ)+1-((k i:ℝ)+1)=(n:ℝ)-(k i:ℝ)
      ring
    change (∑ j : K, ((Module.finrank ℂ (L (f j)):ℝ)-1))≤_
    simp only [Hcast,Ecast]
    exact le_sub_iff_add_le.mpr H
  have hOff := actual_distinct_neighbor_parameters_force_off_line_projection L x hPair hCross hLaw i
      (k i) (hPos i) w p hCurve
  exact actual_parameter_fibers_give_grouped_shared_axis_propagation L hCross hCount hWeight i (hDsmall i)
    (k i) (hDim i) w p hCurve hline hOff ⟨j,hNI⟩ hAxis l hNL
#print axioms actual_crossed_gram_shared_axis_propagates
end PPTRank
