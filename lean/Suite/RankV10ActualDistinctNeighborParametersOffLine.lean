import Suite.RankV10ActualNormalUnitAxis
import Suite.RankV10ActualNeighborAngle
import Suite.RankV10ActualGramNeighborSymmetry
import Suite.RankV10NormalCurveIncidence
namespace PPTRank
open scoped InnerProductSpace Classical
set_option maxHeartbeats 3800000
/-- Nonzero actual projected Gram image implies a literal cross edge. -/
theorem actual_projected_nonzero_range_gives_neighbor
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : I → Submodule ℂ E) (i j : I) (hij : i≠j)
    (H : projectedGramSubspace (L j) (L i)≠⊥) : actualGramNeighbor L i j := by
  refine ⟨hij,?_⟩
  intro hz
  have hz' := (ContinuousLinearMap.opNorm_zero_iff _).mp hz
  apply H
  apply le_antisymm ?_ bot_le
  rintro _ ⟨x,hx,rfl⟩
  have G := DFunLike.congr_fun hz' (⟨x,hx⟩ : L i)
  change (L j).orthogonalProjection x=0 at G
  change ((L j).orthogonalProjection x:E)∈(⊥:Submodule ℂ E)
  rw [G]
  exact Submodule.zero_mem _

/-- Distinct finite normal parameters at one old node imply the exact
off-line projection inequality at a third node, from the original
projective normal-line law and literal normal curve. -/
theorem actual_distinct_neighbor_parameters_force_off_line_projection
    {A E I : Type*} [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : I → Submodule ℂ E) (x : I → A)
    (hPair : ∀ i j, i≠j → LinearIndependent ℂ (![x i,x j] : Fin 2 → A))
    (hCross : ∀ i j, i≠j → Module.finrank ℂ
      (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1)
    (hLaw : ∀ k l m, actualGramNeighbor L k l → actualGramNeighbor L k m →
      (projectedGramSubspace (L k) (L l)=projectedGramSubspace (L k) (L m) ↔
        x m∈Submodule.span ℂ ({x k,x l}:Set A)))
    (i : I) (k : ℕ) (hk : 0<k) (w : Basis (Fin (k+1)) ℂ (L i))
    (p : {j : I // actualGramNeighbor L i j} → ℂ)
    (hCurve : ∀ j, ((normalCurve (fun d => w d) (p j):L i):E)∈
       projectedGramSubspace (L i) (L j.1))
    (j l : {j : I // actualGramNeighbor L i j}) (hne : p j≠p l) :
    projectedGramSubspace (L l.1) (L i)≠projectedGramSubspace (L l.1) (L j.1) := by
  classical
  intro H
  have hjl : j.1≠l.1 := fun H => hne (congrArg p (Subtype.ext H))
  have hNZ : projectedGramSubspace (L l.1) (L i)≠⊥ := by
    intro H
    have hz : (L l.1).orthogonalProjection.comp (L i).subtypeL=0 := by
      apply ContinuousLinearMap.ext
      intro x
      change (L l.1).orthogonalProjection (x:E)=0
      apply Subtype.ext
      have H' : ((L l.1).orthogonalProjection (x:E):E)∈projectedGramSubspace (L l.1) (L i) :=
        ⟨x,x.2,rfl⟩
      rw [H,Submodule.mem_bot] at H'
      exact H'
    exact l.2.2 ((ContinuousLinearMap.opNorm_zero_iff _).mpr hz)
  have hLL : actualGramNeighbor L l.1 j.1 := actual_gram_neighbor_is_symmetric L
    (actual_projected_nonzero_range_gives_neighbor L j.1 l.1 hjl (fun hh => hNZ (H.trans hh)))
  have hCol := (hLaw l.1 i j.1 (actual_gram_neighbor_is_symmetric L l.2) hLL).mp H
  have hCol' : x j.1∈Submodule.span ℂ ({x i,x l.1}:Set A) := by rwa [Set.pair_comm]
  have H' := (hLaw i l.1 j.1 l.2 j.2).mpr hCol'
  let a (r : {j : I // actualGramNeighbor L i j}) : E := (normalCurve (fun d => w d) (p r):L i)
  have ha (r) : a r≠0 := fun H => (actual_normal_curve_nonzero _ w.linearIndependent _)
    (Subtype.ext H)
  have hs (r : {j : I // actualGramNeighbor L i j}) :
      Submodule.span ℂ ({a r}:Set E)=projectedGramSubspace (L i) (L r.1) := by
    have hLe := (Submodule.span_singleton_le_iff_mem _ _).mpr (hCurve r)
    have hDim := finrank_span_singleton (K:=ℂ) (ha r)
    have H := hCross r.1 i (Ne.symm r.2.1)
    rw [←actual_projected_gram_subspace_finrank_eq_range] at H
    exact Submodule.eq_of_le_of_finrank_eq hLe (le_antisymm (Submodule.finrank_mono hLe) (hDim.symm ▸ H))
  have hm : a j∈Submodule.span ℂ ({a l}:Set E) := by
    rw [hs l,H']
    exact hCurve j
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hm
  have hh : normalCurve (fun d => w d) (p j)=s • normalCurve (fun d => w d) (p l) :=
    Subtype.ext hs.symm
  exact hne (actual_normal_curve_proportional_forces_parameter_eq hk _ w.linearIndependent _ _ s hh)
#print axioms actual_projected_nonzero_range_gives_neighbor
#print axioms actual_distinct_neighbor_parameters_force_off_line_projection
end PPTRank

