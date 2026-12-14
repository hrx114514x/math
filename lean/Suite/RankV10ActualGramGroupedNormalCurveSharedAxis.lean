import Suite.RankV10ActualNeighborAngle
import Suite.RankV10SharedAxisZeroCrossRobustSaturation
import Suite.RankV10ActualCommutingOldNormalsOriginalGram
namespace PPTRank
open scoped BigOperators InnerProductSpace Classical
set_option maxHeartbeats 3000000
/-- One vertex's literal grouped angle data: the dependent groups really
partition the actual nonzero neighbors. Curves/line capacities are
stated on these actual groups, never on substitute index sets. -/
theorem actual_gram_grouped_normal_curve_propagates_shared_axis
    {E I G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    (L : I → Submodule ℂ E)
    (hCross : ∀ i j, i≠j → Module.finrank ℂ
      (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2)=(Module.finrank ℂ E).choose 2)
    (hWeight : ∀ i, 1<Module.finrank ℂ (L i))
    (i j : I) (hij : i≠j) (hsmall : Module.finrank ℂ (L i)<Module.finrank ℂ E)
    (D : G → Type*) [∀ g, Fintype (D g)]
    (f : (Σ g,D g) ≃ {j : I // actualGramNeighbor L i j})
    (d₀ : Σ g,D g) (hd : (f d₀).1=j)
    (rep : ∀ g, D g)
    (p : G → ℂ) (hp : Function.Injective p)
    (k : ℕ) (hk : Module.finrank ℂ (L i)=k+1) (w : Basis (Fin (k+1)) ℂ (L i))
    (hCurve : ∀ g, g≠d₀.1 →
      ((normalCurve (fun i => w i) (p g):L i):E) ∈ projectedGramSubspace (L i) (L (f ⟨g,rep g⟩).1))
    (hOff : ∀ g, g≠d₀.1 →
      projectedGramSubspace (L (f ⟨g,rep g⟩).1) (L i) ≠ projectedGramSubspace (L (f ⟨g,rep g⟩).1) (L j))
    (hRep : ∀ g, g≠d₀.1 → (f ⟨g,rep g⟩).1≠j)
    (hLine : ∀ g, (∑ d : D g, ((Module.finrank ℂ (L (f ⟨g,d⟩).1):ℝ)-1)) ≤
      (Module.finrank ℂ E:ℝ)-(Module.finrank ℂ (L i):ℝ))
    (hAxis : ∃ x∈L i, x∈L j ∧ x≠0) :
    ∀ l, actualGramNeighbor L i l → ∃ x∈L i, x∈L l ∧ x≠0 := by
  classical
  obtain ⟨axis,hi,hj,h0⟩ := hAxis
  let m : ℝ := (Module.finrank ℂ E:ℝ)-(Module.finrank ℂ (L i):ℝ)
  have hm : 0<m := sub_pos.mpr (by exact_mod_cast hsmall)
  let K (g : G) := L (f ⟨g,rep g⟩).1
  let weight (g : G) (d : D g) : ℝ := (Module.finrank ℂ (L (f ⟨g,d⟩).1):ℝ)-1
  let theta (g : G) (d : D g) : ℝ := ‖(L (f ⟨g,d⟩).1).orthogonalProjection.comp (L i).subtypeL‖^2
  have hw (g : G) (d : D g) : 0<weight g d :=
    sub_pos.mpr (by exact_mod_cast hWeight (f ⟨g,d⟩).1)
  have ht (g : G) (d : D g) : theta g d≤1 := by
    change ‖(L (f ⟨g,d⟩).1).orthogonalProjection.comp (L i).subtypeL‖^2≤1
    have H := gram_cross_projection_norm_le_one (L i) (L (f ⟨g,d⟩).1)
    nlinarith [norm_nonneg ((L (f ⟨g,d⟩).1).orthogonalProjection.comp (L i).subtypeL)]
  have hA : (∑ g,∑ d, weight g d*theta g d)=((k+1:ℕ):ℝ)*m := by
    let R (q : {j : I // actualGramNeighbor L i j}) : ℝ :=
      ((Module.finrank ℂ (L q.1):ℝ)-1)*‖(L q.1).orthogonalProjection.comp (L i).subtypeL‖^2
    change (∑ g, ∑ d : D g, (R ∘ f) ⟨g,d⟩)=_
    rw [←Fintype.sum_sigma (R ∘ f)]
    change (∑ a : Σ g,D g,R (f a))=_
    rw [Equiv.sum_comp f R]
    change (∑ j : {j : I // actualGramNeighbor L i j}, ((Module.finrank ℂ (L j.1):ℝ)-1)*
      ‖(L j.1).orthogonalProjection.comp (L i).subtypeL‖^2)=_
    rw [actual_neighbor_cross_angle_total L hCross hCount i]
    change m * (Module.finrank ℂ (L i):ℝ)=_
    rw [hk,mul_comm]
  obtain ⟨_,_,hUnit⟩ := shared_actual_gram_axis_forces_neighbor_saturation_with_zero_cross
    (L i) (L j) K axis h0 hi hj d₀.1 p hp.injOn w hCurve
    (fun g _ => by
      rw [actual_projected_gram_subspace_finrank_eq_range]
      exact hCross i _ (f ⟨g,rep g⟩).2.1)
    (fun g hg => by
      rw [actual_projected_gram_subspace_finrank_eq_range]
      exact hCross j _ (Ne.symm (hRep g hg)))
    (fun g hg _ _ => hOff g hg) m hm weight theta hw ht hLine hA
  intro l hl
  let a := f.symm ⟨l,hl⟩
  have H := hUnit a.1 a.2
  have hEq : f ⟨a.1,a.2⟩=⟨l,hl⟩ := f.apply_symm_apply _
  dsimp [theta] at H
  rw [hEq] at H
  have hiP : 0<Module.finrank ℂ (L i) := Nat.zero_lt_one.trans (hWeight i)
  letI : Nontrivial (L i) := Module.finrank_pos_iff.mp hiP
  apply (gram_cross_projection_norm_one_iff_nonzero_common_axis (L i) (L l)).mp
  change ‖(L l).orthogonalProjection.comp (L i).subtypeL‖^2=1 at H
  nlinarith [norm_nonneg ((L l).orthogonalProjection.comp (L i).subtypeL)]
#print axioms actual_gram_grouped_normal_curve_propagates_shared_axis
end PPTRank
