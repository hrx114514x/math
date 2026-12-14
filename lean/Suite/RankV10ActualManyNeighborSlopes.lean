import Suite.RankV10ActualNeighborAngle
import Suite.RankV10StrictNeighborDirectionCount
namespace PPTRank
open scoped BigOperators InnerProductSpace Classical
set_option maxHeartbeats 4100000
/-- At a true old normal fiber, strict actual cross norms give at
least k+2 distinct genuine finite neighbor parameters. The finite
partition is built from the actual parameter map. -/
theorem actual_strict_gram_angles_force_many_finite_neighbor_parameters
    {E I : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : I → Submodule ℂ E)
    (hCross : ∀ i j, i≠j → Module.finrank ℂ
      (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2)=(Module.finrank ℂ E).choose 2)
    (hWeight : ∀ i, 1<Module.finrank ℂ (L i))
    (i : I) (hsmall : Module.finrank ℂ (L i)<Module.finrank ℂ E)
    (k : ℕ) (hk : Module.finrank ℂ (L i)=k+1)
    (t : {j : I // actualGramNeighbor L i j} → ℂ)
    (hLine : ∀ r : ℂ, (∑ j : {j : {j : I // actualGramNeighbor L i j} // t j=r},
      ((Module.finrank ℂ (L j.1.1):ℝ)-1))≤(Module.finrank ℂ E:ℝ)-(Module.finrank ℂ (L i):ℝ))
    (strict : ∀ j, i≠j → ‖(L j).orthogonalProjection.comp (L i).subtypeL‖<1) :
    k+2 ≤ (Finset.univ.image t).card := by
  classical
  let N := {j : I // actualGramNeighbor L i j}
  let G := Set.range t
  letI : Fintype G := (Set.finite_range t).fintype
  let D (g : G) := {l : N // t l=g.1}
  let r : (Σ g,D g) ≃ N := {
    toFun := fun a => a.2.1
    invFun := fun l => ⟨⟨t l,Set.mem_range_self l⟩,⟨l,rfl⟩⟩
    left_inv := by
      rintro ⟨⟨g,hg⟩,⟨l,hl⟩⟩
      change t l=g at hl
      subst g
      rfl
    right_inv := fun _ => rfl }
  let m : ℝ := (Module.finrank ℂ E:ℝ)-(Module.finrank ℂ (L i):ℝ)
  have hm : 0<m := sub_pos.mpr (by exact_mod_cast hsmall)
  let a (g : G) (d : D g) : ℝ := (Module.finrank ℂ (L d.1.1):ℝ)-1
  let b (g : G) (d : D g) : ℝ := ‖(L d.1.1).orthogonalProjection.comp (L i).subtypeL‖^2
  have ha (g : G) (d : D g) : 0<a g d := sub_pos.mpr (by exact_mod_cast hWeight d.1.1)
  have hb (g : G) (d : D g) : b g d<1 := by
    change ‖(L d.1.1).orthogonalProjection.comp (L i).subtypeL‖^2<1
    exact (pow_lt_pow_left₀ (strict d.1.1 d.1.2.1) (ContinuousLinearMap.opNorm_nonneg _) (by decide : (2:ℕ)≠0)).trans_eq (one_pow _)
  have ho (g : G) : Nonempty (D g) := ⟨⟨Classical.choose g.2,Classical.choose_spec g.2⟩⟩
  have H : (∑ g,∑ d,a g d*b g d)=((k+1:ℕ):ℝ)*m := by
    let W (j : N) : ℝ := ((Module.finrank ℂ (L j.1):ℝ)-1) *
      ‖(L j.1).orthogonalProjection.comp (L i).subtypeL‖^2
    change (∑ g,∑ d : D g,(W ∘ r) ⟨g,d⟩)=_
    rw [←Fintype.sum_sigma (W ∘ r)]
    change (∑ d : Σ g,D g,W (r d))=_
    rw [Equiv.sum_comp r W]
    change (∑ j : N,((Module.finrank ℂ (L j.1):ℝ)-1)*
      ‖(L j.1).orthogonalProjection.comp (L i).subtypeL‖^2)=_
    rw [actual_neighbor_cross_angle_total L hCross hCount i]
    change m*(Module.finrank ℂ (L i):ℝ)=_
    rw [hk,mul_comm]
  have h := strict_neighbor_angle_sum_has_at_least_two_extra_directions k m hm a b ha hb ho (fun g => hLine g.1) H
  have eqCard : Fintype.card G=(Finset.univ.image t).card := by
    let F := Finset.univ.image t
    let q : G ≃ F :=
      Equiv.subtypeEquivRight (fun x => by simp [G,F,Set.mem_range])
    rw [Fintype.card_congr q,Fintype.card_coe]
  rw [eqCard] at h
  exact h
#print axioms actual_strict_gram_angles_force_many_finite_neighbor_parameters
end PPTRank
