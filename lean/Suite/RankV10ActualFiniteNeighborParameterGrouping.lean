import Suite.RankV10ActualGramGroupedNormalCurveSharedAxis
import Suite.RankV10ActualNeighborAngle
import Suite.RankV10ActualCurveDirection
import Suite.RankV10ActualCommutingOldNormalsOriginalGram
namespace PPTRank
open scoped BigOperators InnerProductSpace Classical
set_option maxHeartbeats 4500000
/-- Turn genuine finite normal parameters into the literal dependent
neighbor partition required by the original local angle propagation. -/
theorem actual_parameter_fibers_give_grouped_shared_axis_propagation
    {E I : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : I → Submodule ℂ E)
    (hCross : ∀ i j, i≠j → Module.finrank ℂ
      (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2)=(Module.finrank ℂ E).choose 2)
    (hWeight : ∀ i, 1<Module.finrank ℂ (L i))
    (i : I) (hsmall : Module.finrank ℂ (L i)<Module.finrank ℂ E)
    (k : ℕ) (hk : Module.finrank ℂ (L i)=k+1)
    (w : Basis (Fin (k+1)) ℂ (L i))
    (t : {j : I // actualGramNeighbor L i j} → ℂ)
    (hCurve : ∀ j, ((normalCurve (fun d => w d) (t j):L i):E)∈
       projectedGramSubspace (L i) (L j.1))
    (hLine : ∀ r : ℂ, (∑ j : {j : {j : I // actualGramNeighbor L i j} // t j=r},
      ((Module.finrank ℂ (L j.1.1):ℝ)-1))≤(Module.finrank ℂ E:ℝ)-(Module.finrank ℂ (L i):ℝ))
    (hOff : ∀ j l, t j≠t l →
      projectedGramSubspace (L l.1) (L i)≠projectedGramSubspace (L l.1) (L j.1))
    (j : {j : I // actualGramNeighbor L i j}) (hAxis : ∃ x∈L i, x∈L j.1 ∧ x≠0) :
    ∀ l, actualGramNeighbor L i l → ∃ x∈L i, x∈L l ∧ x≠0 := by
  classical
  let N := {j : I // actualGramNeighbor L i j}
  let G := Set.range t
  letI : Fintype G := (Set.finite_range t).fintype
  let D (g : G) := {l : N // t l=g.1}
  let f : (Σ g,D g) ≃ N := {
    toFun := fun a => a.2.1
    invFun := fun l => ⟨⟨t l,Set.mem_range_self l⟩,⟨l,rfl⟩⟩
    left_inv := by
      rintro ⟨⟨g,hg⟩,⟨l,hl⟩⟩
      change t l=g at hl
      subst g
      rfl
    right_inv := fun _ => rfl }
  let d₀ := f.symm j
  let rep (g : G) : D g := ⟨Classical.choose g.2,Classical.choose_spec g.2⟩
  let p : G → ℂ := Subtype.val
  have ht (g : G) (a : D g) : t (f ⟨g,a⟩)=p g := a.2
  have hp (g : G) (hg : g≠d₀.1) : t j≠t (f ⟨g,rep g⟩) := by
    rw [ht]
    exact fun H => hg (Subtype.ext H.symm)
  have hRp (g : G) (hg : g≠d₀.1) : (f ⟨g,rep g⟩).1≠j.1 :=
    fun H => hp g hg (congrArg t (Subtype.ext H).symm)
  exact actual_gram_grouped_normal_curve_propagates_shared_axis L hCross hCount hWeight i j.1 j.2.1 hsmall
    D f d₀ (congrArg Subtype.val (f.apply_symm_apply j)) rep p Subtype.val_injective k hk w
    (fun g _ => by rw [←ht g (rep g)]; exact hCurve _)
    (fun g hg => hOff j _ (hp g hg)) hRp
    (fun g => hLine g.1) hAxis
#print axioms actual_parameter_fibers_give_grouped_shared_axis_propagation
end PPTRank

