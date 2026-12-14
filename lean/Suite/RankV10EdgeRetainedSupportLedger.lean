import Suite.RankV10EdgeSaturatedSupportsComplement
namespace PPTRank
/-- The retained three-by-q core exhausts exactly one surplus. The residual cap forces
both local support intersections to vanish; no prior second-side split is assumed. -/
theorem saturated_edge_retained_core_complement_both
    {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    (U V : Submodule ℂ A) (Q W : Submodule ℂ B) (d q r s : ℕ)
    (ha : Module.finrank ℂ A = 3*(d+1))
    (hU : Module.finrank ℂ U = 3) (hQ : Module.finrank ℂ Q = q)
    (supA : U ⊔ V = ⊤) (supB : Q ⊔ W = ⊤)
    (full : r = Module.finrank ℂ B + (d+1))
    (rankBudget : q+1+s ≤ r)
    (localLeGlobal : Module.finrank ℂ W ≤ s)
    (edge : Module.finrank ℂ V ≤ 3*(s - Module.finrank ℂ W)) :
    IsCompl U V ∧ IsCompl Q W ∧ Module.finrank ℂ V=3*d ∧
      Module.finrank ℂ W=Module.finrank ℂ B-q ∧ s=Module.finrank ℂ W+d := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [supA,finrank_top,ha,hU] at a
  have b := Submodule.finrank_sup_add_finrank_inf_eq Q W
  rw [supB,finrank_top,hQ] at b
  have hD : s - Module.finrank ℂ W ≤ d := by omega
  have v : Module.finrank ℂ V ≤ 3*d := by omega
  obtain ⟨ac,vE⟩ := saturated_edge_first_supports_are_complementary U V d ha hU v supA
  have hW : Module.finrank ℂ W=Module.finrank ℂ B-q := by omega
  have hZ : Module.finrank ℂ (Q ⊓ W : Submodule ℂ B)=0 := by omega
  have bc : IsCompl Q W :=
    ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hZ),codisjoint_iff.mpr supB⟩
  exact ⟨ac,bc,vE,hW,by omega⟩
#print axioms saturated_edge_retained_core_complement_both
end PPTRank
