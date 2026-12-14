import Suite.RankV10ActualSaturatedAffineCommonFunctional
import Suite.RankV10ActualPencilLineBudget
import Suite.RankV10ProductFreeStrictLocalRank
namespace PPTRank
open scoped InnerProductSpace BigOperators Classical
set_option maxHeartbeats 4400000
/-- A projective line with maximal old nullity mass has a common nonzero annihilator on its entire Gram image. -/
theorem actual_saturated_projective_line_gives_common_functional
    {A B E I : Type*} [AddCommGroup A] [Module ℂ A] [Fintype I]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (hE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (x : I → A) (hx : ∀ i,x i≠0)
    (hProjective : ∀ i j (a b : ℂ), a≠0 → b≠0 → a • x i=b • x j → i=j)
    (hAll : ∀ a, a≠0 → ¬Function.Injective (C a) →
      ∃ j, a∈Submodule.span ℂ ({x j}:Set A))
    (P : Submodule ℂ A) [FiniteDimensional ℂ P] (hP : Module.finrank ℂ P=2)
    (mass : (∑ i, if x i∈P then Module.finrank ℂ (LinearMap.ker (C (x i))) else 0)=Module.finrank ℂ B) :
    ∃ f : E→ₗ[ℂ] ℂ, f≠0 ∧ ∀ a∈P, ∀ b, f (C a b)=0 := by
  classical
  let H (j : I) := (Submodule.span ℂ ({x j}:Set A)).comap P.subtype
  have hH (j : I) : H j≠⊤ := by
    intro HH
    let S := Submodule.span ℂ ({x j}:Set A)
    have hLe : P≤S := by
      intro v hv
      have ht : (⟨v,hv⟩ : P)∈H j := HH.symm ▸ Submodule.mem_top
      exact ht
    have h := Submodule.finrank_mono hLe
    rw [hP,finrank_span_singleton (K:=ℂ) (hx j)] at h
    omega
  have hBot : (⊥:Submodule ℂ P)≠⊤ := by
    intro H
    have D := congrArg (fun s : Submodule ℂ P => Module.finrank ℂ s) H
    change Module.finrank ℂ (⊥:Submodule ℂ P)=Module.finrank ℂ (⊤:Submodule ℂ P) at D
    rw [finrank_bot,finrank_top,hP] at D
    omega
  let S : Finset (Submodule ℂ P) := insert ⊥ (Finset.univ.image H)
  have hS : ∀ F∈S,F≠⊤ := by
    intro F hF
    rcases Finset.mem_insert.mp hF with rfl|hF
    · exact hBot
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hF
      exact hH j
  obtain ⟨v,hv⟩ := exists_avoiding_finset_proper_complex_submodules S hS
  have hv0 : v≠0 := fun H => hv _ (Finset.mem_insert_self _ _) (by simp [H])
  have hvA : (v:A)≠0 := fun H => hv0 (Subtype.ext H)
  have hvL (j : I) : (v:A)∉Submodule.span ℂ ({x j}:Set A) :=
    hv _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem H (Finset.mem_univ j)))
  have hvSpan : Submodule.span ℂ ({v}:Set P)≠⊤ := by
    intro H
    have h := finrank_span_singleton (K:=ℂ) hv0
    rw [H,finrank_top,hP] at h
    omega
  obtain ⟨u,hu⟩ := exists_avoiding_finset_proper_complex_submodules (insert (Submodule.span ℂ {v}) S)
    (fun F hF => by rcases Finset.mem_insert.mp hF with rfl|hF; exact hvSpan; exact hS F hF)
  have hu0 : u≠0 := fun H => hu _ (Finset.mem_insert_self _ _) (by simp [H])
  have huA : (u:A)≠0 := fun H => hu0 (Subtype.ext H)
  have huL (j : I) : (u:A)∉Submodule.span ℂ ({x j}:Set A) :=
    hu _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem H (Finset.mem_univ j))))
  have hLI : LinearIndependent ℂ (![u,v] : Fin 2 → P) := by
    apply LinearIndependent.pair_iff.mpr
    intro a b H
    have ha : a=0 := by
      by_cases ha : a=0
      · exact ha
      exfalso
      apply hu (Submodule.span ℂ {v}) (Finset.mem_insert_self _ _)
      have hb : a • u=-(b • v) := eq_neg_of_add_eq_zero_left H
      have hs : a • u∈Submodule.span ℂ ({v}:Set P) := by
        rw [hb]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      exact (Submodule.smul_mem_iff _ ha).mp hs
    have hb : b=0 := (smul_eq_zero.mp (by simpa [ha] using H : b • v=0)).resolve_right hv0
    exact ⟨ha,hb⟩
  let e := basisOfLinearIndependentOfCardEqFinrank hLI (by simp [hP])
  have he : ⇑e=(![u,v] : Fin 2 → P) := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let J := {i : I // x i∈P}
  let X (i : J) : P := ⟨x i.1,i.2⟩
  let a (i : J) := e.repr (X i) 0
  let b (i : J) := e.repr (X i) 1
  have hX (i : J) : x i.1=a i • (u:A)+b i • (v:A) := by
    have H := congrArg Subtype.val (e.sum_repr (X i))
    simpa [Fin.sum_univ_two,he,a,b,X] using H.symm
  have ha (i : J) : a i≠0 := by
    intro H
    have hh : x i.1=b i • (v:A) := by simpa [H] using hX i
    have hb : b i≠0 := fun H => hx i.1 (by simpa [H] using hh)
    apply hvL i.1
    exact Submodule.mem_span_singleton.mpr ⟨(b i)⁻¹,by rw [hh,smul_smul,inv_mul_cancel₀ hb,one_smul]⟩
  let t (i : J) := b i/a i
  have hxN (i : J) : (a i)⁻¹ • x i.1=(u:A)+t i • (v:A) := by
    rw [hX,smul_add,smul_smul,smul_smul,inv_mul_cancel₀ (ha i),one_smul]
    dsimp [t]
    rw [div_eq_mul_inv,mul_comm]
  have ht : Function.Injective t := by
    intro i j hij
    have heq : (a i)⁻¹ • x i.1=(a j)⁻¹ • x j.1 := by rw [hxN,hxN,hij]
    exact Subtype.ext (hProjective i.1 j.1 _ _ (inv_ne_zero (ha i)) (inv_ne_zero (ha j)) heq)
  have hFree : Function.Injective (C (u:A)) := Classical.byContradiction fun H =>
    by obtain ⟨j,hj⟩ := hAll u huA H; exact huL j hj

  have hk (i : J) : LinearMap.ker (C (x i.1))=
      LinearMap.ker (C (u:A)+t i • C (v:A)) := by
    have G := congrArg C (hxN i)
    rw [map_smul,map_add,map_smul] at G
    rw [←G,LinearMap.ker_smul _ _ (inv_ne_zero (ha i))]
  have hMass : (∑ j : J, Module.finrank ℂ (LinearMap.ker (C (u:A)+t j • C (v:A))))=Module.finrank ℂ B := by
    have EQ : (∑ j : J, Module.finrank ℂ (LinearMap.ker (C (u:A)+t j • C (v:A))))=
        ∑ j : J, Module.finrank ℂ (LinearMap.ker (C (x j.1))) :=
      Finset.sum_congr rfl (fun j _ => congrArg
        (fun S : Submodule ℂ B => Module.finrank ℂ S) (hk j).symm)
    rw [←Finset.sum_filter,Finset.sum_subtype (p:=fun i => x i∈P)
      (Finset.univ.filter (fun i => x i∈P)) (by simp)] at mass
    exact EQ.trans mass
  obtain ⟨f,hf,hu,hv⟩ := actual_saturated_affine_pencil_has_common_functional hE (C (u:A)) (C (v:A))
    hFree t ht hMass
  refine ⟨f,hf,fun z hz w => ?_⟩
  let zz : P := ⟨z,hz⟩
  have H := congrArg Subtype.val (e.sum_repr zz)
  have H' : z=e.repr zz 0 • (u:A)+e.repr zz 1 • (v:A) := by simpa [Fin.sum_univ_two,he,zz] using H.symm
  have hU : f (C (u:A) w)=0 := congrArg (fun F : B→ₗ[ℂ] ℂ => F w) hu
  have hV : f (C (v:A) w)=0 := congrArg (fun F : B→ₗ[ℂ] ℂ => F w) hv
  rw [H',map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,map_add,map_smul,map_smul,hU,hV,smul_zero,smul_zero,add_zero]
#print axioms actual_saturated_projective_line_gives_common_functional
end PPTRank
