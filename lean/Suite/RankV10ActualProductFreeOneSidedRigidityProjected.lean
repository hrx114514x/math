import Suite.RankV10ActualCrossedGramOldCoreStrictNorm
import Suite.RankV10ActualOldFiberHasAddedGramCorrection
import Suite.RankV10ProjectedCrossedCorrectionPair
import Suite.RankV10ProjectedCorrectionGlobalCover
import Suite.RankV10ActualNeighborAnnihilatorLine
import Suite.RankV10OldExteriorLabelsIndependentTriple
import Suite.RankV10ActualExteriorTightOldNormalsSpan
import Suite.RankV10ActualOldGramCorrectionLinesConcurrent
import Suite.RankV10ActualCrossedGramSharedAxisPropagates
import Suite.RankV10StrictNormNonzeroDirection
import Suite.RankV10ActualNeighborBinaryPencilNormalCurve
import Suite.RankV10ActualFiniteNeighborParameterGrouping
import Suite.RankV10ActualDistinctNeighborParametersOffLine
import Suite.RankV10ActualNeighborGroupLineCap
import Suite.RankV10ActualCrossedNormalLineProjectiveIncidenceIff
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical
set_option maxHeartbeats 5700000
/-- Actual one-sided rigidity in the old Gram outputs. The first and primed projected added maps have a single common correction. -/
theorem actual_product_free_one_sided_rigidity_projected_old_gram
    {A B E E' J : Type} [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A →ₛₗ[starRingEnd ℂ] B →ₗ[ℂ] E') (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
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
      (Module.finrank ℂ E).choose 2)
    (d : Basis (Fin 3) ℂ A) (e : Basis (Fin (Module.finrank ℂ B)) ℂ B)
    (hn : 0<Module.finrank ℂ B)
    (inj : ∃ a, Function.Injective (C a)) (full : gramSpan C ⊤ ⊤=⊤)
    (free : ∀ a : Fin 3 → ℂ, ∀ b : Fin (Module.finrank ℂ B) → ℂ,
      let v : Fin 3 × Fin (Module.finrank ℂ B) → ℂ := fun p => a p.1*b p.2
      v≠0 → v∉LinearMap.range
        (actualGramMatrix (fun p : Fin 3 × Fin (Module.finrank ℂ B) => C (d p.1) (e p.2))).mulVecLin)
    (D : B→ₗ[ℂ] E) (Dp : B→E')
    (mix : ∀ v w a, ⟪D v,C a w⟫_ℂ=⟪Cp a v,Dp w⟫_ℂ)
    (hD : ∀ j b, b∈LinearMap.ker (C (x j)) →
      D b∈gramSpan C ⊤ (LinearMap.ker (C (x j))))
    (hDp : ∀ j b, b∈LinearMap.ker (C (x j)) →
      Dp b∈Submodule.span ℂ {z | ∃ a c, c∈LinearMap.ker (C (x j)) ∧ z=Cp a c})
    (coverp : (⨆ j : J,Submodule.span ℂ {z | ∃ a c, c∈LinearMap.ker (C (x j)) ∧ z=Cp a c})=⊤) :
    ∃ u : A, (∀ v,D v=C u v) ∧ (∀ v,Dp v=Cp u v) := by
  classical
  let L (j : J) := gramSpan C ⊤ (LinearMap.ker (C (x j)))
  let k (j : J) := Module.finrank ℂ (LinearMap.ker (C (x j)))
  let n := Module.finrank ℂ B
  have hDim (j : J) : Module.finrank ℂ (L j)=k j+1 := by
    obtain ⟨e,he⟩ := actual_old_label_extends_to_first_basis_coordinate hA (x j) (hx j)
    have K := three_by_n_zero_component_image_dimension C (fun a b => Cp a b) g e hE htwo (by rw [he]; exact hK j)
    rw [he] at K
    exact K
  have hPos (j : J) : 0<k j := by
    letI : Nontrivial (LinearMap.ker (C (x j))) := Submodule.nontrivial_iff_ne_bot.mpr (hK j)
    exact Module.finrank_pos

  have hLaw (i j l : J) (hij : actualGramNeighbor L i j) (hil : actualGramNeighbor L i l) :
      projectedGramSubspace (L i) (L j)=projectedGramSubspace (L i) (L l) ↔
      x l∈Submodule.span ℂ ({x i,x j}:Set A) := by
    obtain ⟨e,he⟩ := actual_old_label_extends_to_first_basis_coordinate hA (x i) (hx i)
    have H := actual_crossed_normal_line_projective_incidence_iff C (fun a b => Cp a b) g e hE htwo
      (by rw [he]; exact hK i) (x j) (x l)
      (by rw [he]; exact hx' i j hij.1) (by rw [he]; exact hx' i l hil.1)
      (by rw [he]; exact (actual_gram_neighbor_is_symmetric L hij).2)
      (by rw [he]; exact (actual_gram_neighbor_is_symmetric L hil).2)
    dsimp only at H
    rw [he] at H
    exact H

  let K (j : J) := LinearMap.ker (C (x j))
  have strict := actual_crossed_gram_old_core_strict_norm C (fun a b => Cp a b) g hA hE htwo x hx hx' hPair hK
    hSmall hLineMass hCross hCount d e hn inj full free
  have hc i := actual_old_fiber_has_added_gram_correction C (fun a b => Cp a b) g hA hE htwo x hx hx' hPair hK
    hSmall hLineMass hCross hCount D Dp mix hD hDp strict i
  choose u hCorr using hc
  have hCorrp (i : J) := projected_crossed_correction_transfers_to_primed C (fun a b => Cp a b) g (K i) D Dp mix
    (hDp i) (u i) (hCorr i)
  have hWeight (j : J) : 1<Module.finrank ℂ (L j) := by rw [hDim]; have h := hPos j; omega
  have hMeet (i j : J) (h : actualGramNeighbor L i j) :
      ∃ p : A, p∈affineLine (K:=ℂ) (u i) (x i) ∧ p∈affineLine (K:=ℂ) (u j) (x j) := by
    have hh := projected_crossed_corrections_difference_annihilates_neighbor C (fun a b => Cp a b) g
      (K i) (K j) D Dp mix (u i) (u j) (hCorr i) (hCorrp j)
    obtain ⟨e,he⟩ := actual_old_label_extends_to_first_basis_coordinate hA (x i) (hx i)
    have G := actual_neighbor_fiber_annihilator_is_old_projective_line C (fun a b => Cp a b) g e hE htwo
      (by rw [he]; exact hK i) (x j) (u i-u j) (by rw [he]; exact hx' i j h.1)
    have H : u i-u j∈Submodule.span ℂ ({x i,x j}:Set A) := by
      have near := (actual_gram_neighbor_is_symmetric L h).2
      rw [he] at G
      exact G near hh
    obtain ⟨s,t,H⟩ := Submodule.mem_span_pair.mp H
    refine ⟨u i+(-s) • x i,⟨-s,rfl⟩,⟨t,?_⟩⟩
    rw [neg_smul]
    calc
      _ = (u i-u j)-s • x i+u j := by abel
      _ = _ := by rw [←H]; abel
  have hCount' : (∑ j,(k j+1).choose 2)=(n+1).choose 2 := by
    change (∑ j,(Module.finrank ℂ (L j)).choose 2)=(Module.finrank ℂ E).choose 2 at hCount
    simpa only [hDim,hE] using hCount
  obtain ⟨i,j,l,hTriple⟩ := actual_old_exterior_labels_have_independent_triple x k n hn hSmall hCount' hPair hLineMass
  obtain ⟨a,ha⟩ := actual_old_gram_correction_lines_concurrent L u x hPair hWeight hCross hCount hLaw hMeet strict i j l hTriple
  have Corr (i : J) (b : B) (hb : b∈K i) : D b=C a b := by
    obtain ⟨r,hr⟩ := ha i
    have z : C (x i) b=0 := hb
    rw [hCorr i b hb,hr,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,z,smul_zero,add_zero]
  have Corrp (i : J) (b : B) (hb : b∈K i) : Dp b=Cp a b := by
    obtain ⟨r,hr⟩ := ha i
    have z : Cp (x i) b=0 := by
      apply (inner_self_eq_zero (𝕜:=ℂ)).mp
      rw [g]
      change ⟪C (x i) b,C (x i) b⟫_ℂ=0
      rw [show C (x i) b=0 from hb,inner_zero_left]
    rw [hCorrp i b hb,hr,map_add,map_smulₛₗ,LinearMap.add_apply,LinearMap.smul_apply,z,smul_zero,add_zero]
  have cover := actual_exterior_tight_old_normals_span_output L hCross hCount (by rw [hE]; omega)
  exact ⟨a,projected_concurrent_correction_agrees_on_all_second_inputs C (fun a b => Cp a b) g K D Dp mix cover coverp a Corr Corrp⟩
#print axioms actual_product_free_one_sided_rigidity_projected_old_gram
end PPTRank
