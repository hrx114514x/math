import Suite.RankV10OriginalExtremeMatrixBothSharpBounds

namespace PPTRank
open scoped Matrix InnerProductSpace ComplexOrder
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

section
variable {I J : Type} [Fintype I] [Fintype J]
local notation "M" => Matrix (I×J) (I×J) ℂ

/-- Literal local-rank lower bound for arbitrary full-second-support
PPT matrices, proved with the actual crossed Gram slice. -/
theorem original_ppt_rank_ge_full_second_matrix (X : M)
    (hX : X.PosSemidef) (hP : (partialFirst X).PosSemidef)
    (fullJ : ∀ y : J→ℂ,(∀ x : I→ℂ,X.mulVec (fun p=>x p.1*y p.2)=0)→y=0) :
    Fintype.card J ≤ Module.finrank ℂ (LinearMap.range X.mulVecLin) := by
  classical
  letI : InnerProductSpace ℂ (EuclideanSpace ℂ (I×J)) :=
    PiLp.innerProductSpace (𝕜:=ℂ) (fun _ : I×J=>ℂ)
  obtain ⟨D,Dp,hD,_,g⟩ := ppt_has_crossed_columns X hX hP
  let C := exactSpanFamily (euclideanColumn D)
  let Cp (x : I→ℂ) := exactSpanFamily (euclideanColumn Dp) (fun i=>star (x i))
  have gg : CrossGram (fun a b=>C a b) (fun a b=>Cp a b) := exactSpanFamily_cross _ _ g
  have hB : ∀ b,(∀ a,C a b=0)→b=0 :=
    fun b hb=>fullJ b (fun a=>exactSpanFamily_contract_kernel X D hD a b (hb a))
  obtain ⟨a,ha⟩ := exists_injective_ppt_slice C (fun x y=>Cp x y) gg hB
  have e := (LinearEquiv.ofInjective (C a) ha).finrank_eq
  have le := Submodule.finrank_le (LinearMap.range (C a))
  let eI := Pi.basisFun ℂ I
  let eJ := Pi.basisFun ℂ J
  have hM : X=actualGramMatrix (fun p : I×J=>C (eI p.1) (eJ p.2)) :=
    exactSpanFamily_actualGram X D hD
  rw [hM,matrix_gram_range_finrank_eq_column_span]
  rw [exact_span_family_basis_spans (euclideanColumn D),finrank_top]
  exact (Module.finrank_fintype_fun_eq_card ℂ).symm.trans_le (e.le.trans le)

/-- Original `five-final.tex` theorem: no extreme PPT matrix at surplus
two has actual first local rank at least five. No transpose-rank premise. -/
theorem original_five_main_excludes_rank_second_add_two (X : M)
    (hX : X.PosSemidef) (hP : (partialFirst X).PosSemidef)
    (fullI : ∀ x : I→ℂ,(∀ y : J→ℂ,X.mulVec (fun p=>x p.1*y p.2)=0)→x=0)
    (fullJ : ∀ y : J→ℂ,(∀ x : I→ℂ,X.mulVec (fun p=>x p.1*y p.2)=0)→y=0)
    (extreme : ∀ Y Z,Y+Z=X→Y.PosSemidef→(partialFirst Y).PosSemidef→
      Z.PosSemidef→(partialFirst Z).PosSemidef→∃ r : ℝ,0≤r∧Y=(r:ℂ)•X)
    (hI : 5≤Fintype.card I) :
    Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ Fintype.card J+2 := by
  intro h
  have H := extreme_ppt_matrix_first_local_rank_le_three_rank_surplus_sub_two
    X hX hP fullI fullJ extreme 2 le_rfl h
  omega

/-- In the original five-by-n regime, the lower half of the
minimum-rank claim requires no externally cited separability theorem. -/
theorem original_five_main_minimum_rank_lower (X : M)
    (hX : X.PosSemidef) (hP : (partialFirst X).PosSemidef)
    (fullI : ∀ x : I→ℂ,(∀ y : J→ℂ,X.mulVec (fun p=>x p.1*y p.2)=0)→x=0)
    (fullJ : ∀ y : J→ℂ,(∀ x : I→ℂ,X.mulVec (fun p=>x p.1*y p.2)=0)→y=0)
    (extreme : ∀ Y Z,Y+Z=X→Y.PosSemidef→(partialFirst Y).PosSemidef→
      Z.PosSemidef→(partialFirst Z).PosSemidef→∃ r : ℝ,0≤r∧Y=(r:ℂ)•X)
    (hI : 5≤Fintype.card I) (hJ : 2≤Fintype.card J) :
    Fintype.card J+3≤Module.finrank ℂ (LinearMap.range X.mulVecLin) := by
  have low := original_ppt_rank_ge_full_second_matrix X hX hP fullJ
  have big : 2≤Module.finrank ℂ (LinearMap.range X.mulVecLin) := by omega
  let d := Module.finrank ℂ (LinearMap.range X.mulVecLin)-Fintype.card J
  have hd : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J+d := by dsimp only [d]; omega
  have first := extreme_ppt_matrix_first_local_rank_le_three_rank_surplus
    X hX hP fullI fullJ extreme big d hd
  have excl := original_five_main_excludes_rank_second_add_two X hX hP fullI fullJ extreme hI
  omega

end
end PPTRank

#print axioms PPTRank.original_ppt_rank_ge_full_second_matrix
#print axioms PPTRank.original_five_main_excludes_rank_second_add_two
#print axioms PPTRank.original_five_main_minimum_rank_lower
