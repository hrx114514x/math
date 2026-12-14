import Suite.RankV10OriginalExtremeMatrixBothSharpBounds
import Suite.RankV10EdgeFullMarginalKernel
import Suite.GlueV12MarginalQ

namespace PPTRank

open scoped Matrix ComplexOrder BigOperators
open LeanSuite.GlueV10

section
variable {I J : Type} [Fintype I] [Fintype J]
local notation "Mat" => Matrix (I×J) (I×J) ℂ

theorem original_partial_first_marginal_ranks (X : Mat) :
    (TilesEdge.firstMarginal (partialFirst X)).rank=(TilesEdge.firstMarginal X).rank ∧
    (TilesEdge.secondMarginal (partialFirst X)).rank=(TilesEdge.secondMarginal X).rank := by
  classical
  exact ⟨Matrix.rank_transpose _,rfl⟩

theorem original_partial_first_extreme (X : Mat)
    (extreme : ∀ Y Z,Y+Z=X→Y.PosSemidef→(partialFirst Y).PosSemidef→
      Z.PosSemidef→(partialFirst Z).PosSemidef→∃ r : ℝ,0≤r∧Y=(r:ℂ)•X) :
    ∀ Y Z,Y+Z=partialFirst X→Y.PosSemidef→(partialFirst Y).PosSemidef→
      Z.PosSemidef→(partialFirst Z).PosSemidef→∃ r : ℝ,0≤r∧Y=(r:ℂ)•partialFirst X := by
  intro Y Z h y yp z zp
  have inv (T : Mat) : partialFirst (partialFirst T)=T := by ext i j; rfl
  have h' : partialFirst Y+partialFirst Z=X := by
    change partialFirst (Y+Z)=X
    rw [h,inv]
  obtain ⟨r,hr,e⟩ := extreme _ _ h' yp (by rwa [inv]) zp (by rwa [inv])
  have ee := congrArg partialFirst e
  rw [inv] at ee
  exact ⟨r,hr,ee⟩

theorem original_partial_first_full_support (X : Mat) (hX : X.PosSemidef)
    (fullI : ∀ x : I→ℂ,(∀ y : J→ℂ,X.mulVec (fun p=>x p.1*y p.2)=0)→x=0)
    (fullJ : ∀ y : J→ℂ,(∀ x : I→ℂ,X.mulVec (fun p=>x p.1*y p.2)=0)→y=0) :
    (∀ x : I→ℂ,(∀ y : J→ℂ,(partialFirst X).mulVec (fun p=>x p.1*y p.2)=0)→x=0) ∧
    (∀ y : J→ℂ,(∀ x : I→ℂ,(partialFirst X).mulVec (fun p=>x p.1*y p.2)=0)→y=0) := by
  classical
  have kI (x : I→ℂ) (h : marginalL X *ᵥ x=0) : x=0 := by
    apply fullI x
    intro y
    have H := (marginalL_kernel_iff hX x).mp h
    have e : (fun p : I×J=>x p.1*y p.2) = ∑ b : J, y b • (leftSlice b *ᵥ x) := by
      funext p
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,leftSlice_product]
      rw [Finset.sum_eq_single p.2]
      · simp [mul_comm]
      · intro i _ hi
        simp [Pi.single_apply,hi,Ne.symm hi]
      · simp
    change X.mulVecLin _=0
    rw [e,map_sum]
    exact Finset.sum_eq_zero fun i _ => by simp only [map_smul]; rw [show X.mulVecLin _=0 from H i,smul_zero]
  have kJ (y : J→ℂ) (h : marginalR X *ᵥ y=0) : y=0 := by
    apply fullJ y
    intro x
    have H := (marginalR_kernel_iff hX y).mp h
    have e : (fun p : I×J=>x p.1*y p.2) = ∑ a : I, x a • (rightSlice a *ᵥ y) := by
      funext p
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rightSlice_product]
      rw [Finset.sum_eq_single p.1]
      · simp
      · intro i _ hi
        simp [Pi.single_apply,hi,Ne.symm hi]
      · simp
    change X.mulVecLin _=0
    rw [e,map_sum]
    exact Finset.sum_eq_zero fun i _ => by simp only [map_smul]; rw [show X.mulVecLin _=0 from H i,smul_zero]
  have pI : LinearMap.range (TilesEdge.firstMarginal (partialFirst X)).mulVecLin=⊤ := by
    apply LinearMap.range_eq_top.mpr
    apply LinearMap.injective_iff_surjective.mp
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm ?_ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    change (marginalL X)ᵀ *ᵥ x=0 at hx
    have e := (transpose_kernel_iff (marginalL_psd hX).isHermitian (star x)).mp
      (by simpa only [star_star] using hx)
    exact star_eq_zero.mp (kI _ e)
  have pJ : LinearMap.range (TilesEdge.secondMarginal (partialFirst X)).mulVecLin=⊤ := by
    apply LinearMap.range_eq_top.mpr
    apply LinearMap.injective_iff_surjective.mp
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm ?_ bot_le
    intro y hy
    rw [Submodule.mem_bot]
    exact kJ y hy
  exact ⟨fun x hx=>first_full_marginal_excludes_common_product_kernel _ pI x hx,
    fun y hy=>second_full_marginal_excludes_common_product_kernel _ pJ y hy⟩

theorem original_extreme_ppt_partial_first_rank_bounds (X : Mat)
    (hX : X.PosSemidef) (hP : (partialFirst X).PosSemidef)
    (fullI : ∀ x : I→ℂ,(∀ y : J→ℂ,X.mulVec (fun p=>x p.1*y p.2)=0)→x=0)
    (fullJ : ∀ y : J→ℂ,(∀ x : I→ℂ,X.mulVec (fun p=>x p.1*y p.2)=0)→y=0)
    (extreme : ∀ Y Z,Y+Z=X→Y.PosSemidef→(partialFirst Y).PosSemidef→
      Z.PosSemidef→(partialFirst Z).PosSemidef→∃ r : ℝ,0≤r∧Y=(r:ℂ)•X)
    (d : ℕ) (hd : 1≤d)
    (hSurp : Module.finrank ℂ (LinearMap.range (partialFirst X).mulVecLin)=Fintype.card J+d) :
    Fintype.card I≤3*d ∧ (2≤d→Fintype.card I≤3*d-2) ∧
      (6≤Fintype.card I→Fintype.card J+(Fintype.card I+4)/3≤
        Module.finrank ℂ (LinearMap.range (partialFirst X).mulVecLin)) := by
  classical
  have hinv : partialFirst (partialFirst X)=X := by ext i j; rfl
  obtain ⟨pi,pj⟩ := original_partial_first_full_support X hX fullI fullJ
  have ex := original_partial_first_extreme X extreme
  have jpos : 1≤Fintype.card J := by
    by_contra! hn
    have hj : Fintype.card J=0 := by omega
    have hh := Submodule.finrank_le (LinearMap.range (partialFirst X).mulVecLin)
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,hj,Nat.mul_zero,hSurp] at hh
    omega
  have hr : 2≤Module.finrank ℂ (LinearMap.range (partialFirst X).mulVecLin) := by omega
  have hp : (partialFirst (partialFirst X)).PosSemidef := by rwa [hinv]
  obtain ⟨h₁,h₂⟩ := original_extreme_ppt_rank_both_bounds _ hP hp pi pj ex hr d hSurp
  exact ⟨h₁,h₂,original_extreme_ppt_rank_ge_second_local_add_ceil _ hP hp pi pj ex hr d hSurp⟩

end

end PPTRank

#print axioms PPTRank.original_partial_first_marginal_ranks
#print axioms PPTRank.original_partial_first_extreme
#print axioms PPTRank.original_partial_first_full_support
#print axioms PPTRank.original_extreme_ppt_partial_first_rank_bounds
