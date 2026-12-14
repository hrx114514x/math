import Suite.GlueV14RationalSourceMain

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
noncomputable section
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "M₀" => M A₁ A₂ B₁ B₂
local notation "cq" => Rat.castHom ℂ

def DistinctPPTSameRange (X : M₀) : Prop :=
  ∃ Y : M₀,Y.PosSemidef ∧ (aft Y).PosSemidef ∧ ran Y=ran X ∧
    ¬∃ c : ℝ,Y=(c:ℂ)•X

theorem product_direction_same_range_PPT (X : M₀)
    (hX : X.PosSemidef) (hXT : (aft X).PosSemidef) (R : 1<X.rank)
    (D : (tensorDirections X).Nonempty) : DistinctPPTSameRange X := by
  obtain ⟨_,a,b,nn,h, _⟩:=D
  let P := projector (prodv a b)
  have hp : P.PosSemidef := projector_psd _
  have hpt : (aft P).PosSemidef := by
    unfold P
    rw [projector_pt_product]
    exact projector_psd _
  have H : ran P≤ran X := by
    change LinearMap.range P.mulVecLin≤_
    rw [Matrix.range_mulVecLin,Submodule.span_le]
    rintro w ⟨j,rfl⟩
    change column P j∈ran X
    unfold P
    rw [projector_col]
    exact Submodule.smul_mem _ _ h
  refine ⟨X+P,hX.add hp,?_,?_,?_⟩
  · rw [aft_add]
    exact hXT.add hpt
  · rw [psd_ran_add hX hp,sup_of_le_left H]
  · rintro ⟨c,eq⟩
    have E : P=((c:ℂ)-1)•X := by
      apply add_left_cancel (a:=X)
      calc
        X+P=(c:ℂ)•X := eq
        _=X+((c:ℂ)-1)•X := by rw [sub_smul,one_smul]; abel
    have hc : (c:ℂ)-1≠0 := by
      intro z
      rw [z,zero_smul] at E
      exact (projector_ne_zero nn) E
    have L : P.rank≤1 := projector_rank_le_one _
    rw [E,rank_smul_ne_zero hc] at L
    omega

theorem same_rational_glued_state_fails_strong_in_both_orientations
    (m n : ℕ) (hm : 3≤m) (hn : 3≤n) :
    ∃ Q : Matrix (Coord PUnit (Fin m) (Fin n) PUnit) (Coord PUnit (Fin m) (Fin n) PUnit) ℚ,
      let R := Q.map cq
      R.trace=1 ∧ R.PosSemidef ∧ (aft R).PosSemidef ∧ coneExtreme R ∧
      (marginalL R).rank=m+2 ∧ (marginalR R).rank=n+2 ∧
      R.rank=m+n+3 ∧ (aft R).rank=m+n+3 ∧
      (tensorDirections R).Infinite ∧ (tensorDirections (aft R)).Infinite ∧
      DistinctPPTSameRange R ∧ DistinctPPTSameRange (aft R) := by
  obtain ⟨Q,T,ps,pst,_,E,L,R,rank,rankPT,I,J,_⟩:=
    normalized_rational_shift_glued_source m n hm hn
  have ppt2 : (aft (aft (Q.map cq))).PosSemidef := by
    change (Q.map cq).PosSemidef
    exact ps
  refine ⟨Q,T,ps,pst,E,L,R,rank,rankPT,I,J,?_,?_⟩
  · exact product_direction_same_range_PPT _ ps pst (by omega) I.nonempty
  · exact product_direction_same_range_PPT _ pst ppt2 (by omega) J.nonempty

#print axioms same_rational_glued_state_fails_strong_in_both_orientations
end
end LeanSuite.GlueV10
