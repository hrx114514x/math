import Suite.GlueV14RationalDirections
import Suite.GlueV14AllDirections
import Suite.GlueV13RatAllDims
import Suite.PPTV22TraceDominates

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option linter.unusedSectionVars false
local notation "cq" => Rat.castHom ℂ

theorem complex_rank_mul_scalar {J : Type} [Fintype J] [DecidableEq J]
    (X : Matrix J J ℂ) {c : ℂ} (h : c≠0) : (c•X).rank=X.rank := by
  have E : (c•X).mulVecLin=c•X.mulVecLin := by
    apply LinearMap.ext
    intro z
    exact Matrix.smul_mulVec_assoc c X z
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols,←Matrix.range_mulVecLin,
    ←Matrix.range_mulVecLin,E,LinearMap.range_smul _ _ h]

theorem rational_shift_glued_both_directions (m n : ℕ) (hm : 3≤m) (hn : 3≤n) :
    ∃ Q : Matrix (Coord PUnit (Fin m) (Fin n) PUnit) (Coord PUnit (Fin m) (Fin n) PUnit) ℚ,
      let R := Q.map cq
      R.PosSemidef ∧ (aft R).PosSemidef ∧ R≠0 ∧ coneExtreme R ∧
      (marginalL R).rank=m+2 ∧ (marginalR R).rank=n+2 ∧
      R.rank=m+n+3 ∧ (aft R).rank=m+n+3 ∧
      (tensorDirections R).Infinite ∧ (tensorDirections (aft R)).Infinite := by
  let X := rationalShiftBox n
  let Y := ratSwapTensor (rationalShiftBox m)
  obtain ⟨hX,hXT,ex,rX,rXT,lX,mX,_,_,_,_,_⟩:=shift_box_data n hn
  obtain ⟨hT,hTT,eT,rT,rTT,lT,mT,_,_,_,_,_⟩:=shift_box_data m hm
  have ⟨hY,hYT⟩:=swapTensor_ppt hT hTT
  have eY := swapTensor_extreme eT
  have rY := (swapTensor_rank (shiftBox m)).trans rT
  have rYT := (swapTensor_pt_rank (shiftBox m)).trans rTT
  have e1 : X.map cq=shiftBox n := rational_cast_shift_box n
  have e2 : Y.map cq=swapTensor (shiftBox m) := by
    dsimp only [Y]
    rw [cast_ratSwapTensor,rational_cast_shift_box]
  have i1 : (tensorDirections (localPT (X.map cq))).Infinite := by
    rw [e1]
    exact (shiftBox_infinite_directions n hn).2
  have i2 : (tensorDirections (localPT (Y.map cq))).Infinite := by
    rw [e2,swapTensor_pt,shiftBox_pt_symmetric m hm]
    exact swapTensor_infinite_directions (shiftBox_infinite_directions m hm).2
  obtain ⟨a1,b1,p1⟩:=rational_shift_product n
  obtain ⟨a2,b2,p2⟩:=rational_shift_product m
  have p2' := swapTensor_range_product (shiftBox m) _ _ p2
  have lY : (marginalL (Y.map cq)).PosDef := by rw [e2,swapTensor_margL]; exact mT
  have mY : (marginalR (Y.map cq)).PosDef := by rw [e2,swapTensor_margR]; exact lT
  have rn : 1<(X.map cq).rank := by rw [e1]; change (shiftBox n).rank=n+2 at rX; omega
  have rm : 1<(Y.map cq).rank := by rw [e2,rY]; omega
  obtain ⟨Q,ps,pst,ne,ext,br,bt,ld,rd,D1,D2⟩:=
    rat_glue_arbitrary_products_infinite X Y
      (e1.symm ▸ hX) (e1.symm ▸ hXT) (e1.symm ▸ ex)
      (e2.symm ▸ hY) (e2.symm ▸ hYT) (e2.symm ▸ eY) rn rm
      (e1.symm ▸ lX) (e1.symm ▸ mX) lY mY i1 i2
      rationalAnchorA (rationalAnchorB n) (rationalAnchorB m) rationalAnchorA
      (nonzero_rat_of_cast a1) (nonzero_rat_of_cast b1) (nonzero_rat_of_cast b2) (nonzero_rat_of_cast a2)
      (e1.symm ▸ p1) (e2.symm ▸ p2')
  rw [e1,e2,rYT] at br
  rw [e1,e2,rY] at bt
  have b₁ : (Q.map cq).rank=m+n+3 := by change (shiftBox n).rank=n+2 at rX; omega
  have b₂ : (aft (Q.map cq)).rank=m+n+3 := by change (localPT (shiftBox n)).rank=n+2 at rXT; omega
  refine ⟨Q,ps,pst,ne,ext,?_,?_,b₁,b₂,D1,D2⟩
  · simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ld
  · simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using rd

/-- Literal same-state theorem of gluing.tex, with trace normalization
over ℚ, both infinitely many product directions, and all four ranks.
In particular the existence did not combine two unrelated witnesses. -/
theorem normalized_rational_shift_glued_source (m n : ℕ) (hm : 3≤m) (hn : 3≤n) :
    ∃ Q : Matrix (Coord PUnit (Fin m) (Fin n) PUnit) (Coord PUnit (Fin m) (Fin n) PUnit) ℚ,
      let R := Q.map cq
      R.trace=1 ∧ R.PosSemidef ∧ (aft R).PosSemidef ∧ R≠0 ∧ coneExtreme R ∧
      (marginalL R).rank=m+2 ∧ (marginalR R).rank=n+2 ∧
      R.rank=m+n+3 ∧ (aft R).rank=m+n+3 ∧
      (tensorDirections R).Infinite ∧ (tensorDirections (aft R)).Infinite ∧
      (¬∃ (k : ℕ) (u : Fin k→Part PUnit (Fin m)→ℂ) (v : Fin k→Part (Fin n) PUnit→ℂ),
        R=∑ j,projector (prodv (u j) (v j))) := by
  obtain ⟨Q,ps,pst,ne,E,L,U,R,T,I,J⟩:=rational_shift_glued_both_directions m n hm hn
  let X := Q.map cq
  have tr : X.trace=((Q.trace : ℚ):ℂ) := by simp [X,Matrix.trace,Matrix.map_apply]
  have qp : (0:ℚ)<Q.trace := by
    have P := LeanSuite.PPTSlot.psd_trace_pos_of_nonzero X ps ne
    rw [tr,Complex.ratCast_re] at P
    exact_mod_cast P
  let d := Q.trace⁻¹
  have d0 : 0<d := inv_pos.mpr qp
  have dc : (d:ℂ)≠0 := by exact_mod_cast d0.ne'
  have dr : 0<(d:ℝ) := by exact_mod_cast d0
  have eq : (d•Q).map cq=(d:ℂ)•X := by
    ext i j
    simp [X,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
  have tr' : ((d:ℂ)•X).trace=1 := by
    rw [Matrix.trace_smul,smul_eq_mul,tr]
    rw [←Rat.cast_mul]
    rw [show d*Q.trace=1 from inv_mul_cancel₀ qp.ne',Rat.cast_one]
  have P : ((d:ℂ)•X).PosSemidef := by
    exact real_smul_psd (d:ℝ) dr.le ps
  have PT : (aft ((d:ℂ)•X)).PosSemidef := by
    rw [aft_smul]
    exact real_smul_psd (d:ℝ) dr.le pst
  have Ne : (d:ℂ)•X≠0 := fun Z=>ne ((smul_eq_zero.mp Z).resolve_left dc)
  have Ex : coneExtreme ((d:ℂ)•X) := cone_of_rigid
    (rigid_smul_positive (rigid_of_coneExtreme ps pst E) (d:ℝ) dr) P Ne
  refine ⟨d•Q,?_⟩
  dsimp only
  rw [eq]
  refine ⟨tr',P,PT,Ne,Ex,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [marginalL_smul,complex_rank_mul_scalar _ dc]; exact L
  · rw [marginalR_smul,complex_rank_mul_scalar _ dc]; exact U
  · rw [rank_smul_ne_zero dc]; exact R
  · rw [aft_smul,rank_smul_ne_zero dc]; exact T
  · rwa [tensorDirections_scaled dc]
  · rwa [aft_smul,tensorDirections_scaled dc]
  · apply extreme_rank_above_one_entangled Ex
    rw [rank_smul_ne_zero dc]
    change X.rank=m+n+3 at R
    omega

#print axioms normalized_rational_shift_glued_source
end LeanSuite.GlueV10
