import Suite.GlueV13RatComplete
import Suite.GlueV13Swap
import Suite.GlueV13Entangled

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
local notation "cq" => Rat.castHom ℂ

def ratSwapTensor {J K : Type} (X : Matrix (J × K) (J × K) ℚ) :
    Matrix (K × J) (K × J) ℚ :=
  X.submatrix (Equiv.prodComm K J) (Equiv.prodComm K J)

theorem cast_ratSwapTensor {J K : Type} (X : Matrix (J × K) (J × K) ℚ) :
    (ratSwapTensor X).map cq = swapTensor (X.map cq) := rfl

theorem nonzero_rat_of_cast {J : Type} {x : J → ℚ} (h : (fun j => (x j:ℂ)) ≠ 0) :
    x ≠ 0 := by
  intro hz
  apply h
  funext j
  simp [hz]

/-- Rational entangled extreme PPT for every a,b≥5, exact biranks
(a+b−1,a+b−1) and full local ranks. No unverified real algebraic
certificate substitutes for rational coordinate changes. -/
theorem rational_all_dimensions_shift_gluing (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ Q : Matrix (Coord PUnit (Fin m) (Fin n) PUnit)
        (Coord PUnit (Fin m) (Fin n) PUnit) ℚ,
      let R := Q.map cq
      R.PosSemidef ∧ (aft R).PosSemidef ∧ R ≠ 0 ∧ coneExtreme R ∧
      (marginalL R).rank = m+2 ∧ (marginalR R).rank = n+2 ∧
      R.rank = m+n+3 ∧ (aft R).rank = m+n+3 ∧
      (¬ ∃ (k : ℕ) (u : Fin k → Part PUnit (Fin m) → ℂ) (v : Fin k → Part (Fin n) PUnit → ℂ),
        R = ∑ j, projector (prodv (u j) (v j))) := by
  let X := rationalShiftBox n
  let Y := ratSwapTensor (rationalShiftBox m)
  obtain ⟨hX,hXT,ex,rX,rXT,lX,mX,_,_,_,_,_⟩ := shift_box_data n hn
  obtain ⟨hT,hTT,eT,rT,rTT,lT,mT,_,_,_,_,_⟩ := shift_box_data m hm
  have ⟨hY,hYT⟩ := swapTensor_ppt hT hTT
  have eY := swapTensor_extreme eT
  have rY := (swapTensor_rank (shiftBox m)).trans rT
  have rYT := (swapTensor_pt_rank (shiftBox m)).trans rTT
  have e1 : X.map cq = shiftBox n := rational_cast_shift_box n
  have e2 : Y.map cq = swapTensor (shiftBox m) := by
    dsimp only [Y]
    rw [cast_ratSwapTensor,rational_cast_shift_box]
  obtain ⟨a1,b1,p1⟩ := rational_shift_product n
  obtain ⟨a2,b2,p2⟩ := rational_shift_product m
  have p2' := swapTensor_range_product (shiftBox m) _ _ p2
  have lY : (marginalL (Y.map cq)).PosDef := by rw [e2,swapTensor_margL]; exact mT
  have mY : (marginalR (Y.map cq)).PosDef := by rw [e2,swapTensor_margR]; exact lT
  have rn : 1 < (X.map cq).rank := by rw [e1]; change (shiftBox n).rank = n+2 at rX; omega
  have rm : 1 < (Y.map cq).rank := by rw [e2,rY]; omega
  have hglue := rat_glue_arbitrary_products X Y
    (e1.symm ▸ hX) (e1.symm ▸ hXT) (e1.symm ▸ ex)
    (e2.symm ▸ hY) (e2.symm ▸ hYT) (e2.symm ▸ eY) rn rm
    (e1.symm ▸ lX) (e1.symm ▸ mX) lY mY
    rationalAnchorA (rationalAnchorB n) (rationalAnchorB m) rationalAnchorA
    (nonzero_rat_of_cast a1) (nonzero_rat_of_cast b1) (nonzero_rat_of_cast b2) (nonzero_rat_of_cast a2)
    (e1.symm ▸ p1) (e2.symm ▸ p2')
  obtain ⟨Q,ps,pst,ne,extreme,br,bt,ld,rd⟩ := hglue
  rw [e1,e2,rYT] at br
  rw [e1,e2,rY] at bt
  have b₁ : (Q.map cq).rank = m+n+3 := by change (shiftBox n).rank = n+2 at rX; omega
  have b₂ : (aft (Q.map cq)).rank = m+n+3 := by change (localPT (shiftBox n)).rank = n+2 at rXT; omega
  have Ent := extreme_rank_above_one_entangled extreme (by rw [b₁]; omega)
  refine ⟨Q,ps,pst,ne,extreme,?_,?_,b₁,b₂,Ent⟩
  · simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ld
  · simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using rd

#print axioms rational_all_dimensions_shift_gluing
end LeanSuite.GlueV10
