import Suite.FranklV22YZExteriorActualHistoryMomentsCells

namespace FranklV22YZExteriorActualHistoryMoments
open Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorActualMarkedMoments
open FranklV22YZExteriorActualMarkedSingleReturn
open Classical
open scoped BigOperators
variable {A P : Type*} [Fintype A] [Fintype P]

/-- Literal B.3 moments with all-three marked histories retained. The
local entropy variables are conditional on the six true own predecessors. -/
theorem actual_physical_history_stock_moments {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : Fin N)
    (d : A×A) (eps U : ℝ) :
    let om := fun a=> !(X a i)
    let m := oneReturnEvent p (fun a=>om a=true)
    let q := bandMoment p pre om (high eps U) true
    let ell := bandMoment p pre om (low eps) false
    let leak := bandMoment p pre om (low eps) true
    let x := fun a=>forecast p pre om (pre a)
    let pPair : A×A→ℝ := fun z=>p z.1*p z.2
    let receipt := finiteReceipt H X
    let hist := fun z : A×A=>(pre z.1,pre z.2)
    let markedH := marked eps U (forecast p pre om)
    let E := fun (j : Fin 3) z=>if j=0 then highSole eps U x om z else markedSplit eps U x om z
    let M := coarseMass pPair receipt hist d
    let u := fun h=>coarseAbsent pPair receipt (fun r=>r.2 i) hist d h/M h
    let v := fun h=>coarseMarked pPair receipt (fun r=>r.2 i) hist d E h/M h
    (∀ h,0≤u h ∧ 0≤v h ∧ u h+v h≤1) ∧
    (∀ h,¬ (∀ j,markedH (h j))→v h=0) ∧
    ((∑ h,if ∀ j,markedH (h j) then M h*u h else 0) ≤ 2*q*leak) ∧
    (2*q*ell)^3/(1-m^2)^2 ≤ (∑ h,if ∀ j,markedH (h j) then M h*v h else 0) := by
  dsimp only
  let om := fun a=> !(X a i)
  let x := fun a=>forecast p pre om (pre a)
  let pPair : A×A→ℝ := fun z=>p z.1*p z.2
  let receipt := finiteReceipt H X
  let hist := fun z : A×A=>(pre z.1,pre z.2)
  let mark := marked eps U (forecast p pre om)
  let E := fun (j : Fin 3) z=>if j=0 then highSole eps U x om z else markedSplit eps U x om z
  let L := fun (j : Fin 3) z=>if j=0 then markedOmission eps U x om z else marked eps U x z
  have same (z : A×A) : mark (hist z) ↔ marked eps U x z := Iff.rfl
  have EC (j : Fin 3) (z : A×A) (W : E j z) : mark (hist z) := by
    apply (same z).2
    by_cases J : j=0
    · have T : highSole eps U x om z := by simpa [E,J] using W
      exact (highSole_subset_split eps U x om z T).1
    · have T : markedSplit eps U x om z := by simpa [E,J] using W
      exact T.1
  have LC (r) (z : A×A) (j : Fin 3) (F : r.2 i=false) (G : receipt z=r)
      (B : mark (hist z)) : L j z := by
    have C := congrFun (congrArg Prod.snd G) i
    change (X z.1 i || X z.2 i)=r.2 i at C
    rw [F] at C
    have om1 : om z.1=true := by
      cases Q : X z.1 i <;> simp_all [om]
    have om2 : om z.2=true := by
      cases Q : X z.2 i <;> simp_all [om]
    have V := (same z).1 B
    by_cases J : j=0
    · rw [show L j z = markedOmission eps U x om z by simp [L,J]]
      rcases V with ⟨W1,W2⟩|⟨W1,W2⟩
      · exact Or.inl ⟨⟨W1,om1⟩,⟨W2,om2⟩⟩
      · exact Or.inr ⟨⟨W1,om1⟩,⟨W2,om2⟩⟩
    · simpa [L,J] using V
  have W0 (z : A×A) : 0≤pPair z := mul_nonneg (p0 z.1) (p0 z.2)
  have W1 : ∑ z,pPair z=1 := om_pair_law_normalized p p1
  obtain ⟨A,B,K,J⟩ := actual_three_return_cell_moments pPair W0 W1 receipt (fun r=>r.2 i)
    hist d mark E L EC LC
  have P := actual_physical_marks p p0 p1 pre H X i d eps U
  dsimp only at P
  refine ⟨A,B,K.trans P.2,?_⟩
  rw [J]
  exact P.1

end FranklV22YZExteriorActualHistoryMoments
#print axioms FranklV22YZExteriorActualHistoryMoments.actual_physical_history_stock_moments

