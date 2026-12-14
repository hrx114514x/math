import Suite.FranklV22YZExteriorExactB4SitePayments
import Suite.FranklV22YZExteriorActualPaidMarkSum

namespace FranklV22YZExteriorOriginalFourClasses
open Real Set Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualPhysicalOverflowBudget
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedSingleReturn
open FranklV22YZExteriorActualMarkedMoments
open FranklV22YZExteriorPrices
open FranklV22YZExteriorEntropyPoly (B_cast)
open FranklV22YZActualSecondPlane (WAvg qRate markEll markLeak)
open FranklV22YZExteriorActualPhysicalMarkedReceipt
open scoped BigOperators
open Classical
variable {A P C : Type*} [Fintype A] [Fintype P] [Fintype C]

noncomputable def exactPhysicalSite (p : A→ℝ) (pre : A→P) (om : A→Bool) (tr : P→C) : Site P C :=
  ⟨prefixMass p pre,forecast p pre om,tr⟩

theorem exact_physical_histogram_original_law (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (pre : A→P) (om : A→Bool) (tr : P→C) :
    let Z := exactPhysicalSite p pre om tr
    (∀ j,0≤Z.w j) ∧ (∑ j,Z.w j=1) ∧ (∀ j,Z.x j∈Icc (0:ℝ) 1) ∧
    WAvg Z.w Z.x=oneReturnEvent p (fun a=>om a=true) := by
  dsimp only [exactPhysicalSite]
  have Hne : (univ : Finset A).Nonempty := by
    by_contra H
    have E : (univ : Finset A)=∅ := Finset.not_nonempty_iff_eq_empty.mp H
    rw [E,sum_empty] at p1
    norm_num at p1
  obtain ⟨default,_⟩ := Hne
  have F := common_law_exact_factor p pre default p0 p1
  have N (j : P) : prefixMass p pre j=commonMass p pre j := rfl
  refine ⟨fun j=>N j ▸ F.1 j,?_,fun j=>forecast_domain p pre om j p0,?_⟩
  · simp_rw [N]
    exact F.2.1
  · unfold WAvg
    simp_rw [prefix_mass_times_forecast p pre om _ p0]
    unfold bitMass oneReturnEvent
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    by_cases O : om a=true
    · rw [sum_eq_single (pre a)]
      · simp [O]
      · intro j _ J
        simp [O,J.symm,Ne.symm J]
      · simp
    · simp [O]

/-- Exact first selected menu stock agrees with the charged scalar stock
on the true finite forecast histogram, including zero own cells. -/
theorem exact_physical_first_stock {N : ℕ} (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (X : A→Fin N→Bool) (i : Fin N) (tr : P→C) :
    let Z := exactPhysicalSite p pre (fun a=> !(X a i)) tr
    actualSelectedStock p pre X i .secondLow =
       secondStock (WAvg Z.w Z.x) (WAvg Z.w (fun j=>qRate (Z.x j)))
         (markEll Z.w Z.x)
         (markLeak Z.w Z.x) := by
  dsimp only
  let om := fun a=> !(X a i)
  let Z := exactPhysicalSite p pre om tr
  have R := exact_physical_histogram_original_law p p0 p1 pre om tr
  dsimp only at R
  have eps : (0.020:ℝ)=0.02 := by norm_num
  have q : bandMoment p pre om (high 0.020 0.925) true=WAvg Z.w (fun j=>qRate (Z.x j)) := by
    unfold bandMoment WAvg qRate
    apply sum_congr rfl
    intro j _
    change (if high 0.020 0.925 (Z.x j) then Z.w j*Z.x j else 0)=
      Z.w j*(if 0.02<Z.x j ∧ Z.x j≤0.925 then Z.x j else 0)
    rw [eps]
    by_cases F : 0.02<Z.x j ∧ Z.x j≤0.925 <;> simp [high,F]
  have ell : bandMoment p pre om (low 0.020) false=
      markEll Z.w Z.x := by
    unfold bandMoment markEll WAvg
    apply sum_congr rfl
    intro j _
    change (if low 0.020 (Z.x j) then Z.w j*(1-Z.x j) else 0)=
      Z.w j*(if Z.x j≤0.02 then 1-Z.x j else 0)
    have X0 : 0≤Z.x j := (forecast_domain p pre om j p0).1
    rw [eps]
    by_cases F : Z.x j≤0.02 <;> simp [low,X0,F]
  have leak : bandMoment p pre om (low 0.020) true=
      markLeak Z.w Z.x := by
    unfold bandMoment markLeak WAvg
    apply sum_congr rfl
    intro j _
    change (if low 0.020 (Z.x j) then Z.w j*Z.x j else 0)=
      Z.w j*(if Z.x j≤0.02 then Z.x j else 0)
    have X0 : 0≤Z.x j := (forecast_domain p pre om j p0).1
    rw [eps]
    by_cases F : Z.x j≤0.02 <;> simp [low,X0,F]
  change actualSelectedStock p pre X i .secondLow = _
  unfold actualSelectedStock actualMarkIndex caseMarkStock
  dsimp only
  have M : WAvg Z.w Z.x=oneReturnEvent p (fun a=>om a=true) := R.2.2.2
  change originalMenuStock .first (bandMoment p pre om (high 0.020 0.925) true)
    (bandMoment p pre om (low 0.020) false) (bandMoment p pre om (low 0.020) true)
    (oneReturnEvent p (fun a=>om a=true))=_
  rw [q,ell,leak,←M]
  unfold originalMenuStock secondStock
  simp only [orderN,capQ]
  rw [B_cast]
  simp only [Z,FranklV22YZExteriorEntropyPoly.D]
  congr 2
  ring

end FranklV22YZExteriorOriginalFourClasses
#print axioms FranklV22YZExteriorOriginalFourClasses.exact_physical_first_stock
