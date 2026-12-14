import Suite.FranklV22YZExteriorB4PhysicalHistogram
import Suite.FranklV22YZExteriorB4ActualLambdaNonnegative

namespace FranklV22YZExteriorOriginalFourClasses
open Real Set Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualPhysicalOverflowBudget
open FranklV22YZExteriorPrices FranklV22YZActualSecondPlane
open FranklV22YZLateS30LiteralPrefix
open scoped BigOperators
open Classical
variable {A P C : Type*} [Fintype A] [Fintype P] [Fintype C] [DecidableEq C]

def exactB4MarkTier : Tier→MarkTier
  | .ordinaryLow => .secondLow
  | .featureLow => .featureLow
  | _ => .unmarked

private theorem exactB4_stock_nonnegative {N : ℕ} (p : A→ℝ) (pre : A→P)
    (X : A→Fin N→Bool) (i : Fin N) (k : MarkTier) :
    0≤actualSelectedStock p pre X i k := by
  unfold actualSelectedStock
  cases E : actualMarkIndex p pre X i k
  · exact le_rfl
  · unfold caseMarkStock originalMenuStock
    exact div_nonneg (le_max_left _ _) (by norm_num)

theorem exact_B4_demand_sum {J : Type*} [Fintype J] (k : J→Tier) (g : J→ℝ) :
    (∑ i : J,exactB4Demand (k i) (g i))=
      0.0000040593*(((univ : Finset J).filter (fun i=>k i=.ordinaryLow)).card:ℝ)+
      0.00001237*(((univ : Finset J).filter (fun i=>k i=.featureLow)).card:ℝ)+
      0.20388892*(∑ i∈(univ : Finset J).filter (fun i=>k i=.first),g i)+
      0.00397453*(∑ i∈(univ : Finset J).filter (fun i=>k i=.ordinaryHigh),g i)+
      0.00480046*(∑ i∈(univ : Finset J).filter (fun i=>k i=.featureHigh),g i) := by
  classical
  have E (i : J) :
      exactB4Demand (k i) (g i)=
      (if k i=.ordinaryLow then 0.0000040593 else 0)+
      (if k i=.featureLow then 0.00001237 else 0)+
      (if k i=.first then 0.20388892*g i else 0)+
      (if k i=.ordinaryHigh then 0.00397453*g i else 0)+
      (if k i=.featureHigh then 0.00480046*g i else 0) := by
    cases H : k i <;> simp [H,exactB4Demand]
  have L (m : J→Prop) [DecidablePred m] (c : ℝ) :
      (∑ i,if m i then c else 0)=c*(((univ : Finset J).filter m).card:ℝ) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have R (m : J→Prop) [DecidablePred m] (c : ℝ) :
      (∑ i,if m i then c*g i else 0)=c*(∑ i∈(univ : Finset J).filter m,g i) := by
    rw [←sum_filter,mul_sum]
  simp only [E,sum_add_distrib,L,R]

/-- Literal (B.4) exterior payment inequality, with the actual original
forecast histogram, original mark selection, original receiving score and
shared receipt and exact published coefficients and offsets. Input
categories retain the stated original deletion hypotheses. Other
nonnegative exterior terms pass through once, unchanged. -/
theorem actual_original_exterior_B4_payment {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A)
    (tr : Fin N→((Fin M→Bool)×(Fin N→Option Bool))→C) (k : Fin N→Tier)
    (T DE refund : ℝ) (HT : 9.55≤T) :
    let pre := fun i : Fin N=>actualArmPre H X i.val
    let Z : Fin N→Site ((Fin M→Bool)×(Fin N→Option Bool)) C := fun i=>(exactPhysicalSite p (pre i) (fun z=> !(X z i)) (tr i))
    let ν := fun i : Fin N=>physicalν p (pre i) H X d i
    let stock := fun i : Fin N=>actualSelectedStock p (pre i) X i (exactB4MarkTier (k i))
    let price := fun i : Fin N=>actualSelectedPrice p (pre i) X i (exactB4MarkTier (k i))
    let lam := actualExteriorLambda p H X
    let ι := actualExteriorIota p H X
    let W := (∑ i,(sourceSelectedSite T (Z i) (k i)+0.97*stock i)) +
       (T+(nu:ℝ)-2.47)*lam-0.97*(∑ i,price i*ν i)+DE+refund
    (∀ i,0.61120≤avg (Z i)) →
    (∀ i,category (k i) (Z i)) →
      (∑ i : Fin N,exactB4Demand (k i) (gat (Z i)))+
        (0.84950838+T-9.55)*lam+0.97*6.121807717454*ι+
        0.97*(∑ i,(6.121807717454-price i)*ν i)+DE+refund≤W := by
  dsimp only
  let pre := fun i : Fin N=>actualArmPre H X i.val
  let Z : Fin N→Site ((Fin M→Bool)×(Fin N→Option Bool)) C := fun i=>(exactPhysicalSite p (pre i) (fun z=> !(X z i)) (tr i))
  let ν := fun i : Fin N=>physicalν p (pre i) H X d i
  let stock := fun i : Fin N=>actualSelectedStock p (pre i) X i (exactB4MarkTier (k i))
  let price := fun i : Fin N=>actualSelectedPrice p (pre i) X i (exactB4MarkTier (k i))
  let lam := actualExteriorLambda p H X
  let ι := actualExteriorIota p H X
  try dsimp only
  intro HM HC
  have Local (i : Fin N) : exactB4Demand (k i) (gat (Z i))≤sourceSelectedSite T (Z i) (k i)+0.97*stock i := by
    have E := exact_physical_histogram_original_law p p0 p1 (pre i) (fun z=> !(X z i)) (tr i)
    exact actual_site_exact_B4 (Z i) (k i) T (stock i) HT E.1 E.2.1 E.2.2.1
      (HM i) (HC i) (exactB4_stock_nonnegative p (pre i) X i _) (by
        intro K
        have H := exact_physical_first_stock p p0 p1 (pre i) X i (tr i)
        change secondStock (WAvg (Z i).w (Z i).x) (WAvg (Z i).w fun j=>qRate ((Z i).x j))
          (markEll (Z i).w (Z i).x) (markLeak (Z i).w (Z i).x)≤stock i
        simp only [stock,K,exactB4MarkTier]
        exact H.symm.le)
  have D := sum_le_sum (s:=univ) fun i _=>Local i
  have L0 := actualExteriorLambda_nonnegative p p0 p1 H X d
  have E := FranklV22YZReceiptFuture.B6_exact ν price lam ι (T+(nu:ℝ)) 6.121807717454
    (actual_exterior_receipt_fin_telescope p p0 p1 H X d)
  have C : 0.84950838+T-9.55≤T+(nu:ℝ)-2.47-0.97*6.121807717454 := by
    norm_num [nu,a,gamma]
    linarith
  have M := mul_le_mul_of_nonneg_right C L0
  change (∑ i : Fin N,exactB4Demand (k i) (gat (Z i)))+
      (0.84950838+T-9.55)*lam+0.97*6.121807717454*ι+
      0.97*(∑ i,(6.121807717454-price i)*ν i)+DE+refund≤
        (∑ i,(sourceSelectedSite T (Z i) (k i)+0.97*stock i)) +
        (T+(nu:ℝ)-2.47)*lam-0.97*(∑ i,price i*ν i)+DE+refund
  linarith only [D,E,M]

theorem actual_original_exterior_B4_printed_count_payment {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A)
    (tr : Fin N→((Fin M→Bool)×(Fin N→Option Bool))→C) (k : Fin N→Tier)
    (T DE refund : ℝ) (HT : 9.55≤T) :
    let pre := fun i : Fin N=>actualArmPre H X i.val
    let Z : Fin N→Site ((Fin M→Bool)×(Fin N→Option Bool)) C := fun i=>(exactPhysicalSite p (pre i) (fun z=> !(X z i)) (tr i))
    let ν := fun i : Fin N=>physicalν p (pre i) H X d i
    let stock := fun i : Fin N=>actualSelectedStock p (pre i) X i (exactB4MarkTier (k i))
    let price := fun i : Fin N=>actualSelectedPrice p (pre i) X i (exactB4MarkTier (k i))
    let lam := actualExteriorLambda p H X
    let ι := actualExteriorIota p H X
    let W := (∑ i,(sourceSelectedSite T (Z i) (k i)+0.97*stock i)) +
       (T+(nu:ℝ)-2.47)*lam-0.97*(∑ i,price i*ν i)+DE+refund
    (∀ i,0.61120≤avg (Z i)) →
    (∀ i,category (k i) (Z i)) →
      0.0000040593*(((univ : Finset (Fin N)).filter (fun i=>k i=.ordinaryLow)).card:ℝ)+
      0.00001237*(((univ : Finset (Fin N)).filter (fun i=>k i=.featureLow)).card:ℝ)+
      0.20388892*(∑ i∈(univ : Finset (Fin N)).filter (fun i=>k i=.first),gat (Z i))+
      0.00397453*(∑ i∈(univ : Finset (Fin N)).filter (fun i=>k i=.ordinaryHigh),gat (Z i))+
      0.00480046*(∑ i∈(univ : Finset (Fin N)).filter (fun i=>k i=.featureHigh),gat (Z i))+
        (0.84950838+T-9.55)*lam+0.97*6.121807717454*ι+
        0.97*(∑ i,(6.121807717454-price i)*ν i)+DE+refund≤W := by
  try dsimp only
  intro HM HC
  have P := actual_original_exterior_B4_payment p p0 p1 H X d tr k T DE refund HT HM HC
  dsimp only at P
  rw [exact_B4_demand_sum] at P
  exact P

end FranklV22YZExteriorOriginalFourClasses
#print axioms FranklV22YZExteriorOriginalFourClasses.actual_original_exterior_B4_payment
#print axioms FranklV22YZExteriorOriginalFourClasses.actual_original_exterior_B4_printed_count_payment
