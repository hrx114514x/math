import Suite.FranklV22YZLateFirstOuterConfig
import Suite.FranklV22YZLateOuterPairBoxes
import Suite.FranklV22YZLatePairTailSeries

namespace FranklV22YZLateFirstOuterAlternate
open Real Set Finset
open scoped BigOperators
open FranklV22YZIntervals
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateFirstOuterConfig
open FranklV22YZLateOuterPairBoxes (atomicSite)
open FranklV22YZLatePairTailSeries (S29_mixed_kernel_gap)
open FranklV22YZLateTwoRootPrice (twoBranch)
open FranklV22YZLateOuterNumerator (physicalOffset)

def altEta : ℚ := 0.54

noncomputable def altSite (x : ℝ) :=
  atomicSite trueIndependent sourceΓ (compareM:ℝ) trueK (compareTau:ℝ) trueDelta
    trueEntropyPrice (altEta:ℝ) x

theorem finite_diagonal_kernel_bound {I : Type*} [Fintype I] (p x : I→ℝ)
    (P : ∀ i,0≤p i) (S : ∑ i,p i=1) (X : ∀ i,x i∈Set.Ioc (0:ℝ) 1) :
    (∑ i,p i*A0 (x i*x i))≤∑ i,∑ j,p i*p j*A0 (x i*x j) := by
  have F (i j : I) : (A0 (x i*x i)+A0 (x j*x j))/2≤A0 (x i*x j) := by
    linarith only [S29_mixed_kernel_gap (X i) (X j),div_nonneg (sq_nonneg (x i-x j)) (by norm_num : (0:ℝ)≤2)]
  have H := Finset.sum_le_sum (s:=Finset.univ) fun i _=>Finset.sum_le_sum (s:=Finset.univ)
    fun j _=>mul_le_mul_of_nonneg_left (F i j) (mul_nonneg (P i) (P j))
  have E (i j : I) : p i*p j*((A0 (x i*x i)+A0 (x j*x j))/2)=
      (p i*A0 (x i*x i))*p j/2+p i*(p j*A0 (x j*x j))/2 := by ring
  simp only [E,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,←Finset.sum_mul,S,one_mul,mul_one] at H
  linarith only [H]

theorem original_first_outer_law_from_affine_site {I : Type*} [Fintype I] (p x : I→ℝ) (q : ℝ)
    (CA : Holds αI trueIndependent) (CB : Holds baseI trueBase)
    (P : ∀ i,0≤p i) (S : ∑ i,p i=1) (X : ∀ i,x i∈Set.Ioc (0:ℝ) 1)
    (E : ∑ i,p i*A0 (x i)=A0 q) (q0 : 1.05≤A0 q)
    (recip : (compareM:ℝ)*(∑ i,p i*(x i)⁻¹)≤1)
    (site : ∀ i,0.44*A0 (x i)+0.33≤altSite (x i)) :
    (0.019:ℝ)<
      trueIndependent*(∑ i,∑ j,p i*p j*A0 (x i*x j))+
      sourceΓ*(trueK-(compareTau:ℝ)^2+
        ∑ i,p i*twoBranch (x i/(compareM:ℝ)) (A0 (x i*x i)-trueK) (compareTau:ℝ) 0.09 trueDelta (compareM:ℝ))-
      trueEntropyPrice*A0 q-physicalOffset 0.001 (compareM:ℝ)/(compareM:ℝ)^2 := by
  have α0 : 0≤trueIndependent := (by norm_num [αI,Rat.cast_ofScientific] : (0:ℝ)≤(αI.lo:ℝ)).trans CA.1
  have H := mul_le_mul_of_nonneg_left (finite_diagonal_kernel_bound p x P S X) α0
  have F := Finset.sum_le_sum (s:=Finset.univ) fun i _=>mul_le_mul_of_nonneg_left (site i) (P i)
  have L (i : I) : p i*(0.44*A0 (x i)+0.33)=0.44*(p i*A0 (x i))+p i*0.33 := by ring
  have R (i : I) : p i*altSite (x i)=
      trueIndependent*(p i*A0 (x i*x i))+
      sourceΓ*(p i*twoBranch (x i/(compareM:ℝ)) (A0 (x i*x i)-trueK) (compareTau:ℝ) 0.09 trueDelta (compareM:ℝ))-
      trueEntropyPrice*(p i*A0 (x i))+
      ((altEta:ℝ)*(compareM:ℝ))*(p i*(x i)⁻¹) := by
    unfold altSite atomicSite
    ring
  simp only [L,R,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,S,one_mul,E] at F
  have Q := mul_le_mul_of_nonneg_left recip (show 0≤(altEta:ℝ) by norm_num [altEta,Rat.cast_ofScientific])
  have B := CB.1
  change (baseI.lo:ℝ)≤trueBase at B
  unfold trueBase at B
  norm_num [baseI,altEta,reciprocal,Rat.cast_ofScientific] at B Q F ⊢
  linarith only [F,H,B,Q,q0]

end FranklV22YZLateFirstOuterAlternate
#print axioms FranklV22YZLateFirstOuterAlternate.original_first_outer_law_from_affine_site
