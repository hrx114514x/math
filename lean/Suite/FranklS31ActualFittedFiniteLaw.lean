import Suite.FranklS31ActualCompactEndpointAssembly
import Suite.FranklV22YZLateActualFitWindowEndpoint

namespace FranklS31ActualFittedFiniteLaw
open Finset Set
open scoped BigOperators
open FranklS31ActualSmallTail FranklS31SevenSingleton FranklS31ActualCompactEndpointAssembly
open FranklS31InsideFittedBand FranklS31ActualTileReduction FranklS31FeatureGram
open FranklS31ActualFeatureSeries (rateFeature pen)
open FranklS31TightRowOne (z m)
open FranklS31TwoRateWeight (twoRateWeight rowPair rowSingleton)
open FranklV22ShiftExtremeSupport (meanSimplex)
open FranklV22ShiftMomentConcavity (linearWeighted)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateActualFitWindowEndpoint (actual_A0_strict_closed)
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def paidScore (j : Fin 7) (x r : I→ℝ) (q : ℝ) : ℝ :=
  constR z * (constR (fixedE j)+constR βE*A0 q+
    (∑ i,r i*actualSite j (x i))+
    (1/2:ℝ)*(∑ i,∑ k,r i*r k*gram (x i) (x k))+
    reciprocalPoly s31HighN ((stripe j).ξ:ℝ) (feature x r-(centerQ j:ℝ)))

private theorem gram_self (x : ℝ) : gram x x=0 := by unfold gram; ring
private theorem gram_swap (x y : ℝ) : gram x y=gram y x := by unfold gram; rw [mul_comm y x]; ring

theorem two_support_actual_law_bound
    (j : Fin 7) (x r : I→ℝ) (q : ℝ) (Q : q∈Icc (0.85248:ℝ) 0.8556)
    (X : ∀ i,x i∈Ioc (0:ℝ) 1) (P : r∈meanSimplex (fun i=>A0 (x i)) (A0 q))
    (C : (univ.filter (fun i=>0<r i)).card≤2)
    (pairs : ∀ {a b : ℝ}, a∈Ioc (0:ℝ) 1 → b∈Ioc (0:ℝ) 1 → q∈Icc a b →
      -loss j≤actualPair j q a b-debit j) :
    -loss j≤paidScore j x r q-debit j := by
  classical
  have qI : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85248).trans_le Q.1,Q.2.trans (by norm_num)⟩
  let S := univ.filter (fun i=>0<r i)
  have nz (i : I) (hi : i∉S) : r i=0 := by
    apply le_antisymm _ (P.1 i)
    exact le_of_not_gt (fun w=>hi (mem_filter.mpr ⟨mem_univ _,w⟩))
  have restrict (f : I→ℝ) : (∑ i,r i*f i)=∑ i∈S,r i*f i := by
    symm
    apply sum_subset (subset_univ S)
    intro i _ h
    rw [nz i h,zero_mul]
  have one : ∑ i∈S,r i=1 := by
    simpa only [mul_one,P.2.1] using (restrict (fun _=>1)).symm
  have fit : ∑ i∈S,r i*A0 (x i)=A0 q := (restrict (fun i=>A0 (x i))).symm.trans P.2.2
  have G : (∑ i,∑ k,r i*r k*gram (x i) (x k))=
      ∑ i∈S,∑ k∈S,r i*r k*gram (x i) (x k) := by
    simp_rw [mul_assoc,←mul_sum]
    rw [restrict]
    exact sum_congr rfl (fun i _=>congrArg (r i * ·) (restrict (fun k=>gram (x i) (x k))))
  have SC : S.card≤2 := C
  have nonempty : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at one
    norm_num at one
  unfold paidScore feature
  rw [G,restrict (fun i=>rateFeature (x i)),restrict (fun i=>actualSite j (x i))]
  by_cases C1 : S.card=1
  · obtain ⟨i,E⟩ := Finset.card_eq_one.mp C1
    have wi : r i=1 := by simpa only [E,sum_singleton] using one
    have F : A0 (x i)=A0 q := by simpa only [E,sum_singleton,wi,one_mul] using fit
    have xq : x i=q := actual_A0_strict_closed.injOn (X i) qI F
    have p := singleton_net j Q
    simp only [E,sum_singleton,wi,one_mul,gram_self,mul_zero,add_zero,xq]
    exact p
  · have SC2 : S.card=2 := by have Sp := Finset.card_pos.mpr nonempty; omega
    obtain ⟨i,k,N,E⟩ := Finset.card_eq_two.mp SC2
    have ordered (i k : I) (N : i≠k) (E : S={i,k}) (ord : x i≤x k) :
        -loss j ≤ constR z*(constR (fixedE j)+constR βE*A0 q+
          (∑ n∈S,r n*actualSite j (x n))+
          (1/2:ℝ)*(∑ n∈S,∑ l∈S,r n*r l*gram (x n) (x l))+
          reciprocalPoly s31HighN (stripe j).ξ ((∑ n∈S,r n*rateFeature (x n))-(centerQ j:ℝ)))-debit j := by
      have S1 : r i+r k=1 := by simpa only [E,sum_pair N] using one
      have F : r i*A0 (x i)+r k*A0 (x k)=A0 q := by simpa only [E,sum_pair N] using fit
      have wr : r k=1-r i := by linarith only [S1]
      have dq : A0 q-A0 (x k)=r i*(A0 (x i)-A0 (x k)) := by
        calc
          _ = r i*A0 (x i)+r k*A0 (x k)-A0 (x k) := by rw [F]
          _ = _ := by rw [wr]; ring
      have axy : 0≤A0 (x i)-A0 (x k) := sub_nonneg.mpr
        (actual_A0_strict_closed.antitoneOn (X i) (X k) ord)
      have low : A0 (x k)≤A0 q := by
        apply sub_nonneg.mp
        rw [dq]
        exact mul_nonneg (P.1 i) axy
      have high : A0 q≤A0 (x i) := by
        have T := mul_nonneg (P.1 k) axy
        have E' : A0 (x i)-A0 q=r k*(A0 (x i)-A0 (x k)) := by rw [←F,wr]; ring
        exact sub_nonneg.mp (E'.symm ▸ T)
      have oq : q∈Icc (x i) (x k) :=
        ⟨le_of_not_gt (fun h=>not_lt_of_ge high (actual_A0_strict_closed qI (X i) h)),
         le_of_not_gt (fun h=>not_lt_of_ge low (actual_A0_strict_closed (X k) qI h))⟩
      have A := pairs (X i) (X k) oq
      rcases eq_or_lt_of_le ord with eq|lt
      · have fi : x i=q := le_antisymm oq.1 (oq.2.trans_eq eq.symm)
        have fk : x k=q := eq.symm.trans fi
        have s := singleton_net j Q
        have sim : constR z*(constR (fixedE j)+constR βE*A0 q+
          (∑ n∈S,r n*actualSite j (x n))+
          (1/2:ℝ)*(∑ n∈S,∑ l∈S,r n*r l*gram (x n) (x l))+
          reciprocalPoly s31HighN (stripe j).ξ ((∑ n∈S,r n*rateFeature (x n))-(centerQ j:ℝ))) =
          singletonActual j q := by
          simp only [E,sum_pair N,fi,fk,gram_self,mul_zero,add_zero,wr,singletonActual,rowSingleton]
          ring
        rw [sim]
        exact s
      · have D : A0 (x k)<A0 (x i) := actual_A0_strict_closed (X i) (X k) lt
        have W : twoRateWeight q (x i) (x k)=r i := by
          unfold twoRateWeight
          apply (div_eq_iff (sub_ne_zero.mpr (ne_of_gt D))).2
          exact dq
        have sim : constR z*(constR (fixedE j)+constR βE*A0 q+
          (∑ n∈S,r n*actualSite j (x n))+
          (1/2:ℝ)*(∑ n∈S,∑ l∈S,r n*r l*gram (x n) (x l))+
          reciprocalPoly s31HighN (stripe j).ξ ((∑ n∈S,r n*rateFeature (x n))-(centerQ j:ℝ))) =
          actualPair j q (x i) (x k) := by
          simp only [E,sum_pair N,gram_self,mul_zero,zero_add,add_zero,gram_swap (x k) (x i),
            actualPair,rowPair,W,wr]
          ring
        rw [sim]
        exact A
    rcases le_total (x i) (x k) with O|O
    · exact ordered i k N E O
    · exact ordered k i N.symm (E.trans (by ext a; simp [or_comm])) O

end FranklS31ActualFittedFiniteLaw
#print axioms FranklS31ActualFittedFiniteLaw.two_support_actual_law_bound
