import Suite.FranklV22YZLateOuterFittedScore
import Suite.FranklV22YZLateOuterNumeratorBoxes
import Suite.FranklV22YZLateFittedMean
import Suite.FranklV22YZLateXIMean

namespace FranklV22YZLateOuterMeanTransport
open Real Set Finset
open scoped BigOperators
open FranklV22YZIntervals
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceS sourceΓ sourceT)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator
open FranklV22YZLateTwoRootPrice (twoBranch)
open FranklV22YZLateFittedMean (root alternate original_D2_fitted_price_is_nondecreasing)
open FranklV22YZLateXIMean (mixed_xi_actual_mean_monotone)
open FranklV22YZLatePhysicalBinomialReserve (xiMixed)

theorem normalizedTail_strictMonoOn {allowance margin : ℚ}
    (n : ℕ) {M : QInterval} (H : coverNumerator allowance margin n M=true)
    (P : 0<M.lo) (margin0 : 0≤margin) {q : ℝ}
    (Q : q∈Set.Ioo (0:ℝ) 1) (qr : q≤(roof:ℝ)) :
    StrictMonoOn (normalizedTail allowance q) (Set.Icc (M.lo:ℝ) (M.hi:ℝ)) := by
  have E {m : ℝ} (hm : m∈Set.Icc (M.lo:ℝ) (M.hi:ℝ)) :
      ∃ d,HasDerivAt (normalizedTail allowance q) (d/m^3) m ∧ 0<d/m^3 := by
    have m0 := (Rat.cast_pos.mpr P).trans_le hm.1
    obtain ⟨d,D,L⟩ := coverNumerator_sound n H hm m0 Q qr
    exact ⟨d,D,div_pos ((Rat.cast_nonneg.mpr margin0).trans_lt L) (pow_pos m0 _)⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro x hx
    obtain ⟨_,h,_⟩ := E hx
    exact h.continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨_,h,P⟩ := E ⟨hx.1.le,hx.2.le⟩
    rw [h.deriv]
    exact P

theorem actual_twoBranch_monotone {m n τ δ b D x : ℝ}
    (M : 0<m) (N : m≤n) (T : 0<τ) (X : 0<x) (Δ : 0≤δ) (B0 : 0≤b)
    (R : 0<m^2*τ^2-δ*b) :
    twoBranch (x/m) D τ b δ m≤twoBranch (x/n) D τ b δ n := by
  have E (u : ℝ) (u0 : 0<u) : sqrt (τ^2-δ*b/u^2)=root u τ δ b/u := by
    unfold root
    have F : τ^2-δ*b/u^2=(u^2*τ^2-δ*b)/u^2 := by field_simp [u0.ne']; ring
    rw [F,Real.sqrt_div' _ (sq_nonneg u),Real.sqrt_sq u0.le]
  unfold twoBranch
  rw [E m M,E n (M.trans_le N)]
  simpa only [alternate,add_comm] using
    original_D2_fitted_price_is_nondecreasing (D:=D) M N T X Δ B0 R

theorem actual_outer_independent_weight_monotone {m n : ℝ} (M : m∈Set.Ioo (0:ℝ) 1)
    (N : n∈Set.Ioo (0:ℝ) 1) (J : m≤n) : indepWeight m ≤ indepWeight n := by
  have L := mixed_xi_actual_mean_monotone M N J
  unfold indepWeight
  exact div_le_div_of_nonneg_right (add_le_add_left L _) (by norm_num [sourceT])

noncomputable def normalizedFormula {I : Type*} [Fintype I]
    (p x : I→ℝ) (q k τ δ : ℝ) (allowance : ℚ) (m : ℝ) :=
    indepWeight m*(∑ j,∑ l,p j*p l*A0 (x j*x l))+
      sourceΓ*(k-τ^2+∑ j,p j*twoBranch (x j/m) (A0 (x j*x j)-k) τ 0.09 δ m)+
      normalizedTail allowance q m

theorem true_S30_normalized_lower_mean_transfer {I : Type*} [Fintype I]
    (p x : I→ℝ) (q k τ δ a b : ℝ) (allowance : ℚ)
    (A : a∈Set.Ioo (0:ℝ) 1) (B : b∈Set.Ioo (0:ℝ) 1) (ab : a≤b)
    (P : ∀ i,0≤p i) (X : ∀ i,x i∈Set.Ioc (0:ℝ) 1)
    (T : 0<τ) (Δ : 0≤δ) (R : 0<a^2*τ^2-δ*0.09)
    (S : normalizedTail allowance q a≤normalizedTail allowance q b) :
    normalizedFormula p x q k τ δ allowance a≤normalizedFormula p x q k τ δ allowance b := by
  have J : 0≤∑ j,∑ l,p j*p l*A0 (x j*x l) := by
    refine Finset.sum_nonneg fun j _=>Finset.sum_nonneg fun l _=>mul_nonneg (mul_nonneg (P j) (P l)) ?_
    unfold A0
    rw [FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
    have K : 0≤x j*x l := mul_nonneg (X j).1.le (X l).1.le
    exact div_nonneg (binEntropy_nonneg K (mul_le_one₀ (X j).2 (X l).1.le (X l).2)) K
  have K := mul_le_mul_of_nonneg_right (actual_outer_independent_weight_monotone A B ab) J
  have H := Finset.sum_le_sum (s:=Finset.univ) fun i _=>mul_le_mul_of_nonneg_left
    (actual_twoBranch_monotone (D:=A0 (x i*x i)-k) A.1 ab T (X i).1 Δ (by norm_num) R) (P i)
  have G := mul_le_mul_of_nonneg_left (add_le_add_left H (k-τ^2)) (show 0≤sourceΓ by
    norm_num [sourceΓ,sourceS])
  exact add_le_add (add_le_add K G) S

end FranklV22YZLateOuterMeanTransport
#print axioms FranklV22YZLateOuterMeanTransport.true_S30_normalized_lower_mean_transfer
