import Suite.FranklV22ShiftThreeDirection
import Mathlib.Analysis.Convex.Extreme

namespace FranklV22ShiftExtremeSupport
open Finset Set FranklV22ShiftThreeDirection
variable {J : Type*} [Fintype J] [DecidableEq J]

def meanSimplex (x : J→ℝ) (m : ℝ) : Set (J→ℝ) :=
  {p | (∀ i, 0≤p i) ∧ (∑ i,p i)=1 ∧ (∑ i,p i*x i)=m}

theorem extreme_no_three (x p : J→ℝ) (m : ℝ)
    (hp : p∈(meanSimplex x m).extremePoints ℝ)
    {i j k : J} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hi : 0<p i) (hj : 0<p j) (hk : 0<p k) : False := by
  obtain ⟨d,hd,hds,hdm,hzero⟩ := exists_null_direction x hij hik hjk
  have hp' := (mem_extremePoints_iff_left.mp hp)
  have hp₀ : ∀ l,0≤p l := hp'.1.1
  let A := min (p i) (min (p j) (p k))
  let B := 1+|d i|+|d j|+|d k|
  let t := A/B
  have hA : 0<A := lt_min hi (lt_min hj hk)
  have hB : 0<B := by dsimp [B]; positivity
  have ht : 0<t := div_pos hA hB
  have hpos (l) : t*|d l|≤p l := by
    have bar (h₁ : A≤p l) (h₂ : |d l|≤B) : t*|d l|≤p l := by
      calc t*|d l| ≤ t*B := mul_le_mul_of_nonneg_left h₂ ht.le
        _ = A := div_mul_cancel₀ A hB.ne'
        _ ≤ p l := h₁
    by_cases hli : l=i
    · subst l
      apply bar (min_le_left ..)
      dsimp [B]; linarith [abs_nonneg (d j),abs_nonneg (d k)]
    by_cases hlj : l=j
    · subst l
      apply bar ((min_le_right ..).trans (min_le_left ..))
      dsimp [B]; linarith [abs_nonneg (d i),abs_nonneg (d k)]
    by_cases hlk : l=k
    · subst l
      apply bar ((min_le_right ..).trans (min_le_right ..))
      dsimp [B]; linarith [abs_nonneg (d i),abs_nonneg (d j)]
    rw [hzero l hli hlj hlk,abs_zero,mul_zero]
    exact hp₀ l
  let u : J→ℝ := fun l => p l+t*d l
  let v : J→ℝ := fun l => p l-t*d l
  have hu : u∈meanSimplex x m := by
    refine ⟨fun l => ?_,?_,?_⟩
    · have hh := mul_le_mul_of_nonneg_left (neg_abs_le (d l)) ht.le
      show 0≤p l+t*d l
      linarith [hpos l]
    · simp only [u,sum_add_distrib,←mul_sum,hds,mul_zero,add_zero]
      exact hp'.1.2.1
    · simp only [u,add_mul,sum_add_distrib,mul_assoc,←mul_sum,hdm,mul_zero,add_zero]
      exact hp'.1.2.2
  have hv : v∈meanSimplex x m := by
    refine ⟨fun l => ?_,?_,?_⟩
    · have hh := mul_le_mul_of_nonneg_left (le_abs_self (d l)) ht.le
      exact sub_nonneg.mpr (hh.trans (hpos l))
    · simp only [v,sum_sub_distrib,←mul_sum,hds,mul_zero,sub_zero]
      exact hp'.1.2.1
    · simp only [v,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum,hdm,mul_zero,sub_zero]
      exact hp'.1.2.2
  have hs : p∈openSegment ℝ u v := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext l
    change (1/2:ℝ)*(p l+t*d l)+(1/2:ℝ)*(p l-t*d l)=p l
    ring
  have he := hp'.2 u hu v hv hs
  apply hd
  ext l
  have hh := congr_fun he l
  change p l+t*d l=p l at hh
  change d l=0
  exact (mul_eq_zero.mp (by linarith only [hh] : t*d l=0)).resolve_left ht.ne'

end FranklV22ShiftExtremeSupport
#print axioms FranklV22ShiftExtremeSupport.extreme_no_three
