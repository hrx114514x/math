import Suite.FranklV10MaskedTheorem
import Suite.FranklV10MaskedBase

namespace FranklV10MaskedHard
open Finset Set Real FranklV10MaskedConstants FranklV10MaskedJensen FranklV10MaskedTheorem FranklV10MaskedBase
noncomputable section

/-- Finite-cell version of the exact hard-cutoff penalty of the note. -/
theorem conditional_mask_hard {I : Type*} (S : Finset I) (w v : I→ℝ) {a b x : ℝ}
    (hw : ∀ i∈S,0≤w i) (hW : ∑ i∈S,w i=1)
    (hv : ∀ i∈S,v i∈Icc (0:ℝ) 1) (ha : 0≤a) (ha' : a≤1)
    (hb : 0<b) (hb' : b<1) (hx : 0≤x) (hx' : x≤1) :
    let z := ∑ i∈S,w i*v i
    bitEntropy (x*z)-(∑ i∈S,w i*bitEntropy (x*v i)) ≥
      maskC a b*x*(bitEntropy z-(∑ i∈S,w i*bitEntropy (v i))-(∑ i∈S,w i*tailKL b (v i))
        -(if x<a then log 2 else 0)) := by
  classical
  dsimp only
  let z := ∑ i∈S,w i*v i
  have hc := maskC_nonneg ha ha' hb.le hb'
  by_cases hax : a≤x
  · have hh := conditional_mask_jensen S w v x (maskC a b) b hw hW hv hx hc hb hb'
      (truncated_concave ha hax hx' hb hb')
    simpa only [if_neg (not_lt.mpr hax),sub_zero] using hh
  · rw [if_pos (lt_of_not_ge hax)]
    have hz₀ : 0≤z := sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hv i hi).1)
    have hz₁ : z≤1 := by
      calc
        _ ≤ ∑ i ∈ S,w i*1 := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hv i hi).2 (hw i hi))
        _ = _ := by simpa
    have h₀ := entropy_cell_baseline S w v hw hW hv hx hx'
    have h₁ := bit_entropy_le_log_two hz₀ hz₁
    have h₂ := sum_nonneg (fun i hi => mul_nonneg (hw i hi) (bit_entropy_nonneg (hv i hi).1 (hv i hi).2))
    have h₃ := sum_nonneg (fun i hi => mul_nonneg (hw i hi) (tailKL_nonneg hb hb' (hv i hi).1 (hv i hi).2))
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc hx) (by linarith only [h₁,h₂,h₃])).trans
      (sub_nonneg.mpr h₀)

end
end FranklV10MaskedHard
#print axioms FranklV10MaskedHard.conditional_mask_hard
