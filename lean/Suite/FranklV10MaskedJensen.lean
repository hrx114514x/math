import Suite.FranklV10MaskedConstants
import Mathlib.Analysis.Convex.Jensen

namespace FranklV10MaskedJensen
open Finset Real FranklV10Coupling FranklV10MaskedConstants
noncomputable section
variable {I : Type*} [DecidableEq I]

theorem bit_entropy_nonneg {u : ℝ} (hu : 0≤u) (hu' : u≤1) : 0≤bitEntropy u := by
  unfold bitEntropy entropyTerm
  apply add_nonneg <;> apply neg_nonneg.mpr <;>
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (log_nonpos (by linarith) (by linarith))

theorem bit_entropy_le_log_two {u : ℝ} (hu : 0≤u) (hu' : u≤1) : bitEntropy u≤log 2 := by
  have he (u : ℝ) : bitEntropy (1-u)=bitEntropy u := by unfold bitEntropy; ring_nf
  have haux (t : ℝ) (ht : (1/2:ℝ)≤t) (ht' : t≤1) : bitEntropy t≤log 2 := by
    by_cases h : t=1/2
    · subst t
      unfold bitEntropy entropyTerm
      norm_num [log_div]
      ring_nf
      exact le_rfl
    · have hh := truncated_entropy_affine (b := 1/2) (by norm_num) (by norm_num)
        (lt_of_le_of_ne ht (Ne.symm h)) ht'
      have hnn := tailKL_nonneg (b := 1/2) (by norm_num) (by norm_num) (by linarith) ht'
      rw [show (1:ℝ)-1/2=1/2 by norm_num,log_div one_ne_zero (by norm_num : (2:ℝ)≠0),log_one,zero_sub] at hh
      nlinarith
  by_cases h : (1/2:ℝ)≤u
  · exact haux u h hu'
  · have hh := haux (1-u) (by linarith [lt_of_not_ge h]) (by linarith)
    rwa [he] at hh

/-- Finite conditional-Jensen step of the masked-prefix theorem.  Once
the scalar truncated concavity is supplied, the cutoff has precisely the
claimed c*x times the truncated information gain, before expectation. -/
theorem conditional_mask_jensen (S : Finset I) (w v : I→ℝ) (x c b : ℝ)
    (hw : ∀ i∈S,0≤w i) (hW : ∑ i ∈ S,w i=1)
    (hv : ∀ i∈S,v i∈Set.Icc (0:ℝ) 1)
    (hx : 0≤x) (hc : 0≤c) (hb : 0<b) (hb' : b<1)
    (hconc : ConcaveOn ℝ (Set.Icc 0 1) (fun t => bitEntropy (x*t)-c*x*(bitEntropy t+tailKL b t))) :
    let z := ∑ i ∈ S,w i*v i
    bitEntropy (x*z)-(∑ i ∈ S,w i*bitEntropy (x*v i)) ≥
      c*x*(bitEntropy z-(∑ i ∈ S,w i*bitEntropy (v i))-(∑ i ∈ S,w i*tailKL b (v i))) := by
  dsimp only
  let z := ∑ i ∈ S,w i*v i
  have hz₀ : 0≤z := sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hv i hi).1)
  have hz₁ : z≤1 := by
    calc
      _ ≤ ∑ i ∈ S,w i*1 := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hv i hi).2 (hw i hi))
      _ = _ := by simpa
  have hh := hconc.le_map_sum hw hW hv
  simp only [smul_eq_mul] at hh
  change (∑ i ∈ S,w i*(bitEntropy (x*v i)-c*x*(bitEntropy (v i)+tailKL b (v i)))) ≤
    bitEntropy (x*z)-c*x*(bitEntropy z+tailKL b z) at hh
  have hh' (i : I) : w i*(bitEntropy (x*v i)-c*x*(bitEntropy (v i)+tailKL b (v i))) =
    w i*bitEntropy (x*v i) - c*x*(w i*bitEntropy (v i)+w i*tailKL b (v i)) := by ring
  simp_rw [hh'] at hh
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib] at hh
  have htail := mul_nonneg (mul_nonneg hc hx) (tailKL_nonneg hb hb' hz₀ hz₁)
  linarith only [hh,htail]

/-- Algebraic continuous correction from the note. Inputs are the actual
nonnegative average tail divergence and the entropy Jensen gap. -/
theorem continuous_cutoff_transfer {a b x H B : ℝ}
    (ha : 0≤a) (ha' : a≤1) (hb : 0≤b) (hb' : b<1) (hx : 0≤x) (hxa : x≤a)
    (hH : H≤log 2) (hB : 0≤B) :
    maskC a b*x*(H-B-(log 2)*(b*(a-x)/(1-b*x))) ≤ maskC x b*x*(H-B) := by
  have hax : a*b<1 := (mul_le_of_le_one_left hb ha').trans_lt hb'
  have hp : 0<maskC a b := div_pos (sub_pos.mpr hb') (sub_pos.mpr hax)
  have hfrac := mask_fraction_loss ha ha' hb hb' hx hxa
  rw [← hfrac]
  have hxb : b*x<1 := by
    rw [mul_comm]; exact (mul_le_of_le_one_left hb (hxa.trans ha')).trans_lt hb'
  have hfac : 0≤1-maskC x b/maskC a b := by
    rw [hfrac]
    exact div_nonneg (mul_nonneg hb (sub_nonneg.mpr hxa)) (sub_nonneg.mpr hxb.le)
  have hmul := mul_le_mul_of_nonneg_left (show H-B≤log 2 by linarith)
    (mul_nonneg (mul_nonneg hp.le hx) hfac)
  have he : maskC a b*x*(1-maskC x b/maskC a b) =
    (maskC a b-maskC x b)*x := by field_simp [hp.ne']; ring
  rw [he] at hmul
  have hf : maskC a b*x*(H-B-log 2*(1-maskC x b/maskC a b)) =
    maskC a b*x*(H-B)-((maskC a b-maskC x b)*x)*log 2 := by
    rw [← he]
    ring
  rw [hf]
  linarith only [hmul]

end
end FranklV10MaskedJensen
#print axioms FranklV10MaskedJensen.conditional_mask_jensen
#print axioms FranklV10MaskedJensen.continuous_cutoff_transfer
