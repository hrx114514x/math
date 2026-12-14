import Suite.FranklV22YZStoppedVariance
import Suite.FranklV22YZEarlyMoment

namespace FranklV22YZEarlyOrientationMomentGuard
open Real Set
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22ShiftRatEntropy
open FranklV22YZStoppedVariance

theorem source_088906_entropy : bitEntropy (0.088906:ℝ)<0.30 := by
  have hv : valid (0.088906:ℚ) := by native_decide
  have HH := (bounded_h (0.088906:ℚ) hv).2
  have h' : (Hhi (0.088906:ℚ):ℝ)<((0.30:ℚ):ℝ) := Rat.cast_lt.mpr (by native_decide)
  push_cast at HH h'
  have eq : bitEntropy (0.088906:ℝ)=FranklV22ShiftEntropyConcave.h 0.088906 := by
    unfold bitEntropy FranklV10Coupling.entropyTerm FranklV22ShiftEntropyConcave.h
    ring
  exact eq.trans_lt (HH.trans_lt h')

theorem actual_early_30_variance_floor {J : Type*} [Fintype J] (w p : J→ℝ)
    (hw : ∀ i,0≤w i) (hn : ∑ i,w i=1) (hp : ∀ i,p i∈Icc 0 1)
    (he : (0.30:ℝ) ≤ ∑ i,w i*bitEntropy (p i)) :
    (0.088906:ℝ)*(1-0.088906) ≤ ∑ i,w i*(p i*(1-p i)) := by
  let v := fun i => p i*(1-p i)
  have hv : ∀ i, v i ∈ Icc (0:ℝ) (1/4) := by
    intro i
    exact ⟨mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2),by unfold v; nlinarith [sq_nonneg (p i-1/2)]⟩
  have hmean : ∑ i,w i*v i ∈ Icc (0:ℝ) (1/4) := by
    constructor
    · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hv i).1)
    · have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (hv i).2 (hw i))
      rwa [← Finset.sum_mul,hn,one_mul] at hh
  have hj := varEntropy_concave.le_map_sum (t:=Finset.univ) (fun i _ => hw i) hn (fun i _ => hv i)
  simp only [v,smul_eq_mul,entropy_of_actual_variance] at hj
  by_contra h
  have h₀ := varEntropy_monotone hmean (by constructor <;> norm_num) (le_of_lt (lt_of_not_ge h))
  rw [entropy_of_actual_variance] at h₀
  exact not_lt_of_ge (he.trans (hj.trans h₀)) source_088906_entropy

noncomputable def original_low_up (q m e : ℝ) :=
  max 0 (min ((bitEntropy m-e)/2-m*(q-m))
      (m*(1-q)-(0.088906:ℝ)*(1-0.088906)))

theorem actual_original_low_up_down {I : Type*} [Fintype I] (q m : ℝ) (w x : I→ℝ)
    (hM : m∈Ioo (0:ℝ) 1) (hx : ∀ i,x i∈Icc 0 1) (hw : ∀ i,0≤w i)
    (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*x i=m)
    (he : (0.30:ℝ)≤∑ i,w i*bitEntropy (x i)) :
    let U := ∑ i,w i*(x i)^2
    let e := ∑ i,w i*bitEntropy (x i);
    -m*(q-m) ≤ U-m*q ∧ U-m*q ≤ original_low_up q m e := by
  dsimp only
  have V1 := FranklV22YZEarlyMoment.fitted_conditional_variance w x m hw hw1 hm hM hx
  have V2 := actual_early_30_variance_floor w x hw hw1 hx he
  have V0 : 0≤∑ i,w i*(x i-m)^2 :=
    Finset.sum_nonneg fun i _=>mul_nonneg (hw i) (sq_nonneg _)
  have A (i : I) : w i*(x i*(1-x i))=w i*x i-w i*(x i)^2 := by ring
  have B (i : I) : w i*(x i-m)^2=w i*(x i)^2-(2*m)*(w i*x i)+m^2*w i := by ring
  simp_rw [A,Finset.sum_sub_distrib,hm] at V1 V2
  simp_rw [B,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hm,hw1] at V0
  constructor
  · nlinarith only [V0]
  · unfold original_low_up
    apply le_trans _ (le_max_right _ _)
    exact le_min (by nlinarith only [V1]) (by nlinarith only [V2])

end FranklV22YZEarlyOrientationMomentGuard
#print axioms FranklV22YZEarlyOrientationMomentGuard.actual_original_low_up_down
