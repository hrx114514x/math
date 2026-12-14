import Suite.FranklV22ShiftMeshMinimum
import Suite.FranklV22ShiftMeshTransport
import Suite.FranklV22ShiftWholeConcavity
import Suite.FranklV22ShiftAnalyticTableR
import Suite.FranklV22ShiftAnalyticTableV

namespace FranklV22ShiftLateScalar
open Real Finset Set FranklV22ShiftMeshOptimize FranklV22ShiftMeshCell
open FranklV22ShiftMeshMinimum FranklV22ShiftMeshTransport FranklV22ShiftMeshTransition
open FranklV22ShiftWholeConcavity FranklV22ShiftAnalyticTableV FranklV22ShiftAnalyticTableR
open FranklV22ShiftJoinNumbers FranklV22ShiftJoin FranklV22ShiftKernelJensen FranklV22ShiftKernelGlue
open FranklV22ShiftAnalyticTableHU FranklV22ShiftMeshTables FranklV22ShiftRounding FranklV22ShiftExtremeSupport

noncomputable def realR : ℝ := FranklV22ShiftEntropyConcave.h mu-theta*FranklV22ShiftEntropyConcave.h 0.6112-
  (1-theta)*FranklV22ShiftEntropyConcave.h 0.39+((1-theta)*0.39)*kappa

theorem h_eq_bin : FranklV22ShiftEntropyConcave.h=binEntropy := by
  ext x
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold FranklV22ShiftEntropyConcave.h negMulLog
  ring

/-- SHIFT manuscript (4), before substituting the separately formalized
common-cell inequality. No external high/exterior certificate assumed. -/
theorem actual_late_scalar_4 {I : Type*} [Fintype I] (x p : I→ℝ) (C : ℝ)
    (hx : ∀ i,0≤x i ∧ x i≤1)
    (hp : p∈meanSimplex x (0.6112:ℝ))
    (hfloor : (0.295:ℝ)≤∑ i,p i*binEntropy (x i))
    {a : ℝ} (ha : 0<a) (ha1 : a<1) (hroot : kfun kappa (a*a)=0.38)
    (hslope : FranklV22ShiftKernelTail.K' kappa (a*a)≤0)
    (hC : (∑ i,p i*minorant kappa (sqrt 0.38) a (x i))≤C) :
    (-0.0039:ℝ)<
      -theta*(1+0.1)*0.0074+γ*realR+(1-theta)*
      ((1+0.1)*(∑ i,∑ j,p i*p j*binEntropy (x i*x j))+
        γ*C-(1+0.1+γ)*(∑ i,p i*binEntropy (x i))) := by
  let L := minorant kappa (sqrt 0.38) a
  have ht : 0<sqrt (0.38:ℝ) := by positivity
  have hL : ConcaveOn ℝ (Set.Icc 0 1) L :=
    whole_concave ha ha1 ht (by rwa [sq_sqrt (by norm_num)]) hslope
  choose w hw he using fun i => can_round_on_exact_mesh (x i) (hx i).1 (hx i).2
  let q := mix p w
  have hz (i : J) : z i∈Set.Icc (0:ℝ) 1 := cell_bound i (by omega)
  have hq0 (i : J) : 0≤q i := sum_nonneg (fun j _ => mul_nonneg (hp.1 j) ((hw j).1 i))
  have hqMassMean := rounded_mass_mean p x (fun i : J => z i) w hw
  have hrough := averaged_rounding x p (fun i : J => z i) w L hL hx hz hp.1 hp.2.1 hw he
  change (∑ i,q i*L (z i))≤_ ∧
    (∑ i,∑ j,q i*q j*binEntropy (z i*z j))≤_ ∧
    (∑ i,p i*binEntropy (x i))≤(∑ i,q i*binEntropy (z i))+0.00045 at hrough
  have hU := hrough.2.1
  have hE : (∑ i,p i*binEntropy (x i))≤(∑ i,q i*E i)+ε := by
    have h' : (∑ i,q i*binEntropy (z i))≤∑ i,q i*E i := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hq0 i)
      rw [←h_eq_bin]
      exact actual_H i.isLt
    exact hrough.2.2.trans (add_le_add_right h' _)
  have hV : (∑ i,q i*V' i)≤C := by
    apply le_trans _ (hrough.1.trans hC)
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (actual_V i.isLt ha ha1 hroot) (hq0 i))
  have hη : η≤∑ i,q i*E i := by
    have heq : η=(0.295:ℝ)-ε := by norm_num [η,ε,FranklV22ShiftMeshReplay.floorE,FranklV22ShiftMeshReplay.eps]
    rw [heq]
    linarith only [hE,hfloor]
  have hm : m=(0.6112:ℝ) := by norm_num [m,FranklV22ShiftMeshReplay.s]
  have hq : q∈P := ⟨⟨hq0,hqMassMean.1.trans hp.2.1,hqMassMean.2.trans (hp.2.2.trans hm.symm)⟩,hη⟩
  have hlow := actual_mesh_lower hq
  apply hlow.trans_le
  have hrefl : sr=theta := by norm_num [sr,theta,FranklV22ShiftMeshReplay.theta,FranklV22ShiftMeshReplay.s]
  have hg : 0≤γ := by norm_num [γ,FranklV22ShiftMeshReplay.gamma,FranklV22ShiftMeshReplay.s]
  have ht₀ : 0≤1-theta := by rw [←hrefl]; exact sub_nonneg.mpr sr_unit.2
  unfold rawScore
  rw [hrefl,h_eq_bin]
  have hR : (R:ℝ)≤realR := actual_R
  have hh := add_le_add_left (mul_le_mul_of_nonneg_left hR hg) (-theta*(1+0.1)*0.0074)
  have hh' := mul_le_mul_of_nonneg_left
    (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ)≤1+0.1))
      (mul_le_mul_of_nonneg_left hV hg))
      (mul_le_mul_of_nonneg_left (show _≤ε+∑ i,q i*E i by simpa only [add_comm] using hE)
        (by linarith only [hg] : 0≤1+0.1+γ))) ht₀
  exact add_le_add hh hh'

end FranklV22ShiftLateScalar
#print axioms FranklV22ShiftLateScalar.actual_late_scalar_4
