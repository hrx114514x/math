import Suite.FranklV22ShiftAnalyticKappa
import Suite.FranklV22ShiftMeshCell
import Suite.FranklV22ShiftMeshTables
import Suite.FranklV22ShiftActualMinorant

namespace FranklV22ShiftAnalyticTableV
open Real Set FranklV10ShiftMesh FranklV22ShiftMeshTables FranklV22ShiftMeshCell
open FranklV22ShiftRatEntropy FranklV22ShiftJoinNumbers FranklV22ShiftAnalyticKappa
open FranklV22ShiftKernelJensen FranklV22ShiftKernelTail FranklV22ShiftKernelGlue FranklV22ShiftActualMinorant

def vCheck (i : ℕ) : Prop :=
  let y := mesh i*mesh i
  valid y ∧ V i≤FLo y ∧
  ((0.4≤y ∧ FHi y<0.38) ∨ (V i+0.38≤0 ∨ (V i+0.38)^2≤4*0.38*FLo y))

instance (i : ℕ) : Decidable (vCheck i) := by unfold vCheck; infer_instance

theorem V_checked : (List.range 69).all (fun i => decide (vCheck i))=true := by native_decide

theorem actual_V {i : ℕ} (hi : i<69) {a : ℝ} (ha : 0<a) (ha1 : a<1)
    (hroot : kfun kappa (a*a)=0.38) :
    (V i:ℝ)≤minorant kappa (sqrt 0.38) a (z i) := by
  have hcheck := of_decide_eq_true (List.all_eq_true.mp V_checked i (List.mem_range.mpr hi))
  change valid (mesh i*mesh i) ∧ V i≤FLo (mesh i*mesh i) ∧ _ at hcheck
  have hz : 0≤z i ∧ z i≤1 := cell_bound i (by omega)
  have hq : 0≤mesh i*mesh i := mul_self_nonneg _
  have hf := bounded_F (mesh i*mesh i) hq hcheck.1
  have hFlo : (V i:ℝ)≤(FLo (mesh i*mesh i):ℝ) := Rat.cast_le.mpr hcheck.2.1
  have hU : (V i:ℝ)≤kfun kappa (z i*z i) := by
    simpa only [z,Rat.cast_mul] using hFlo.trans hf.1
  unfold minorant
  split_ifs with hza
  · have hp : 0≤kfun kappa (z i*z i) := by
      have hA : a*a≤1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1.le)]
      refine K_nonneg_before (mul_pos ha ha) hA (mul_nonneg hz.1 hz.1) ?_ ?_
      · nlinarith [mul_nonneg (sub_nonneg.mpr hza) (add_nonneg hz.1 ha.le)]
      · rw [hroot]; norm_num
    have hT : (sqrt (0.38:ℝ))^2=0.38 := sq_sqrt (by norm_num)
    have hR : 0≤2*sqrt (0.38:ℝ)*sqrt (kfun kappa (z i*z i)) := by positivity
    have hDesired : (V i:ℝ)+0.38≤2*sqrt (0.38:ℝ)*sqrt (kfun kappa (z i*z i)) := by
      rcases hcheck.2.2 with ⟨hZ,hF⟩ | (hNeg | hSq)
      · exfalso
        have hZ' : (0.4:ℝ)≤z i*z i := by
          have he : (((0.4:ℚ):ℝ))≤((mesh i*mesh i:ℚ):ℝ) := Rat.cast_le.mpr hZ
          simpa only [z,Rat.cast_mul,Rat.cast_ofScientific] using he
        have hF' : (FHi (mesh i*mesh i):ℝ)<0.38 := by
          have hh : (FHi (mesh i*mesh i):ℝ)<((0.38:ℚ):ℝ) := Rat.cast_lt.mpr hF
          simpa only [Rat.cast_ofScientific] using hh
        have hanti := K_antitone_after (by norm_num : (0:ℝ)<0.4) (by norm_num : (0.4:ℝ)<1)
          (show K' kappa 0.4≤0 from join_slope_negative.le)
        have hza' : z i*z i≤a*a := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hza) (add_nonneg hz.1 ha.le)]
        have ha' : a*a≤1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1.le)]
        have hh := hanti ⟨hZ',hza'.trans ha'⟩ ⟨hZ'.trans hza',ha'⟩ hza'
        rw [hroot] at hh
        have hh' : kfun kappa (z i*z i)<0.38 := by
          simpa only [z,Rat.cast_mul] using hf.2.trans_lt hF'
        exact not_lt_of_ge hh hh'
      · have hh : (((V i+0.38):ℚ):ℝ)≤((0:ℚ):ℝ) := Rat.cast_le.mpr hNeg
        push_cast at hh
        exact hh.trans hR
      · by_cases hNeg : (V i:ℝ)+0.38≤0
        · exact hNeg.trans hR
        have hsq : ((V i:ℝ)+0.38)^2≤4*0.38*(FLo (mesh i*mesh i):ℝ) := by
          have hh : (((V i+0.38)^2:ℚ):ℝ)≤((4*0.38*FLo (mesh i*mesh i):ℚ):ℝ) := Rat.cast_le.mpr hSq
          push_cast at hh
          exact hh
        have hh : ((V i:ℝ)+0.38)^2≤4*0.38*kfun kappa (z i*z i) := by
          have hh := mul_le_mul_of_nonneg_left hf.1 (by norm_num : (0:ℝ)≤4*0.38)
          rw [Rat.cast_mul] at hh
          exact hsq.trans hh
        apply le_of_pow_le_pow_left₀ (n:=2) (by decide) hR
        calc
          _ ≤ 4*0.38*kfun kappa (z i*z i) := hh
          _ = _ := by rw [mul_pow,mul_pow,hT,sq_sqrt hp]; ring
    linarith only [hDesired,hT]
  · exact hU

end FranklV22ShiftAnalyticTableV
#print axioms FranklV22ShiftAnalyticTableV.actual_V
