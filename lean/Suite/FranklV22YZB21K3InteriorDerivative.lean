import Suite.FranklV22YZB21K3Mean

namespace FranklV22YZB21K3Mean
open Real Set Filter
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZB21ActualTwoRateFormula (S2)
theorem actual_original_interior_mean_derivative {M Q : QInterval} (B : pass M Q=true)
    {u q : ℝ} (U : Holds M u) (Q' : Holds Q q)
    (I : u∈Ioo (0.6112:ℝ) 0.640) (QR : q∈Icc (0.629:ℝ) 0.800) (UQ : u<q) :
    ∃ d : ℝ,(5.90174328:ℝ)<d ∧ HasDerivAt (fun t=>S2 t q/t^2) d u := by
  unfold pass at B
  cases E : meanJet M Q with
  | none => simp [E] at B
  | some J =>
    have D : target<J.der.lo := by simpa [E] using B
    obtain ⟨d,H,F⟩ := all_mean_derivatives E U Q'
    have G : (target:ℝ)<d := ((Rat.cast_lt (K:=ℝ)).mpr D).trans_le H.1
    refine ⟨d,by simpa only [target,Rat.cast_ofScientific] using G,?_⟩
    apply F.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds I.1 I.2,Iio_mem_nhds UQ] with t T TQ
    exact (normE_exact ⟨T.1.le,T.2.le⟩ QR TQ.le).symm
end FranklV22YZB21K3Mean
#print axioms FranklV22YZB21K3Mean.actual_original_interior_mean_derivative
