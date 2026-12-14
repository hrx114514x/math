import Suite.FranklV22YZB21K3PaidHigh
import Suite.FranklV22YZB21K3TileHighLow
import Suite.FranklV22YZB21K3TileUpperMid
import Suite.FranklV22YZB21K3TileMid
import Suite.FranklV22YZB21K3TileLow
namespace FranklV22YZB21K3Full
open Set
open FranklV22YZB21K3Compact
open FranklV22YZB21ActualTwoRateFormula (S2)
open FranklV22YZEarlyRawTransfer (sourceS)
theorem original_full_paid {m q : ℝ}
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    0<paidNumerator m q := by
  by_cases L : q≤0.685
  · exact FranklV22YZB21K3TileLow.actual M ⟨Q.1,L⟩ MQ
  by_cases C : q≤0.745
  · exact FranklV22YZB21K3TileMid.actual M ⟨(lt_of_not_ge L).le,C⟩ MQ
  by_cases U : q≤0.7875
  · exact FranklV22YZB21K3TileUpperMid.actual M ⟨(lt_of_not_ge C).le,U⟩ MQ
  by_cases A : m≤0.633
  · exact FranklV22YZB21K3TileHighLow.actual ⟨M.1,A⟩ ⟨(lt_of_not_ge U).le,Q.2⟩ MQ
  · apply (paidNumerator_positive_iff (by linarith [M.1]) (by linarith [Q.1])).mpr
    exact (FranklV22YZB21K3PaidHigh.original_K3_high_fit_paid
      ⟨(lt_of_not_ge A).le,M.2⟩ ⟨(lt_of_not_ge U).le,Q.2⟩).1

theorem original_full_K3_closed_slope {m q : ℝ}
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    (5.90174328:ℝ)<compactSlope m q ∧
      HasDerivWithinAt (fun u=>S2 u q/u^2) (compactSlope m q)
        (Icc (0.6112:ℝ) 0.640 ∩ Iic q) m :=
  ⟨(paidNumerator_positive_iff (by linarith [M.1]) (by linarith [Q.1])).mp
      (original_full_paid M Q MQ),
    actual_original_K3_compact_slope_closed M Q MQ⟩

theorem original_full_K3_mean_transfer {m q : ℝ}
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    S2 sourceS q/sourceS^2+5.90174328*(m-sourceS)≤S2 m q/m^2 := by
  apply original_K3_from_actual_paid_slice M Q MQ
  intro u U
  have S : sourceS=(0.6112:ℝ) := by norm_num [sourceS]
  exact original_full_paid ⟨by linarith only [U.1,S],U.2.le.trans M.2⟩ Q (U.2.le.trans MQ)
end FranklV22YZB21K3Full
#print axioms FranklV22YZB21K3Full.original_full_K3_closed_slope
#print axioms FranklV22YZB21K3Full.original_full_K3_mean_transfer
