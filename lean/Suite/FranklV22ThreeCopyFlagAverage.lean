import Suite.FranklV22ThreeCopyFlagCondition
import Suite.FranklV10ThreeCopySupport

namespace FranklV22ThreeCopyFlagAverage
open Real Finset FranklV10Coupling FranklV10ThreeCopySupport
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The exact weighted error bound used after averaging over flags.
The logarithmic price of conditioned patterns is controlled by the
entropy of the finite flag alphabet. -/
theorem flag_square_root_average (w : T→ℝ) (M : ℝ)
    (hw : ∀ t,0≤w t) (hwt : ∑ t,w t=1) (hM : 0≤M) :
    (∑ t,w t*sqrt (M*log (1/w t)))≤sqrt (M*log (Fintype.card T)) := by
  have h1 (t : T) : w t≤1 := by
    rw [←hwt]
    exact single_le_sum (fun j _ => hw j) (mem_univ t)
  have hlog (t : T) : 0≤log (1/w t) := by
    rcases eq_or_lt_of_le (hw t) with he|he
    · simp [←he]
    · exact log_nonneg ((one_le_div he).mpr (h1 t))
  let f := fun t => sqrt (w t)
  let g := fun t => sqrt (w t*(M*log (1/w t)))
  have hF (t : T) : (f t)^2=w t := sq_sqrt (hw t)
  have hG (t : T) : (g t)^2=w t*(M*log (1/w t)) :=
    sq_sqrt (mul_nonneg (hw t) (mul_nonneg hM (hlog t)))
  have he (t : T) : f t*g t=w t*sqrt (M*log (1/w t)) := by
    unfold f g
    rw [sqrt_mul (hw t),←mul_assoc,←pow_two,sq_sqrt (hw t)]
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset T) f g
  simp_rw [hF,hG,he,hwt,one_mul] at hcs
  have hb (t : T) : w t*(M*log (1/w t))=M*entropyTerm (w t) := by
    unfold entropyTerm
    rw [one_div,log_inv]
    ring
  simp_rw [hb,←mul_sum] at hcs
  have hh := entropy_le_log_card (univ : Finset T) w (fun t _ => hw t) hwt
  rw [card_univ] at hh
  exact le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left hh hM))

end
end FranklV22ThreeCopyFlagAverage
#print axioms FranklV22ThreeCopyFlagAverage.flag_square_root_average
