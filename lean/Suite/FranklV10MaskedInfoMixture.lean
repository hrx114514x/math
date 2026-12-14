import Suite.FranklV10MaskedInfoChain
import Suite.FranklV10MaskedTraceProduct

namespace FranklV10MaskedInfoMixture
open Finset Real FranklV10Coupling FranklV10MaskedConcreteChain FranklV10MaskedConcreteTotal
open FranklV10MaskedInformation FranklV10MaskedCoarsen FranklV10MaskedCoarsenTower FranklV10MaskedJointChain
open FranklV10MaskedInfoChain FranklV10MaskedProduct FranklV10MaskedTraceProduct FranklV10MaskedActual
noncomputable section
variable {U V A : Type*} [Fintype A] [DecidableEq A]
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

theorem entropy_mass_mul (s t : ℝ) : entropyTerm (s*t)=entropyTerm s*t+s*entropyTerm t := by
  by_cases hs : s=0
  · simp [hs,entropyTerm]
  by_cases ht : t=0
  · simp [ht,entropyTerm]
  unfold entropyTerm
  rw [log_mul hs ht]
  ring

theorem trace_apply_constant {W : Type*} (bit : A→W→ℕ→Bool) (f : U→A)
    (n : ℕ) (w : U×W) :
    trace (fun uv => bit (f uv.1) uv.2) n w=trace (bit (f w.1)) n w.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (trace (fun uv => bit (f uv.1) uv.2) n w,bit (f w.1) w.2 n)=
      (trace (bit (f w.1)) n w.2,bit (f w.1) w.2 n)
    rw [ih]

/-- Under an independent product, if the output law depends on the first
sample only through a finite observation, the joint entropy is exactly
the first observation's entropy plus the expected entropy of those
actual output words. -/
theorem joint_product_output_mixture (S : Finset U) (T : Finset V) (p : U→ℝ) (q : V→ℝ)
    (f : U→A) (bit : A→V→ℕ→Bool) (n : ℕ) (hq : ∑ v∈T,q v=1) :
    jointPrefix (S×ˢT) (fun uv => p uv.1*q uv.2) (fun uv => f uv.1)
      (fun uv => bit (f uv.1) uv.2) n =
      obsEntropy S p f+(∑ a : A,fiberMass S p f a*prefixEntropy T q (bit a) n) := by
  unfold jointPrefix obsEntropy
  rw [Fintype.sum_prod_type,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have he (h : History n) :
      fiberMass (S×ˢT) (fun uv => p uv.1*q uv.2)
        (fun uv => (f uv.1,trace (fun vw => bit (f vw.1) vw.2) n uv)) (a,h) =
        fiberMass S p f a*fiberMass T q (trace (bit a) n) h := by
    simp only [fiber_as_event]
    have hh (uv : U×V) :
        (f uv.1,trace (fun vw => bit (f vw.1) vw.2) n uv)=(a,h) ↔
          (f uv.1=a ∧ trace (bit a) n uv.2=h) := by
      rw [Prod.mk.injEq,trace_apply_constant]
      constructor
      · rintro ⟨ha,hz⟩
        exact ⟨ha,by simpa only [ha] using hz⟩
      · rintro ⟨ha,hz⟩
        exact ⟨ha,by simpa only [ha] using hz⟩
    rw [eventMass_congr _ _ _ _ (fun uv _ => hh uv),product_cells S T p q (fun u => f u=a)
      (fun v => trace (bit a) n v=h)]
  have hsum : (∑ h : History n,fiberMass T q (trace (bit a) n) h)=1 := by
    rw [← hq]
    exact sum_fiberwise_of_maps_to
      (show T.toSet.MapsTo (trace (bit a) n) (univ : Finset (History n)) by intro _ _; simp) q
  simp_rw [he,entropy_mass_mul,sum_add_distrib,← mul_sum,hsum,mul_one]
  change entropyTerm (fiberMass S p f a)+
    fiberMass S p f a*obsEntropy T q (trace (bit a) n)=_
  rw [observation_trace_entropy]

end
end FranklV10MaskedInfoMixture
#print axioms FranklV10MaskedInfoMixture.joint_product_output_mixture
