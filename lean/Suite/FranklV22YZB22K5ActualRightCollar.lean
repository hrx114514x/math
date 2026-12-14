import Suite.FranklV22YZB22K5Endpoint
namespace FranklV22YZB22K5Endpoint
open Set FranklV22YZIntervals
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)
def P : QInterval := ⟨0.9999,1⟩
def Q : QInterval := ⟨0.700,0.800⟩
theorem cert : cover P 10 Q=true := by native_decide
theorem actual_K5_right_collar {p q : ℝ} (pI : p∈Icc (0.9999:ℝ) 1)
    (qI : q∈Icc (0.700:ℝ) 0.800) : GH5 q p<G sourceS q p := by
  have HP : Holds P p := ⟨by exact_mod_cast pI.1, by simpa [P] using pI.2⟩
  have HQ : Holds Q q := ⟨by exact_mod_cast qI.1, by exact_mod_cast qI.2⟩
  exact cover_sound 10 HP HQ pI qI cert
end FranklV22YZB22K5Endpoint
#print axioms FranklV22YZB22K5Endpoint.actual_K5_right_collar
