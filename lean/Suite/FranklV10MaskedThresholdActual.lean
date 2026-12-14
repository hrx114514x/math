import Suite.FranklV10MaskedThresholdProcess
import Suite.FranklV10MaskedConcreteTotal
import Suite.FranklV10MaskedCoarsenTower

namespace FranklV10MaskedThresholdActual
open Finset FranklV10MaskedConcreteChain FranklV10MaskedThresholdProcess
open FranklV10MaskedConcreteTotal FranklV10MaskedCoarsenTower
noncomputable section
variable {W : Type*}

def nextForecast (S : Finset W) (p : W→ℝ) (bit : W→ℕ→Bool)
    (k : ℕ) (u : History k) :=
  appendedMass S p bit k u true/prefixMass S p bit k u

theorem real_sampler_reproduces_word (S : Finset W) (p : W→ℝ) (bit : W→ℕ→Bool)
    (hn : ∀ w∈S,0≤p w) (hp : ∑ w∈S,p w=1) (k : ℕ) (u : History k) :
    sampleLeft (nextForecast S p bit) k u=prefixMass S p bit k u := by
  induction k with
  | zero =>
    change Unit at u
    cases u
    unfold sampleLeft prefixMass FranklV10MaskedProduct.eventMass
    simpa only [trace,if_pos rfl] using hp.symm
  | succ k ih =>
    change sampleLeft (nextForecast S p bit) k u.1*
      bernoulliMass (nextForecast S p bit k u.1) u.2=prefixMass S p bit (k+1) (u.1,u.2)
    rw [ih,next_prefix_mass]
    let A := appendedMass S p bit k u.1 true
    let F := appendedMass S p bit k u.1 false
    let M := prefixMass S p bit k u.1
    have hM : M=A+F := prefix_mass_split S p bit k u.1
    change M*bernoulliMass (A/M) u.2=_
    have hA := appended_mass_nonneg S p bit hn k u.1 true
    have hF := appended_mass_nonneg S p bit hn k u.1 false
    change 0≤A at hA
    change 0≤F at hF
    cases hbit : u.2
    · change M*(1-A/M)=F
      by_cases h : M=0
      · have hf : F=0 := le_antisymm (by linarith only [h,hM,hA]) hF
        simp [h,hf]
      · field_simp
        rw [hM]
        ring
    · change M*(A/M)=A
      by_cases h : M=0
      · have ha : A=0 := le_antisymm (by linarith only [h,hM,hF]) hA
        simp [h,ha]
      · field_simp

/-- The adaptive shared-threshold process has the original prefix law
in its left marginal and a product law in its right marginal. -/
theorem actual_joint_threshold_laws (S : Finset W) (p : W→ℝ) (bit : W→ℕ→Bool)
    (hn : ∀ w∈S,0≤p w) (hp : ∑ w∈S,p w=1) (b : ℕ→ℝ) (k : ℕ) :
    (∀ u : History k, (∑ v : History k,samplePair (nextForecast S p bit) b k u v)=prefixMass S p bit k u) ∧
    (∀ v : History k, (∑ u : History k,samplePair (nextForecast S p bit) b k u v)=sampleRight b k v) :=
  ⟨fun u => (sample_left_law (nextForecast S p bit) b k u).trans (real_sampler_reproduces_word S p bit hn hp k u),
   sample_right_law (nextForecast S p bit) b k⟩

end
end FranklV10MaskedThresholdActual
#print axioms FranklV10MaskedThresholdActual.actual_joint_threshold_laws
