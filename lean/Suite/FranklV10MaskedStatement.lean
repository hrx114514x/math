import Suite.FranklV10MaskedWorldMaskEntropy
import Suite.FranklV10MaskedWorldLoss
import Suite.FranklV10MaskedWorldGain

namespace FranklV10MaskedStatement
open Finset Real FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedCoarsen
open FranklV10MaskedWorld FranklV10MaskedWorldHard FranklV10MaskedSiteTower
open FranklV10MaskedWorldLoss FranklV10MaskedWorldTerms FranklV10MaskedWorldExpect FranklV10MaskedWorldMaskEntropy
noncomputable section
variable {U V : Type*}
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

def freq (X : Words U) (k : ℕ) := ∑ u∈X.support.filter (fun u => X.bit u k=true),X.mass u
def fullEntropy (Y : Words V) (k : ℕ) := ∑ v∈Y.support,Y.mass v*bitEntropy (fullForecast Y.support Y.mass Y.bit k v)
def manuscriptG (X : Words U) (Y : Words V) (n : ℕ) :=
  ∑ k : Fin n,∑ a : History k,
    let m := fiberMass X.support X.mass (trace X.bit k) a
    let x := fiberMass (X.support.filter (fun u => X.bit u k=true)) X.mass (trace X.bit k) a/m
    m*(∑ v∈Y.support,Y.mass v*bitEntropy (x*fullForecast Y.support Y.mass Y.bit k v))
def manuscriptDelta (X : Words U) (Y : Words V) (n : ℕ) :=
  (∑ u∈X.support,X.mass u*maskEntropy X Y n u)-∑ k : Fin n,freq X k*fullEntropy Y k
def manuscriptB (X : Words U) (Y : Words V) (n : ℕ) (b : ℝ) :=
  ∑ k : Fin n,freq X k*(∑ v∈Y.support,Y.mass v*tailKL b (fullForecast Y.support Y.mass Y.bit k v))
def manuscriptA (X : Words U) (n : ℕ) (a : ℝ) :=
  ∑ k : Fin n,∑ u∈X.support,X.mass u*(let x := fullForecast X.support X.mass X.bit k u
    x*(if x<a then log 2 else 0))
def manuscriptA' (X : Words U) (n : ℕ) (a b : ℝ) :=
  ∑ k : Fin n,∑ u∈X.support,X.mass u*(let x := fullForecast X.support X.mass X.bit k u
    x*((log 2)*(b*max (a-x) 0/(1-b*x))))

/-- The exact finite-law Theorem 1 of the masked-prefix note, in both forms.
The two inputs may even have different distributions and alphabets.
The masked subset is represented by a concrete word padded with zeros
at the coordinates that are not selected. -/
theorem masked_prefix_theorem_one (X : Words U) (Y : Words V) (n : ℕ) {a b : ℝ}
    (ha : 0≤a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) :
    0≤manuscriptDelta X Y n ∧
    manuscriptG X Y n+maskC a b*max (manuscriptDelta X Y n-manuscriptB X Y n b-manuscriptA X n a) 0≤outEntropy X Y n ∧
    manuscriptG X Y n+maskC a b*max (manuscriptDelta X Y n-manuscriptB X Y n b-manuscriptA' X n a b) 0≤outEntropy X Y n := by
  have hG : base X Y n=manuscriptG X Y n := base_is_independent X Y n
  have hΔ : gain X Y n=manuscriptDelta X Y n := gain_is_entropy_gap X Y n
  have hB : tail X Y n b=manuscriptB X Y n b := tail_is_marginal X Y n b
  have hA : hardLoss X Y n a=manuscriptA X n a := hard_loss_is_marginal X Y n a
  have hA' : softLoss X Y n a b=manuscriptA' X n a b := soft_loss_is_marginal X Y n a b
  exact ⟨hΔ ▸ FranklV10MaskedWorldGain.gain_nonneg X Y n,
    by simpa only [hG,hΔ,hB,hA] using actual_masked_entropy_hard X Y n ha ha' hb hb',
    by simpa only [hG,hΔ,hB,hA'] using actual_masked_entropy_smooth X Y n ha ha' hb hb'⟩

end
end FranklV10MaskedStatement
#print axioms FranklV10MaskedStatement.masked_prefix_theorem_one
