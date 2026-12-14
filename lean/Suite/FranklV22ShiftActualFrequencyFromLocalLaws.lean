import Suite.FranklV10ShiftFrequencyWitness
import Suite.FranklV10ShiftCrossEntropy
import Suite.FranklV10ShiftAssembly

namespace FranklV22ShiftActualFrequencyFromLocalLaws
open Finset Real
open FranklV10ShiftAssembly FranklV10ShiftCrossEntropy FranklV10ShiftTensor
open FranklV10ShiftRows FranklV10ShiftRegularization FranklV10ShiftFrequencyWitness
open FranklV10ShiftMarkedRows FranklV10ShiftMarkerSupport FranklV10ShiftSmoothRates FranklV10ShiftSmoothedLaw
noncomputable section
set_option maxHeartbeats 3300000
universe u

/-- An actual supported output experiment on the same event space as
the original reference, not just an abstract number assigned to it. -/
structure ActualOutputLaw {A : Type u} (S : Finset A) where
  weight : A→ℝ
  nonnegative : ∀ x∈S,0≤weight x
  mass : (∑ x∈S,weight x)=1

def sourceSurplus {A : Type u} [Fintype A] {S : Finset A}
    (p : A→ℝ) (P : ActualOutputLaw S) : ℝ :=
  (∑ x∈S,-(P.weight x*log (p x)))-categoricalEntropy p

/-- Literal interface for the four experiment laws and their two
local lower comparisons. The bounds here are provided assumptions
on the source experiments; they are not asserted by this structure. -/
structure LiteralShiftLocalEvidence {A : Type u} [Fintype A] (S : Finset A) (p : A→ℝ) where
  retainedCount : ℝ
  secondCount : ℝ
  finalCount : ℝ
  retainedEntropy : ℝ
  firstEntropy : ℝ
  secondEntropy : ℝ
  finalEntropy : ℝ
  z : ActualOutputLaw S
  w : ActualOutputLaw S
  t₂ : ActualOutputLaw S
  t₃ : ActualOutputLaw S
  retainedNonnegative : 0≤retainedEntropy
  firstNonnegative : 0≤firstEntropy
  secondNonnegative : 0≤secondEntropy
  finalNonnegative : 0≤finalEntropy
  entropySum : categoricalEntropy p=retainedEntropy+firstEntropy+secondEntropy+finalEntropy
  retainedCap : retainedEntropy≤0.669*retainedCount
  secondCap : secondEntropy≤0.295*secondCount
  finalCap : finalEntropy≤0.350*finalCount
  base : 0.0000364*retainedCount+0.0000040593*secondCount+0.00001237*finalCount≤
    B*sourceSurplus p z + L*sourceSurplus p w + 0.03*sourceSurplus p t₂ + 0.97*sourceSurplus p t₃
  extra : -0.0039*retainedCount+0.022*firstEntropy+0.00695*secondEntropy+0.0065*finalEntropy≤
    (1+0.1)*sourceSurplus p z + γ*sourceSurplus p w

/-- The upper comparison is proved about the actual supported laws,
not added to the hypotheses of the local estimate interface. -/
theorem actual_reference_surprisal_cap_yields_shift
    {A : Type u} [Fintype A] (S : Finset A) (p : A→ℝ)
    (h : LiteralShiftLocalEvidence S p) (D : ℝ) (hD : ∀ x∈S,-log (p x)≤D) :
    (1+g)*categoricalEntropy p≤D := by
  have cap (e : ActualOutputLaw S) : sourceSurplus p e≤D-categoricalEntropy p :=
    sub_le_sub_right (finite_cross_entropy_cap S e.weight p e.nonnegative e.mass hD) _
  have bound := four_surplus_consequence h.retainedCount h.retainedEntropy h.firstEntropy
    h.secondEntropy h.finalEntropy h.secondCount h.finalCount (sourceSurplus p h.z)
    (sourceSurplus p h.w) (sourceSurplus p h.t₂) (sourceSurplus p h.t₃)
    h.retainedNonnegative h.firstNonnegative h.secondNonnegative h.finalNonnegative
    h.retainedCap h.secondCap h.finalCap h.base h.extra
  have hmax := max_le (max_le (cap h.z) (cap h.w)) (max_le (cap h.t₂) (cap h.t₃))
  rw [←h.entropySum] at bound
  linarith only [bound.trans hmax]

/-- The precise remaining local comparison input for SHIFT marked
laws. All maxima, caps, entropy regularization and dilution are
verified below rather than required in this input. -/
def ActualShiftLocalSource (I : Type u) [Fintype I] [DecidableEq I] : Prop :=
  ∀ (k : ℕ) (S : Finset (Fin k→I→Bool×Bool)) (p : (Fin k→I→Bool×Bool)→ℝ),
    (∀ x∈S,∀ y∈S,orMarked x y∈S) →
    (∀ x,x∈S→0<p x) → (∀ x,x∉S→p x=0) →
    (∑ x,p x=1) →
    (∀ r i,rate p (fun x=>(x r i).1)=0.3888 ∧ rate p (fun x=>(x r i).2)=0.3888) →
    Nonempty (LiteralShiftLocalEvidence S p)

theorem local_laws_supply_equal_frequency_estimate
    {I : Type u} [Fintype I] [DecidableEq I]
    (h : ActualShiftLocalSource I) :
    EqualFrequencyEstimate I 0.3888 g := by
  intro k S p D closed hpos hoff hmass hfreq hcap
  obtain ⟨evidence⟩ := h k S p closed hpos hoff hmass hfreq
  exact actual_reference_surprisal_cap_yields_shift S p evidence D hcap

theorem original_shift_weighted_entropy_from_actual_local_laws
    {I : Type u} [Fintype I] [DecidableEq I] (F : Finset (Word I)) (p : Word I→ℝ)
    (h : ActualShiftLocalSource I)
    (hF : ∀ ⦃x y : Word I⦄,x∈F→y∈F→(fun i=>x i || y i)∈F)
    (hN : F.Nonempty) (hp : ∀ x,0≤p x) (hP : ∑ x,p x=1)
    (hS : ∀ x,x∉F→p x=0) (hcap : ∀ i,rate p (fun x=>x i)≤0.3888) :
    (1+g)*categoricalEntropy p≤log (F.card:ℝ) :=
  weighted_regularization F p 0.3888 g hF hN hp hP hS hcap
    (by norm_num) (by norm_num) (by norm_num [g]) (local_laws_supply_equal_frequency_estimate h)

theorem original_shift_frequency_from_actual_local_laws
    {I : Type u} [Fintype I] [DecidableEq I] (F : Finset (Word I))
    (h : ∀ (J : Type u) [Fintype J] [DecidableEq J], ActualShiftLocalSource J)
    (hF : ∀ ⦃x y : Word I⦄,x∈F→y∈F→(fun i=>x i || y i)∈F)
    (hPoint : ∃ x∈F,∃ i,x i=true) :
    ∃ i : I,0.388801100304≤((F.filter (fun x=>x i=true)).card:ℝ)/F.card := by
  exact shifted_frequency_witness F hF hPoint
    (fun J _ _=>local_laws_supply_equal_frequency_estimate (h J))

end
end FranklV22ShiftActualFrequencyFromLocalLaws

#print axioms FranklV22ShiftActualFrequencyFromLocalLaws.actual_reference_surprisal_cap_yields_shift
#print axioms FranklV22ShiftActualFrequencyFromLocalLaws.original_shift_weighted_entropy_from_actual_local_laws
#print axioms FranklV22ShiftActualFrequencyFromLocalLaws.original_shift_frequency_from_actual_local_laws

