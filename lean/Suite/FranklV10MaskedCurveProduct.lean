import Suite.FranklV10MaskedCurveOptimizer
import Suite.FranklV10MaskedInfoTheorem
import Suite.FranklV10MaskedTraceProduct

namespace FranklV10MaskedCurveProduct
open Finset Set FranklV10Coupling FranklV10MaskedCoarsen FranklV10MaskedCoarsenTower
open FranklV10MaskedProduct FranklV10MaskedTraceProduct FranklV10MaskedConcreteChain
open FranklV10MaskedInformation FranklV10MaskedInfoTheorem FranklV10MaskedCurveOptimizer FranklV10MaskedWorld
noncomputable section
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

def interWord {n : ℕ} (u v : Binary n) : Binary n := fun i => u i && v i

def InterClosed {n : ℕ} (G : Finset (Binary n)) : Prop := ∀ u∈G,∀ v∈G,interWord u v∈G

def interLaw {n : ℕ} (p q : Binary n→ℝ) : Binary n→ℝ :=
  fiberMass (Finset.univ ×ˢ Finset.univ) (fun uv => p uv.1*q uv.2) (fun uv => interWord uv.1 uv.2)

theorem inter_law_normalized {n : ℕ} (p q : Binary n→ℝ)
    (hp : ∑ w,p w=1) (hq : ∑ w,q w=1) : (∑ w,interLaw p q w)=1 := by
  have h := FranklV10MaskedSite.product_normalized Finset.univ Finset.univ p q hp hq
  rw [← h]
  exact sum_fiberwise_of_maps_to
    (show (Finset.univ ×ˢ Finset.univ : Finset (Binary n×Binary n)).toSet.MapsTo
      (fun uv => interWord uv.1 uv.2) (Finset.univ : Finset (Binary n)) by intro _ _; simp) (fun uv => p uv.1*q uv.2)

theorem inter_law_rate {n : ℕ} (p q : Binary n→ℝ) (i : Fin n) :
    (∑ w∈Finset.univ.filter (fun w : Binary n => w i=true),interLaw p q w) =
      (∑ w∈Finset.univ.filter (fun w : Binary n => w i=true),p w)*
      (∑ w∈Finset.univ.filter (fun w : Binary n => w i=true),q w) := by
  unfold interLaw
  rw [← fiber_coarsen (Finset.univ ×ˢ Finset.univ) (fun uv => p uv.1*q uv.2)
    (fun uv => interWord uv.1 uv.2) (fun w => w i) true]
  let P := fun uv : Binary n×Binary n => p uv.1*q uv.2
  change fiberMass (Finset.univ ×ˢ Finset.univ) P (fun uv => uv.1 i && uv.2 i) true = _
  rw [fiber_as_event]
  have he : eventMass (Finset.univ ×ˢ Finset.univ) P (fun w => (w.1 i && w.2 i)=true)=
      eventMass (Finset.univ ×ˢ Finset.univ) P (fun w => w.1 i=true ∧ w.2 i=true) :=
    FranklV10MaskedActual.eventMass_congr _ _ _ _ (fun _ _ => Iff.of_eq (Bool.and_eq_true _ _))
  rw [he,product_cells Finset.univ Finset.univ p q (fun w => w i=true) (fun w => w i=true)]
  simp only [eventMass,sum_filter]

/-- On an intersection-closed family, the independent product law
pushed forward by intersection is feasible at the product marginal. -/
theorem inter_law_feasible {n : ℕ} {G : Finset (Binary n)} (hG : InterClosed G)
    {p q : Binary n→ℝ} {s t : ℝ} (hp : p∈curveDomain G s) (hq : q∈curveDomain G t) :
    interLaw p q∈curveDomain G (s*t) := by
  have hsum := inter_law_normalized p q hp.2.1 hq.2.1
  have hn (w : Binary n) : 0 ≤ interLaw p q w :=
    mass_nonneg _ _ _ _ (fun uv _ => mul_nonneg (hp.1 uv.1).1 (hq.1 uv.2).1)
  refine ⟨fun w => ⟨hn w,?_⟩,hsum,?_,?_⟩
  · rw [← hsum]
    exact single_le_sum (fun v _ => hn v) (mem_univ w)
  · intro i
    rw [inter_law_rate, hp.2.2.1 i,hq.2.2.1 i]
  · intro w hw
    unfold interLaw fiberMass
    apply sum_eq_zero
    intro uv hu
    have h := (mem_filter.mp hu).2
    by_cases hpG : uv.1∈G
    · have hqG : uv.2∉G := fun hv => hw (h ▸ hG uv.1 hpG uv.2 hv)
      rw [hq.2.2.2 uv.2 hqG,mul_zero]
    · rw [hp.2.2.2 uv.1 hpG,zero_mul]

/-- Actual entropy is preserved under computing a finite observable
first and then its Boolean encoding. -/
theorem entropy_pushforward {W A : Type*} [Fintype A] [DecidableEq A]
    (S : Finset W) (p : W→ℝ) (f : W→A) (bit : A→ℕ→Bool) (n : ℕ) :
    prefixEntropy Finset.univ (fiberMass S p f) bit n=prefixEntropy S p (fun w => bit (f w)) n := by
  unfold prefixEntropy
  apply sum_congr rfl
  intro a _
  congr 1
  rw [←fiber_prefix,←fiber_prefix]
  have he : trace (fun w => bit (f w)) n=(trace bit n) ∘ f := funext (fun w => trace_pullback f bit n w)
  rw [he,fiber_coarsen]
  rfl

/-- Identifies the product output entropy with the curve's objective
of its genuinely feasible pushforward law. -/
theorem interLaw_objective {n : ℕ} (p q : Binary n→ℝ) (X Y : Words (Binary n))
    (hX : X.support=Finset.univ ∧ X.mass=p ∧ X.bit=binaryBit)
    (hY : Y.support=Finset.univ ∧ Y.mass=q ∧ Y.bit=binaryBit) :
    curveObjective (interLaw p q)=outEntropy X Y n := by
  unfold curveObjective interLaw outEntropy
  rw [hX.1,hX.2.1,hX.2.2,hY.1,hY.2.1,hY.2.2,entropy_pushforward]
  apply FranklV10MaskedInfoConditional.prefix_entropy_congr
  intro uv k hk
  simp [binaryBit,hk,interWord]

end
end FranklV10MaskedCurveProduct
#print axioms FranklV10MaskedCurveProduct.inter_law_feasible
#print axioms FranklV10MaskedCurveProduct.interLaw_objective
