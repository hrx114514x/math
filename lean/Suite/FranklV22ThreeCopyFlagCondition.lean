import Suite.FranklV22ThreeCopyDensityBound

namespace FranklV22ThreeCopyFlagCondition
open Real Finset FranklV22ThreeCopyTensorKL FranklV22ThreeCopyMaxRepair
open FranklV22ThreeCopyDensityBound
noncomputable section
variable {J A F : Type*} [Fintype J] [Fintype A] [Fintype F] [DecidableEq J] [DecidableEq A]

def eventMass (P : (J→A)→F→ℝ) (f : F) := ∑ x,P x f
def posterior (P : (J→A)→F→ℝ) (f : F) (x : J→A) := P x f/eventMass P f

/-- Actual conditioning, with original active-arm row law product q,
automatically supplies the density budget; no pointwise p/q premise. -/
theorem posterior_repair (P : (J→A)→F→ℝ) (q : A→ℝ) (f : F)
    (hp : ∀ x t,0≤P x t) (hq : ∀ a,0<q a) (hqt : ∑ a,q a=1)
    (hm : ∀ x,∑ t,P x t=∏ j,q (x j)) (hw : 0<eventMass P f) :
    (∑ j,loss (marginal (posterior P f) j) q)≤
      sqrt ((Fintype.card J:ℝ)*log (1/eventMass P f)/2) := by
  have hDom (x : J→A) : P x f≤∏ j,q (x j) := by
    rw [←hm]
    exact single_le_sum (fun t _ => hp x t) (mem_univ f)
  have htot : (∑ x : J→A,∏ j,q (x j))=1 := by
    rw [←Fintype.prod_sum]
    simp [hqt]
  have hw1 : eventMass P f≤1 :=
    (sum_le_sum (fun x _ => hDom x)).trans_eq htot
  have hPost : ∑ x,posterior P f x=1 := by
    unfold posterior
    rw [←sum_div]
    unfold eventMass
    exact div_self hw.ne'
  exact conditioned_rows_repair (posterior P f) q (eventMass P f) hw hw1 hq hqt
    (fun x => div_nonneg (hp x f) hw.le) hPost
    (fun x => div_le_div_of_nonneg_right (hDom x) hw.le)

end
end FranklV22ThreeCopyFlagCondition
#print axioms FranklV22ThreeCopyFlagCondition.posterior_repair
