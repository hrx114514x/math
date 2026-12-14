import Suite.FranklS31FiniteLawFromInputPairs

namespace FranklS31RowSixRestrictedSupportLaw
open Set Finset
open scoped BigOperators
open FranklS31TailNumerics (xCut)
open FranklS31ActualCompactEndpointAssembly (loss debit)
open FranklS31ActualFittedLawPaidClosure (unpricedOriginal fl fh)
open FranklS31FiniteLawFromInputPairs (actual_row_six_finite_law_on_certified_pairs)
open FranklS31SevenSingleton
open FranklS31TightRowOne (m)
open FranklS31ActualTileReduction (feature)
open FranklS31ActualSmallTail (constR)
open FranklV22ShiftExtremeSupport (meanSimplex)
open FranklV22YZEarlyTangent (A0)
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- All input laws whose rates lie in this union are closed, with no
explicit rechecking of their constituent pairs. Arbitrarily many labels
are allowed on both sides of the fitted rate. -/
theorem original_row_six_law_on_four_rate_pieces
    (x p : I→ℝ) (q : ℝ) (Q : q∈Icc (0.85248:ℝ) 0.8556)
    (X : ∀ i,x i∈Ioc (0:ℝ) 1)
    (P : p∈meanSimplex (fun i=>A0 (x i)) (A0 q))
    (FLo : fl (5:Fin 7)≤feature x p) (FHi : feature x p≤fh (5:Fin 7))
    (Phys : constR m*(∑ i,p i/x i)≤1)
    (regions : ∀ i,x i≤(xCut (5:Fin 7):ℝ) ∨ x i∈Icc (0.522:ℝ) 0.580 ∨
      x i∈Icc (0.9768:ℝ) 0.983 ∨ x i=1) :
    -loss (5:Fin 7)≤unpricedOriginal (5:Fin 7) x p q-debit (5:Fin 7) := by
  refine actual_row_six_finite_law_on_certified_pairs x p q Q X P FLo FHi Phys ?_
  intro i k _ fit
  rcases regions i with tail|bottom|top|edge
  · exact Or.inl tail
  · rcases regions k with tailk|bottomk|topk|edgek
    · have CUT : ((xCut (5:Fin 7):ℚ):ℝ)<0.85248 := by norm_num [xCut,stripe]
      exact False.elim ((not_lt_of_ge (Q.1.trans fit.2)) (tailk.trans_lt CUT))
    · exact False.elim (by linarith only [Q.1,fit.2,bottomk.2])
    · exact Or.inr (Or.inr ⟨bottom,topk⟩)
    · exact Or.inr (Or.inl edgek)
  · exact False.elim (by linarith only [top.1,fit.1,Q.2])
  · exact False.elim (by linarith only [edge,fit.1,Q.2])

end FranklS31RowSixRestrictedSupportLaw
#print axioms FranklS31RowSixRestrictedSupportLaw.original_row_six_law_on_four_rate_pieces
