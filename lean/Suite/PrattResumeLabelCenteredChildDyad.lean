import Suite.PrattResumeLabelCenteredInteriorFinal
import Suite.PrattResumeLabelBoundarySquareSplit
import Suite.PrattResumeLabelOffdiagBoundaryPower
import Suite.PrattResumeLabelOffdiagBoundaryWindowSum
import Suite.PrattResumeLabelBoundaryDiagonalWindowSum
import Suite.PrattResumeLabelCenteredForcing
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- The source's complete actual child-square dyad estimate; no arithmetic
on probability models is assumed here. The only external input is H. -/
theorem pratt_labels_centered_child_dyad (H : PrattLabelsExternalH)
    (a B β d ν δ : ℝ) (ha : 0<a) (ha' : a<1/2) (hB : 0≤B)
    (hβ : 0≤β) (hβ' : β<1) (hd : 0<d) (hν : 0<ν) (hδ : 0<δ)
    (hGap : 1-a-β/2<d) (hGap' : (1-β)/2<d) :
    ∀ᶠ X : ℕ in atTop,let U := Real.log (X:ℝ)
      ∀ (g : ℕ→ℝ) (c u : ℝ), (∀ q,q.Prime→|g q|≤1)→|c|≤8→U≤u →
        Tendsto (prattLabelRenewalProfile (labelCost g)) atTop (𝓝 c) →
        (∀ t,0≤t→prattLabelCenteredActualMoment g c t≤B*(1+t)^(1-β)) →
        let Y := prattLabelCentered g c
        (∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,(∑ q∈children p,Y q)^2)≤
          (X:ℝ)/U*prattLabelPrimeChildModel (prattLabelInteriorNatCut X) (fun q=>Y q^2)+
          ν*(X:ℝ)*(prattLabelMomentEnvelope (prattLabelCenteredActualMoment g c) d u*(1+U)^d)+
          δ*(X:ℝ)*U^d := by
  have hI := pratt_labels_centered_interior_dyad H a B β d (δ/3) ha ha' hB hβ hβ' hd
    (by positivity) hGap
  obtain ⟨K,hK,HK⟩:=pratt_label_actual_offdiag_boundary_power B β hB hβ hβ'
  obtain ⟨T,hT,HT⟩:=pratt_label_actual_boundary_diagonal d ν (δ/3) hd hν (by positivity)
  have hO := pratt_label_absorb_real_power ((1-β)/2) d K (δ/3) hGap' hK.le (by positivity)
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hI,HK,hLog.eventually hO,hLog.eventually (eventually_ge_atTop T),
    eventually_ge_atTop (1:ℕ)] with X hI hOff hO hU hX
  dsimp only
  intro g c u hg hc hu hCv hM
  let U := Real.log (X:ℝ)
  let Y := prattLabelCentered g c
  let P := (Finset.Icc (X+1) (2*X)).filter Nat.Prime
  let I (p : ℕ) := ∑ z∈((children p×ˢchildren p).filter
    (fun z=>prattLabelPairDivisor z.1 z.2∈prattLabelSourceCutoff X)),Y z.1*Y z.2
  let D (p : ℕ) := ∑ q∈(children p).filter (fun q=>q∉prattLabelSourceCutoff X),Y q^2
  let L (p : ℕ) := ∑ z∈((children p×ˢchildren p).filter
    (fun z=>z.1<z.2 ∧ z.1*z.2∉prattLabelSourceCutoff X)),2*|Y z.1*Y z.2|
  have hNat : 0<X := by omega
  have hi := hI g c hg hc hCv hM
  change (∑ p∈P,I p)≤_ at hi
  have hOff' := hOff g c hg hc hM
  change (∑ z∈prattLabelOffdiagBoundaryTriples X,(fun w : ℕ×ℕ=>2*|Y w.1*Y w.2|) z.2)≤_ at hOff'
  rw [pratt_label_offdiag_boundary_window_sum X (fun w : ℕ×ℕ=>2*|Y w.1*Y w.2|)] at hOff'
  change (∑ p∈P,L p)≤_ at hOff'
  have hh : K*(X:ℝ)*U^((1-β)/2)≤(δ/3)*(X:ℝ)*U^d := by
    change K*U^((1-β)/2)≤(δ/3)*U^d at hO
    calc
      _ = (X:ℝ)*(K*U^((1-β)/2)) := by ring
      _ ≤ (X:ℝ)*((δ/3)*U^d) := mul_le_mul_of_nonneg_left hO (Nat.cast_nonneg _)
      _ = _ := by ring
  have hD := HT X hNat hU g c u hg hc hu
  rw [pratt_label_boundary_diagonal_window_sum] at hD
  change (∑ p∈P,D p)≤_ at hD
  change (∑ p∈P,(∑ q∈children p,Y q)^2)≤_
  calc
    _ ≤ ∑ p∈P,(I p+D p+L p) := Finset.sum_le_sum
      (fun p _=>pratt_label_prime_child_square_boundary_split X p Y)
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      linarith only [hi,hD,hOff',hh]

#print axioms pratt_labels_centered_child_dyad
end
end Pratt
