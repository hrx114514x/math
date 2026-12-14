import Suite.PrattResumeLabelSquareWeights
import Suite.PrattResumeLabelPairWindow
import Suite.PrattResumeLabelOffdiagBoundaryRaw
namespace Pratt
open scoped BigOperators Classical
noncomputable section

def prattLabelOffdiagBoundaryTriples (X : ℕ) : Finset (ℕ×ℕ×ℕ) :=
  (((Finset.Ioc X (2*X)).filter Nat.Prime) ×ˢ
    ((Finset.Icc 1 (2*X)) ×ˢ (Finset.Icc 1 (2*X)))).filter
    (fun z=>z.2.1∈children z.1 ∧ z.2.2∈children z.1 ∧ z.2.1<z.2.2 ∧
      z.2.1*z.2.2∉prattLabelSourceCutoff X)

theorem pratt_label_actual_offdiag_boundary_window :
    ∃ K : ℝ,0<K ∧ ∀ (X : ℕ),0<X →
      let U := Real.log (X:ℝ)
      256≤U → 2*U^2≤Real.exp (U/3) →
      ∀ (g : ℕ→ℝ) (c : ℝ),
        (∀ q,q.Prime→|g q|≤1) → |c|≤8 →
        (∑ z∈prattLabelOffdiagBoundaryTriples X,
            2*|prattLabelCentered g c z.2.1*prattLabelCentered g c z.2.2|)≤
          K*(X:ℝ)/Real.sqrt U*
            ∑ q∈(Finset.Icc 1 (2*X)).filter Nat.Prime,|prattLabelCentered g c q|/((q:ℝ)-1) := by
  obtain ⟨K,hK,HK⟩:=pratt_label_actual_offdiag_boundary_raw
  refine ⟨K,hK,?_⟩
  intro X hX U hU hExp g c hg hc
  apply HK X hX hU hExp _ g c hg hc
  intro z hz
  obtain ⟨hV,hq,hr,hqr,hcut⟩ := Finset.mem_filter.mp hz
  obtain ⟨hWin,hqrW⟩:=Finset.mem_product.mp hV
  obtain ⟨hpW,hp⟩:=Finset.mem_filter.mp hWin
  obtain ⟨hXL,hXU⟩:=Finset.mem_Ioc.mp hpW
  have hqP := child_prime hq
  have hrP := child_prime hr
  have hD : z.2.1*z.2.2∣z.1-1 := by
    have H := (pratt_label_pair_divisor_test z.1 z.2.1 z.2.2 hp hqP hrP).mpr ⟨hq,hr⟩
    simpa [prattLabelPairDivisor,hqr.ne] using H
  exact ⟨hp,hXL,hXU,hqP,hrP,hqr.le,(Finset.mem_Icc.mp (Finset.mem_product.mp hqrW).2).2,hD,hcut⟩

#print axioms pratt_label_actual_offdiag_boundary_window
end
end Pratt
