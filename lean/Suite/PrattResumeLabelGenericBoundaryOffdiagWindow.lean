import Suite.PrattResumeLabelSquareWeights
import Suite.PrattResumeLabelPairWindow
import Suite.PrattResumeLabelOffdiagBoundaryWindow
import Suite.PrattResumeLabelGenericBoundaryOffdiag
import Suite.PrattResumeLabelCenteredCancel
namespace Pratt
open scoped BigOperators Classical
noncomputable section

theorem pratt_label_generic_offdiag_boundary_window (B : ℝ) (hB : 0<B) :
    ∃ K : ℝ,0<K ∧ ∀ (X : ℕ),0<X →
      let U := Real.log (X:ℝ)
      256≤U → 2*U^2≤Real.exp (U/3) →
      ∀ (Y : ℕ→ℝ),
        (∀ q,q.Prime→|Y q|≤B*Real.log (q:ℝ)) →
        (∑ z∈prattLabelOffdiagBoundaryTriples X,
            2*|Y z.2.1*Y z.2.2|)≤
          K*(X:ℝ)/Real.sqrt U*
            ∑ q∈(Finset.Icc 1 (2*X)).filter Nat.Prime,|Y q|/((q:ℝ)-1) := by
  obtain ⟨K,hK,HK⟩:=pratt_label_generic_offdiag_boundary_raw B hB
  refine ⟨K,hK,?_⟩
  intro X hX U hU hExp Y hY
  apply HK X hX hU hExp _ Y hY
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

#print axioms pratt_label_generic_offdiag_boundary_window
end
end Pratt
