import Suite.PrattResumeCarmichaelReachWords

namespace Pratt
open scoped BigOperators
noncomputable section

def cutoffCarmichaelDeepTop (Y J X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc Y X).filter (fun p=>p.Prime ∧ J≤cutoffHeight Y p)

def cutoffCarmichaelPowerTop (Y X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc Y X).filter (fun p=>p.Prime ∧
    ∃ q∈cutoffPowerBadParentPrimes Y X,∃ w : List ℕ,
      cutoffPrimeWord Y q w ∧ readPrimePath q w=p)

theorem cutoffCarmichael_actual_integer_count (Y J X : ℕ) (hY : 3≤Y) :
    ((cutoffCarmichaelIntegerBad Y J X).card:ℝ)≤ (X:ℝ)*
      (1/((Y:ℝ)-1)+1/(Y:ℝ)+(∑ p∈cutoffCarmichaelDeepTop Y J X,1/(p:ℝ))+
        (∑ p∈cutoffCarmichaelPowerTop Y X,1/(p:ℝ))) := by
  classical
  let A := cutoffCarmichaelDeepTop Y J X
  let B := cutoffCarmichaelPowerTop Y X
  let Top := A∪B
  have hA (q : ℕ) (hq : q∈A) : 0<q :=
    (Finset.mem_filter.mp hq).2.1.pos
  have hB (q : ℕ) (hq : q∈B) : 0<q :=
    (Finset.mem_filter.mp hq).2.1.pos
  have h := cutoffCarmichael_integer_reduction Y J X hY Top
    (fun q hq => (Finset.mem_union.mp hq).elim (hA q) (hB q))
    (by
      intro p hp hPY hPX hb
      rcases hb with hb|⟨q,hq,hr⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hPY,hPX⟩,hp,hb⟩)
      · obtain ⟨w,hw,hEnd⟩ := cutoff_descendant_has_actual_word hp hPY hr
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hPY,hPX⟩,hp,q,hq,w,hw,hEnd⟩))
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have HM : (∑ p∈Top,1/(p:ℝ))≤(∑ p∈A,1/(p:ℝ))+(∑ p∈B,1/(p:ℝ)) := by
    change (∑ p∈A∪B,1/(p:ℝ))≤_
    have e : (∑ p∈A∪B,1/(p:ℝ))+(∑ p∈A∩B,1/(p:ℝ))=
        (∑ p∈A,1/(p:ℝ))+(∑ p∈B,1/(p:ℝ)) := Finset.sum_union_inter
    have z : 0≤∑ p∈A∩B,1/(p:ℝ) := Finset.sum_nonneg (fun q _=>by positivity)
    linarith only [e,z]
  change _ ≤ (1/((Y:ℝ)-1)+1/(Y:ℝ))+(∑ p∈A,1/(p:ℝ))+(∑ p∈B,1/(p:ℝ))
  linarith only [HM]

#print axioms cutoffCarmichael_actual_integer_count
end
end Pratt
