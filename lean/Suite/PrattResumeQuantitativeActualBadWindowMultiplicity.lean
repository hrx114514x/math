import Suite.PrattV40QuantitativeActualMultiBadFullPrefix
import Suite.PrattV40QuantitativeActualStageCountableUnion

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1700000

/-- Exact first moment of number of marks on a single common history.
No independence is asserted for the marks or their window events. -/
theorem source_mark_count_exact {Ω I : Type*} (G : Finset I) (B : I→Ω→Prop)
    (w : Ω→ℝ≥0∞) :
    (∑' x : Ω, (((G.filter (fun i=>B i x)).card:ℕ):ℝ≥0∞)*w x) =
      ∑ i∈G,∑' x : Ω,if B i x then w x else 0 := by
  classical
  have E (x : Ω) : (((G.filter (fun i=>B i x)).card:ℕ):ℝ≥0∞)*w x =
      ∑ i∈G,if B i x then w x else 0 := by
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
  simp_rw [E]
  exact ennreal_tsum_finite_commute G (fun i x=>if B i x then w x else 0)

/-- Counting-law Markov bound for simultaneous bad windows on one
genuine history. Arbitrary overlaps are allowed. -/
theorem source_mark_count_tail {Ω I : Type*} (G : Finset I) (B : I→Ω→Prop)
    (w : Ω→ℝ≥0∞) (r : ℕ) (hr : 0<r) (β : I→ℝ≥0∞)
    (H : ∀ i∈G, (∑' x : Ω,if B i x then w x else 0)≤β i) :
    (∑' x : Ω,if r≤(G.filter (fun i=>B i x)).card then w x else 0)≤
      (∑ i∈G,β i)/(r:ℝ≥0∞) := by
  classical
  have E : (r:ℝ≥0∞)*(∑' x : Ω,if r≤(G.filter (fun i=>B i x)).card then w x else 0)≤
      ∑ i∈G,β i := by
    rw [←ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' x : Ω,(((G.filter (fun i=>B i x)).card:ℕ):ℝ≥0∞)*w x := by
        apply ENNReal.tsum_le_tsum
        intro x
        by_cases h : r≤(G.filter (fun i=>B i x)).card
        · rw [if_pos h]
          exact mul_le_mul_right' (by exact_mod_cast h) _
        · simp [if_neg h]
      _ = ∑ i∈G,∑' x : Ω,if B i x then w x else 0 := source_mark_count_exact G B w
      _ ≤ _ := Finset.sum_le_sum H
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hr.ne')) (Or.inl (by simp))).mpr
    (by simpa only [mul_comm] using E)

/-- A simultaneous multiplicity version of the original multi-clock
bad-pivot step. It uses the literal same full-prefix path law, its own
window-specific starting state, and actual target residues.  No other
group's pivot coordinates are conditioned on; r=1 recovers the
union charge needed in §5. -/
theorem actual_multi_bad_pivot_multiplicity (eta : ℝ) (hη : 0<eta) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) (h2 : 2∈P)
        (K : ℕ) (b : Pratt.PrattFKLState P) (G : Finset ℕ)
        (s N : ℕ→ℕ) (T : ℕ→Finset ℕ) (hT : ∀ i,T i⊆P)
        (D : ℕ→Finset (ℕ→ℕ)),
      0<n →
      (∀ i∈G,n≤s i ∧ N i≤K ∧ (∀ p∈T i,s i<p ∧ p≤2*s i) ∧
        (D i).card≤((∏ p∈T i,p:ℕ):ℝ)*Real.exp (-(s i:ℝ)/30)) →
      ∀ r : ℕ, 0<r →
      (∑' x : SmoothHistory P hP K b,
        if r≤(G.filter (fun i=>sourceMultiPrefixWord n (s i) eta
            ((smoothHistoryWord hP K b x).drop (K-N i)) ∧
            actualTargetVector (T i) (hT i) (smoothHistoryEndpoint hP K b x) ∈ D i)).card
        then smoothHistoryWeight hP K b x else 0)≤
        (∑ i∈G,ENNReal.ofReal (2*Real.exp ((4*eta-1/30)*(s i:ℝ))))/(r:ℝ≥0∞) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (actual_multi_bad_pivot_full_prefix eta hη)
  filter_upwards [eventually_ge_atTop m] with n hn
  intro P hP h2 K b G s N T hT D hn0 H r hr
  let E (i : ℕ) (x : SmoothHistory P hP K b) :=
    sourceMultiPrefixWord n (s i) eta ((smoothHistoryWord hP K b x).drop (K-N i)) ∧
      actualTargetVector (T i) (hT i) (smoothHistoryEndpoint hP K b x) ∈ D i
  let w := smoothHistoryWeight hP K b
  let β (i : ℕ) := ENNReal.ofReal (2*Real.exp ((4*eta-1/30)*(s i:ℝ)))
  have marks (i : ℕ) (hi : i∈G) :
      (∑' x : SmoothHistory P hP K b,
        @ite ℝ≥0∞ (E i x) (Classical.propDecidable _) (w x) 0)≤β i := by
    obtain ⟨hNi,hNK,hTi,hD⟩ := H i hi
    refine le_trans ?_ (hm (s i) (hn.trans hNi) P hP h2 K (N i) b n (T i) (hT i) (D i)
      hNK (by exact_mod_cast hn0) (by exact_mod_cast hNi) hTi hD)
    apply ENNReal.tsum_le_tsum
    intro x
    by_cases B : E i x
    · exact (if_pos B).trans_le (if_pos B).symm.le
    · exact (if_neg B).trans_le (if_neg B).symm.le
  refine le_trans ?_ (source_mark_count_tail G E w r hr β marks)
  apply ENNReal.tsum_le_tsum
  intro x
  have setEq : (G.filter (fun i=>sourceMultiPrefixWord n (s i) eta
      ((smoothHistoryWord hP K b x).drop (K-N i)) ∧
        actualTargetVector (T i) (hT i) (smoothHistoryEndpoint hP K b x) ∈ D i)) =
          @Finset.filter ℕ (fun i=>E i x) (fun i=>Classical.propDecidable _) G := by
    ext i
    simp only [Finset.mem_filter,E]
  split_ifs with L R
  · rfl
  · exact (R (setEq ▸ L)).elim
  · exact zero_le _
  · rfl

#print axioms source_mark_count_exact
#print axioms source_mark_count_tail
#print axioms actual_multi_bad_pivot_multiplicity
end
end QuantitativePratt
