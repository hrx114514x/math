import Suite.PrattResumeLabelPrincipalFinal
import Suite.PrattResumeLabelPathTelescope
import Suite.PrattResumeLabelOccurrenceScalar
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

def prattLabelAncestorProbability (p q : ℕ) (w : List ℕ) : ℝ :=
  (((prattDownWords p).filter (fun z=>∃ u : List ℕ,
    z=u++prattLabelReverseUpWord q w ∧ u.getLastD p=w.getLastD q)).card:ℝ)/(vertices p:ℝ)

theorem pratt_label_ancestor_probability_exact (p q : ℕ) (w : List ℕ)
    (hw : prattLabelUpWord q w) :
    prattLabelAncestorProbability p q w =
      ((prattOccurrences p (w.getLastD q)).card:ℝ)/(vertices p:ℝ) := by
  unfold prattLabelAncestorProbability
  rw [pratt_fixed_ancestor_occurrence_count p (w.getLastD q) _
    ((pratt_down_words_mem ..).mp (pratt_label_reverse_up_word_mem q w hw))]

theorem pratt_label_ratio_error (n D c C : ℝ) (hD : 0<D) (hC : 0<C) (hn : 0≤n) (hnD : n≤D) :
    |n/D-c/C|≤(|n-c|+|D-C|)/C := by
  have hN : 0≤n/D := div_nonneg hn hD.le
  have hN₁ : n/D≤1 := (div_le_one hD).mpr hnD
  have he : n/D-c/C=((n-c)+(n/D)*(C-D))/C := by
    field_simp [hD.ne',hC.ne']
    ring
  rw [he,abs_div,abs_of_nonneg hC.le]
  apply div_le_div_of_nonneg_right _ hC.le
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hN,abs_sub_comm C D]
  exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) hN₁) _

theorem pratt_label_actual_ancestor_error (c : ℕ→ℝ) (hc : ∀ q,0≤c q)
    (hCs : Summable c) (hC : 0<(∑' q,c q))
    (p q : ℕ) (hp : p.Prime) (w : List ℕ) (hw : prattLabelUpWord q w) :
    |prattLabelAncestorProbability p q w-c (w.getLastD q)/(∑' r,c r)|≤
      2*prattLabelRelativeNorm c p/(∑' r,c r) := by
  let v := prattLabelRelativeOccurrence p
  let j := w.getLastD q
  let T := ∑' r,v r
  let C := ∑' r,c r
  let N := prattLabelRelativeNorm c p
  have hL : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hV (r : ℕ) : 0≤v r := by unfold v prattLabelRelativeOccurrence; positivity
  obtain ⟨hVs,hT⟩:=pratt_label_occurrence_scalar p hp (fun _=>1)
  simp only [one_mul] at hVs hT
  have hT' : T=(vertices p:ℝ)/Real.log (p:ℝ) := by
    change (∑' r,prattLabelRelativeOccurrence p r)=_
    rw [hT]
    have e : labelCost (fun _=>1) p=(vertices p:ℝ) := by
      rw [←pratt_down_words_label_sum,←pratt_down_words_card]
      simp
    rw [e]
  have hVpos : 0<(vertices p:ℝ) := by
    rw [←pratt_down_words_card]
    apply Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨[],?_⟩)
    exact (pratt_down_words_mem p []).mpr trivial
  have hT₀ : 0<T := hT' ▸ div_pos hVpos hL
  have hVj : v j≤T := by
    have H := hVs.sum_le_tsum {j} (fun r _=>hV r)
    simpa using H
  have hS : Summable (fun r=>|v r-c r|) := Summable.of_nonneg_of_le
    (fun _=>abs_nonneg _) (fun r=>by
      change |v r-c r|≤v r+c r
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hV r),abs_of_nonneg (hc r)]))
    (hVs.add hCs)
  have hE₁ : |v j-c j|≤N := by
    have H := hS.sum_le_tsum {j} (fun r _=>abs_nonneg _)
    simpa only [N,prattLabelRelativeNorm,Finset.sum_singleton] using H
  have hE₂ : |T-C|≤N := by
    unfold T C N prattLabelRelativeNorm
    rw [←hVs.tsum_sub hCs]
    simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm (f:=fun r=>v r-c r)
      (by simpa only [Real.norm_eq_abs] using hS))
  have hFF : prattLabelAncestorProbability p q w = v j/T := by
    rw [pratt_label_ancestor_probability_exact p q w hw,hT']
    unfold v prattLabelRelativeOccurrence j
    field_simp [hL.ne',hVpos.ne']
  rw [hFF]
  exact (pratt_label_ratio_error (v j) T (c j) C hT₀ hC (hV j) hVj).trans
    (div_le_div_of_nonneg_right (by linarith only [hE₁,hE₂]) hC.le)

#print axioms pratt_label_ancestor_probability_exact
#print axioms pratt_label_actual_ancestor_error
end
end Pratt
