import Suite.PrattResumeLabelModelIntervalTwoSided
import Suite.PrattResumeLabelHughesInterface

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2700000

def prattLabelModelPrimes (w : ℝ) : Finset ℕ :=
  (Finset.range (⌊w⌋₊+1)).filter Nat.Prime

def prattLabelModelWeight (P : Finset ℕ) : ℝ :=
  ∏ p∈P,(p:ℝ)/((p:ℝ)-1)

theorem pratt_label_model_prime_weight_nonneg (P : Finset ℕ)
    (hP : ∀ p∈P,p.Prime) : 0≤prattLabelModelWeight P := by
  apply Finset.prod_nonneg
  intro p hp
  have H : (2:ℝ)≤p := by exact_mod_cast (hP p hp).two_le
  exact div_nonneg (by positivity) (by linarith)

theorem pratt_label_cramer_affine_exact (w : ℝ) (d m : ℕ) :
    let P := prattLabelModelPrimes w
    let G := P.filter (fun p=>¬p∣d)
    prattLabelCramer w (d*m+1) =
      if ∀ p∈G,¬p∣d*m+1 then prattLabelModelWeight P else 0 := by
  classical
  dsimp only
  let P := prattLabelModelPrimes w
  let G := P.filter (fun p=>¬p∣d)
  change (∏ p∈P,if p∣d*m+1 then 0 else (p:ℝ)/((p:ℝ)-1))=_
  by_cases H : ∀ p∈G,¬p∣d*m+1
  · rw [if_pos H]
    apply Finset.prod_congr rfl
    intro p hp
    have hn : ¬p∣d*m+1 := by
      intro h
      by_cases hD : p∣d
      · have hdp : p∣d*m := dvd_mul_of_dvd_left hD m
        have H1 : p∣1 := (Nat.dvd_add_iff_left hdp).mpr (by simpa [Nat.add_comm] using h)
        exact (Finset.mem_filter.mp hp).2.ne_one (Nat.dvd_one.mp H1)
      · exact H p (Finset.mem_filter.mpr ⟨hp,hD⟩) h
    rw [if_neg hn]
  · rw [if_neg H]
    push_neg at H
    obtain ⟨p,hp,hD⟩:=H
    exact Finset.prod_eq_zero (Finset.mem_filter.mp hp).1 (if_pos hD)

theorem pratt_label_model_weight_cancellation (P : Finset ℕ) (d : ℕ)
    (hP : ∀ p∈P,p.Prime) :
    prattLabelModelWeight P *
      (∏ p∈P.filter (fun p=>¬p∣d),(1-1/(p:ℝ))) =
      prattLabelModelWeight (P.filter (fun p=>p∣d)) := by
  classical
  let G := P.filter (fun p=>¬p∣d)
  let B := P.filter (fun p=>p∣d)
  have E : prattLabelModelWeight P =
      prattLabelModelWeight B*prattLabelModelWeight G := by
    unfold prattLabelModelWeight
    exact (Finset.prod_filter_mul_prod_filter_not P (fun p=>p∣d)
      (fun p=>(p:ℝ)/((p:ℝ)-1))).symm
  rw [E,mul_assoc,show
    prattLabelModelWeight G*(∏ p∈G,(1-1/(p:ℝ)))=1 by
      unfold prattLabelModelWeight
      rw [←Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro p hp
      have H : (2:ℝ)≤p := by exact_mod_cast (hP p (Finset.mem_filter.mp hp).1).two_le
      field_simp [show (p:ℝ)≠0 by linarith,show (p:ℝ)-1≠0 by linarith]
      <;> ring,mul_one]

/-- Actual finite Cramér model dyadic component, including the exact
normalization and all affine d*m+1 arithmetic, prior to asymptotic scales. -/
theorem pratt_label_cramer_model_two_sided (w : ℝ) (d q N k : ℕ) :
    let P := prattLabelModelPrimes w
    let G := P.filter (fun p=>¬p∣d)
    let B := P.filter (fun p=>p∣d)
    let T := ∑ j∈(Finset.range (G.card+1)).filter (fun j=>¬j≤2*k),
      (∑ p∈G,1/(p:ℝ))^j/(j.factorial:ℝ)
    |(∑ i∈Finset.range N,prattLabelCramer w (d*(q+i)+1))-
      (N:ℝ)*prattLabelModelWeight B|≤prattLabelModelWeight P *
      ((boundedSieveSubsets G (2*k+1)).card+(N:ℝ)*T) := by
  classical
  dsimp only
  let P := prattLabelModelPrimes w
  let G := P.filter (fun p=>¬p∣d)
  let B := P.filter (fun p=>p∣d)
  let H := ((Finset.range N).filter (fun i=>∀ p∈G,¬p∣d*(q+i)+1)).card
  let L := ∏ p∈G,(1-1/(p:ℝ))
  have hP : ∀ p∈P,p.Prime := fun _ hp=>(Finset.mem_filter.mp hp).2
  have hG : ∀ p∈G,p.Prime := fun p hp=>hP p (Finset.mem_filter.mp hp).1
  have hG' : ∀ p∈G,¬p∣d := fun p hp=>(Finset.mem_filter.mp hp).2
  have H1 : (∑ i∈Finset.range N,prattLabelCramer w (d*(q+i)+1))=(H:ℝ)*prattLabelModelWeight P := by
    simp_rw [pratt_label_cramer_affine_exact]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [H1,←pratt_label_model_weight_cancellation P d hP]
  rw [show (H:ℝ)*prattLabelModelWeight P-(N:ℝ)*(prattLabelModelWeight P*L)=
    prattLabelModelWeight P*((H:ℝ)-(N:ℝ)*L) by ring]
  rw [abs_mul,abs_of_nonneg (pratt_label_model_prime_weight_nonneg P hP)]
  exact mul_le_mul_of_nonneg_left (pratt_label_model_interval_two_sided G q N d k hG hG')
    (pratt_label_model_prime_weight_nonneg P hP)

#print axioms pratt_label_cramer_model_two_sided
end
end Pratt
