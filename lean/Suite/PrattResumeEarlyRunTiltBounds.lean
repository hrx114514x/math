import Suite.PrattResumeEarlyDistinctMoment
import Suite.PrattResumeAffinePath

namespace Pratt
open Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 5500000

/-- Actual finite forward multiplier words with a root-dependent
transition test. Unlike the distinct-word moment, repeats are allowed. -/
def prattEarlyRunWordsIn (S : Finset ℕ) (ok : ℕ→ℕ→Prop) :
    ℕ→ℕ→Finset (List ℕ)
  | 0,_ => {[]}
  | j+1,q => (S.filter (ok q)).biUnion
      (fun m=>(prattEarlyRunWordsIn S ok j (m*q+1)).image (List.cons m))

def PrattEarlyRunAdmissible (S : Finset ℕ) (ok : ℕ→ℕ→Prop) : ℕ→List ℕ→Prop
  | _,[] => True
  | q,m::w => m∈S ∧ ok q m ∧ PrattEarlyRunAdmissible S ok (m*q+1) w

theorem pratt_early_run_words_in_mem (S : Finset ℕ) (ok : ℕ→ℕ→Prop) (j q : ℕ) (w : List ℕ) :
    w∈prattEarlyRunWordsIn S ok j q ↔ w.length=j ∧ PrattEarlyRunAdmissible S ok q w := by
  induction j generalizing q w with
  | zero =>
    simp only [prattEarlyRunWordsIn,Finset.mem_singleton,List.length_eq_zero_iff]
    exact ⟨fun h=>⟨h,h ▸ True.intro⟩,fun h=>h.1⟩
  | succ j ih =>
    cases w with
    | nil => simp [prattEarlyRunWordsIn]
    | cons m w =>
      constructor
      · intro h
        obtain ⟨b,hb,hH⟩ := Finset.mem_biUnion.mp h
        obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hH
        injection he with hb' hv'
        subst b; subst v
        obtain ⟨hl,ha⟩ := (ih _ _).mp hv
        obtain ⟨hm,hok⟩ := Finset.mem_filter.mp hb
        exact ⟨by simpa only [List.length_cons,hl],hm,hok,ha⟩
      · rintro ⟨hL,hm,hok,ha⟩
        exact Finset.mem_biUnion.mpr ⟨m,Finset.mem_filter.mpr ⟨hm,hok⟩,
          Finset.mem_image.mpr ⟨w,(ih _ _).mpr ⟨by simpa only [List.length_cons,Nat.add_right_cancel_iff] using hL,ha⟩,rfl⟩⟩

theorem pratt_early_run_words_mass_le (S : Finset ℕ) (ok : ℕ→ℕ→Prop) (f : ℕ→ℝ) (R : ℝ)
    (hf : ∀ m,0≤f m) (hR : 0≤R)
    (hRows : ∀ q, (∑ m∈S.filter (ok q),f m)≤R) (j q : ℕ) :
    (∑ w∈prattEarlyRunWordsIn S ok j q,prattEarlyDistinctWordWeight f w)≤R^j := by
  induction j generalizing q with
  | zero => simp [prattEarlyRunWordsIn,prattEarlyDistinctWordWeight]
  | succ j ih =>
    rw [prattEarlyRunWordsIn]
    have hDisj : ((S.filter (ok q)):Set ℕ).PairwiseDisjoint
        (fun m=>(prattEarlyRunWordsIn S ok j (m*q+1)).image (List.cons m)) := by
      intro m hm b hb hne
      apply Finset.disjoint_left.mpr
      intro w hw hw'
      obtain ⟨u,hu,hU⟩ := Finset.mem_image.mp hw
      obtain ⟨v,hv,hV⟩ := Finset.mem_image.mp hw'
      exact hne (List.cons.inj (hU.trans hV.symm)).1
    rw [Finset.sum_biUnion hDisj]
    calc
      _ ≤ ∑ m∈S.filter (ok q),f m*R^j := by
        apply Finset.sum_le_sum
        intro m hm
        rw [Finset.sum_image (fun _ _ _ _ h=>(List.cons.inj h).2)]
        simp only [prattEarlyDistinctWordWeight,List.map_cons,List.prod_cons,←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ih (m*q+1)) (hf m)
      _ = (∑ m∈S.filter (ok q),f m)*R^j := by rw [Finset.sum_mul]
      _ ≤ R^(j+1) := (mul_le_mul_of_nonneg_right (hRows q) (pow_nonneg hR j)).trans_eq (pow_succ' R j).symm

def prattEarlyTiltedMultiplier (tiny : ℕ→Bool) (lam : ℝ) (m : ℕ) : ℝ :=
  (1/(m:ℝ))*(if tiny m then 1 else lam)

theorem pratt_early_tilted_multiplier_word (tiny : ℕ→Bool) (lam : ℝ) (w : List ℕ) :
    prattEarlyDistinctWordWeight (prattEarlyTiltedMultiplier tiny lam) w=
      prattEarlyDistinctWordWeight (fun m=>1/(m:ℝ)) w*lam^((w.filter (fun m=>!(tiny m))).length) := by
  induction w with
  | nil => simp [prattEarlyDistinctWordWeight]
  | cons m w ih =>
    change prattEarlyTiltedMultiplier tiny lam m *
        prattEarlyDistinctWordWeight (prattEarlyTiltedMultiplier tiny lam) w=
      (1/(m:ℝ)*prattEarlyDistinctWordWeight (fun m=>1/(m:ℝ)) w)*
        lam^(((m::w).filter (fun m=>!(tiny m))).length)
    rw [ih]
    cases h : tiny m <;>
      simp [prattEarlyTiltedMultiplier,h,List.filter_cons,pow_succ] <;> ring

/-- Many non-tiny links are paid for by boosting each such edge
and dividing out at least the specified accumulated bonus. -/
theorem pratt_early_run_many_non_tiny_bound (S : Finset ℕ) (ok : ℕ→ℕ→Prop)
    (tiny : ℕ→Bool) (lam R : ℝ) (hlam : 1≤lam) (hR : 0≤R)
    (hRows : ∀ q, (∑ m∈S.filter (ok q),prattEarlyTiltedMultiplier tiny lam m)≤R)
    (j q d : ℕ) (W : Finset (List ℕ))
    (hW : W⊆prattEarlyRunWordsIn S ok j q)
    (hD : ∀ w∈W,d≤(w.filter (fun m=>!(tiny m))).length) :
    (∑ w∈W,prattEarlyDistinctWordWeight (fun m=>1/(m:ℝ)) w)≤R^j/lam^d := by
  have hlam0 := zero_lt_one.trans_le hlam
  apply (le_div_iff₀ (pow_pos hlam0 d)).mpr
  rw [Finset.sum_mul]
  have hF (m : ℕ) : 0≤prattEarlyTiltedMultiplier tiny lam m := by
    unfold prattEarlyTiltedMultiplier
    split_ifs <;> positivity
  calc
    _ ≤ ∑ w∈W,prattEarlyDistinctWordWeight (prattEarlyTiltedMultiplier tiny lam) w := by
      apply Finset.sum_le_sum
      intro w hw
      rw [pratt_early_tilted_multiplier_word]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam (hD w hw))
        (pratt_early_distinct_word_weight_nonneg _ _ (fun m _=>by positivity))
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hW (fun w _ _=>
      pratt_early_distinct_word_weight_nonneg _ _ (fun m _=>hF m))).trans
      (pratt_early_run_words_mass_le S ok _ R hF hR hRows j q)

/-- Few non-tiny links can be bounded with the opposite tilt,
charging the fixed threshold to the product of reciprocal weights. -/
theorem pratt_early_run_few_non_tiny_bound (S : Finset ℕ) (ok : ℕ→ℕ→Prop)
    (tiny : ℕ→Bool) (lam R : ℝ) (hlam : 1≤lam) (hR : 0≤R)
    (hRows : ∀ q, (∑ m∈S.filter (ok q),prattEarlyTiltedMultiplier tiny lam⁻¹ m)≤R)
    (j q d : ℕ) (W : Finset (List ℕ))
    (hW : W⊆prattEarlyRunWordsIn S ok j q)
    (hD : ∀ w∈W,(w.filter (fun m=>!(tiny m))).length≤d) :
    (∑ w∈W,prattEarlyDistinctWordWeight (fun m=>1/(m:ℝ)) w)≤R^j*lam^d := by
  have hlam0 := zero_lt_one.trans_le hlam
  have hF (m : ℕ) : 0≤prattEarlyTiltedMultiplier tiny lam⁻¹ m := by
    unfold prattEarlyTiltedMultiplier
    split_ifs <;> positivity
  calc
    _ ≤ ∑ w∈W,prattEarlyDistinctWordWeight (prattEarlyTiltedMultiplier tiny lam⁻¹) w*lam^d := by
      apply Finset.sum_le_sum
      intro w hw
      rw [pratt_early_tilted_multiplier_word,inv_pow,mul_assoc]
      have hP := pow_le_pow_right₀ hlam (hD w hw)
      have hInv : 1≤(lam^((w.filter (fun m=>!(tiny m))).length))⁻¹*lam^d := by
        rw [←div_eq_inv_mul]
        exact (one_le_div (pow_pos hlam0 _)).mpr hP
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hInv
        (pratt_early_distinct_word_weight_nonneg _ _ (fun m _=>by positivity))
    _ = (∑ w∈W,prattEarlyDistinctWordWeight (prattEarlyTiltedMultiplier tiny lam⁻¹) w)*lam^d :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Finset.sum_le_sum_of_subset_of_nonneg hW (fun w _ _=>
        pratt_early_distinct_word_weight_nonneg _ _ (fun m _=>hF m))).trans
        (pratt_early_run_words_mass_le S ok _ R hF hR hRows j q)) (pow_nonneg hlam0.le _)

#print axioms pratt_early_run_many_non_tiny_bound
#print axioms pratt_early_run_few_non_tiny_bound
end
end Pratt
