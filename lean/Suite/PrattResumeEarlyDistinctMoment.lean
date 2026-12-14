import Suite.PrattResumeEarlyRunWordCount

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

def prattEarlyDistinctWords : ℕ → Finset ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | k+1, S => S.biUnion (fun m=>(prattEarlyDistinctWords k (S.erase m)).image (List.cons m))

def prattEarlyDistinctWordWeight (f : ℕ→ℝ) (w : List ℕ) : ℝ := (w.map f).prod

theorem pratt_early_distinctWords_mem (k : ℕ) (S : Finset ℕ) (w : List ℕ) :
    w∈prattEarlyDistinctWords k S ↔ w.length=k ∧ w.Nodup ∧ ∀ m∈w,m∈S := by
  induction k generalizing S w with
  | zero =>
    simp only [prattEarlyDistinctWords,Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      simp
    · exact fun H=>H.1
  | succ k ih =>
    cases w with
    | nil => simp [prattEarlyDistinctWords]
    | cons a w =>
      simp only [prattEarlyDistinctWords,Finset.mem_biUnion,Finset.mem_image]
      constructor
      · rintro ⟨m,hm,v,hv,he⟩
        injection he with hm' hv'
        subst m; subst v
        have H := (ih (S.erase a) w).mp hv
        have hn : a∉w := fun h=>(Finset.mem_erase.mp (H.2.2 a h)).1 rfl
        refine ⟨by simp [H.1],List.nodup_cons.mpr ⟨hn,H.2.1⟩,?_⟩
        intro m hm'
        rcases List.mem_cons.mp hm' with h|h
        · simpa only [h] using hm
        · exact (Finset.mem_erase.mp (H.2.2 m h)).2
      · rintro ⟨hLen,hN,hAll⟩
        refine ⟨a,hAll a (List.mem_cons_self),w,(ih (S.erase a) w).mpr ⟨?_,(List.nodup_cons.mp hN).2,?_⟩,rfl⟩
        · simpa only [List.length_cons,Nat.add_right_cancel_iff] using hLen
        · intro m hm
          refine Finset.mem_erase.mpr ⟨?_,hAll m (List.mem_cons_of_mem _ hm)⟩
          intro he
          exact (List.nodup_cons.mp hN).1 (he ▸ hm)

def prattEarlyDistinctMoment (k : ℕ) (S : Finset ℕ) (f : ℕ→ℝ) : ℝ :=
  ∑ w∈prattEarlyDistinctWords k S,prattEarlyDistinctWordWeight f w

theorem pratt_early_distinct_moment_succ (k : ℕ) (S : Finset ℕ) (f : ℕ→ℝ) :
    prattEarlyDistinctMoment (k+1) S f =
      ∑ a∈S,f a*prattEarlyDistinctMoment k (S.erase a) f := by
  unfold prattEarlyDistinctMoment
  change (∑ w ∈ S.biUnion (fun m=>(prattEarlyDistinctWords k (S.erase m)).image (List.cons m)),
    prattEarlyDistinctWordWeight f w)=_
  have hDisj : (S:Set ℕ).PairwiseDisjoint
      (fun m=>(prattEarlyDistinctWords k (S.erase m)).image (List.cons m)) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨u,hu,hU⟩ := Finset.mem_image.mp hw
    obtain ⟨v,hv,hV⟩ := Finset.mem_image.mp hw'
    exact hab (List.cons.inj (hU.trans hV.symm)).1
  rw [Finset.sum_biUnion hDisj]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_image (fun _ _ _ _ h=>(List.cons.inj h).2),Finset.mul_sum]
  rfl

theorem pratt_early_distinct_word_weight_nonneg (f : ℕ→ℝ) (w : List ℕ)
    (hf : ∀ m∈w,0≤f m) : 0≤prattEarlyDistinctWordWeight f w := by
  induction w with
  | nil => simp [prattEarlyDistinctWordWeight]
  | cons a w ih =>
    change 0≤f a*prattEarlyDistinctWordWeight f w
    exact mul_nonneg (hf a List.mem_cons_self)
      (ih (fun m hm=>hf m (List.mem_cons_of_mem _ hm)))

/-- The elementary symmetric mass has a lower bound whenever no
individual multiplier controls the sum. Repetitions never enter. -/
theorem pratt_early_distinct_moment_lower (k : ℕ) (S : Finset ℕ) (f : ℕ→ℝ) (v d : ℝ)
    (hv : 0≤v) (hd : 0≤d) (hf : ∀ m∈S,0≤f m ∧ f m≤d)
    (hMass : v+(k:ℝ)*d≤∑ m∈S,f m) :
    v^k≤prattEarlyDistinctMoment k S f := by
  induction k generalizing S with
  | zero => simp [prattEarlyDistinctMoment,prattEarlyDistinctWords,prattEarlyDistinctWordWeight]
  | succ k ih =>
    rw [pratt_early_distinct_moment_succ]
    have hLower (m : ℕ) (hm : m∈S) : v^k≤prattEarlyDistinctMoment k (S.erase m) f := by
      have H := Finset.sum_erase_add _ (f:=f) hm
      apply ih (S.erase m) (fun q hq=>hf q (Finset.mem_of_mem_erase hq))
      push_cast at hMass
      nlinarith only [hMass,H,(hf m hm).2]
    have HF := Finset.sum_le_sum (fun m hm=>mul_le_mul_of_nonneg_left (hLower m hm) (hf m hm).1)
    rw [←Finset.sum_mul] at HF
    have hV : v≤∑ m∈S,f m := (le_add_of_nonneg_right (mul_nonneg (by positivity) hd)).trans hMass
    exact (le_of_eq (pow_succ' v k)).trans ((mul_le_mul_of_nonneg_right hV (pow_nonneg hv _)).trans HF)

theorem pratt_early_distinct_moment_upper (k : ℕ) (S : Finset ℕ) (f : ℕ→ℝ)
    (hf : ∀ m∈S,0≤f m) : prattEarlyDistinctMoment k S f≤(∑ m∈S,f m)^k := by
  induction k generalizing S with
  | zero => simp [prattEarlyDistinctMoment,prattEarlyDistinctWords,prattEarlyDistinctWordWeight]
  | succ k ih =>
    rw [pratt_early_distinct_moment_succ,pow_succ',Finset.sum_mul]
    apply Finset.sum_le_sum
    intro m hm
    apply mul_le_mul_of_nonneg_left _ (hf m hm)
    apply (ih (S.erase m) (fun q hq=>hf q (Finset.mem_of_mem_erase hq))).trans
    apply pow_le_pow_left₀ (Finset.sum_nonneg (fun q hq=>hf q (Finset.mem_of_mem_erase hq)))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun q hq _=>hf q hq)

#print axioms pratt_early_distinct_moment_lower
#print axioms pratt_early_distinct_moment_upper
end
end Pratt
