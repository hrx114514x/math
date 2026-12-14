import Suite.PrattResumeLabelDepthOrderedSamplingWeight
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2200000

variable {α : Type*} [Fintype α] [DecidableEq α]

def prattUnchosenTuples (S : Finset α) (k : ℕ) : Finset (Fin k→α) :=
  Finset.univ.filter (fun f=>Function.Injective f ∧ ∀ i,f i∈S)

def prattOrderedRemainingWeight (w : α→ℝ) (r : ℝ) {k : ℕ} (f : Fin k→α) : ℝ :=
  ∏ i,w (f i)/(r-∑ j∈(Finset.univ : Finset (Fin k)).filter (fun j => j < i),w (f j))

theorem pratt_remaining_weight_cons (w : α→ℝ) (r : ℝ) {k : ℕ} (a : α) (f : Fin k→α) :
    prattOrderedRemainingWeight w r (Fin.cons a f : Fin (k+1)→α)=
    (w a/r)*prattOrderedRemainingWeight w (r-w a) f := by
  unfold prattOrderedRemainingWeight
  rw [Fin.prod_univ_succ]
  congr 1
  · simp [Finset.sum_filter]
  · apply Finset.prod_congr rfl
    intro i hi
    have h : (∑ j∈(Finset.univ : Finset (Fin (k+1))).filter (fun j => j < i.succ),
                  w ((Fin.cons a f : Fin (k+1)→α) j)) =
              w a+∑ j∈(Finset.univ : Finset (Fin k)).filter (fun j => j < i),w (f j) := by
      simp only [Finset.sum_filter]
      rw [Fin.sum_univ_succ]
      simp
    rw [h,Fin.cons_succ]
    congr 1
    ring

theorem pratt_unchosen_cons_iff (S : Finset α) {k : ℕ} (a : α) (f : Fin k→α) :
    (Fin.cons a f : Fin (k+1)→α)∈prattUnchosenTuples S (k+1) ↔
      a∈S ∧ f∈prattUnchosenTuples (S.erase a) k := by
  simp only [prattUnchosenTuples,Finset.mem_filter,Finset.mem_univ,true_and,Fin.cons_injective_iff]
  constructor
  · rintro ⟨⟨ha,hf⟩,hS⟩
    refine ⟨by simpa only [Fin.cons_zero] using hS 0,hf,fun i=>?_⟩
    refine Finset.mem_erase.mpr ⟨fun h=>ha ⟨i,h⟩,?_⟩
    simpa only [Fin.cons_succ] using hS i.succ
  · rintro ⟨ha,hf,hS⟩
    refine ⟨⟨fun h=>?_,hf⟩,?_⟩
    · obtain ⟨i,hi⟩ := h
      exact (Finset.mem_erase.mp (hS i)).1 hi
    · intro i
      refine Fin.cases (motive:=fun j=> (Fin.cons a f : Fin (k+1)→α) j∈S) ?_ (fun j=>?_) i
      · simpa only [Fin.cons_zero] using ha
      · simpa only [Fin.cons_succ] using (Finset.mem_erase.mp (hS j)).2

theorem pratt_remaining_weight_sum_cons (S : Finset α) (w : α→ℝ) (r : ℝ) (k : ℕ) :
    (∑ f∈prattUnchosenTuples S (k+1),prattOrderedRemainingWeight w r f)=
      ∑ a∈S,(w a/r)*(∑ f∈prattUnchosenTuples (S.erase a) k,
        prattOrderedRemainingWeight w (r-w a) f) := by
  let L (f : Fin (k+1)→α) := if f∈prattUnchosenTuples S (k+1) then prattOrderedRemainingWeight w r f else 0
  calc
    _ = ∑ f,L f := by simp only [L,prattUnchosenTuples,Finset.sum_filter,Finset.mem_filter,
          Finset.mem_univ,true_and]
    _ = ∑ z : α×(Fin k→α),L (Fin.cons z.1 z.2) := by
      symm
      exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1)=>α)) _ _ (fun _=>rfl)
    _ = ∑ a : α, if a∈S then (w a/r)*(∑ f∈prattUnchosenTuples (S.erase a) k,
          prattOrderedRemainingWeight w (r-w a) f) else 0 := by
      rw [Fintype.sum_prod_type]
      simp only [L,pratt_unchosen_cons_iff,pratt_remaining_weight_cons]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases h : a∈S
      · simp only [h,true_and,if_true,Finset.mul_sum]
        simp only [prattUnchosenTuples,Finset.sum_filter,Finset.mem_filter,Finset.mem_univ,true_and]
      · simp [h]
    _ = _ := by
      rw [←Finset.sum_filter]
      have he : Finset.univ.filter (fun a : α=>a∈S)=S := by ext a; simp
      rw [he]

theorem pratt_remaining_weight_subprob (w : α→ℝ) :
    ∀ (k : ℕ) (S : Finset α) (r : ℝ), 0≤r →
      (∀ a∈S,0≤w a) → (∑ a∈S,w a)≤r →
      (∀ f∈prattUnchosenTuples S k,0≤prattOrderedRemainingWeight w r f) ∧
        (∑ f∈prattUnchosenTuples S k,prattOrderedRemainingWeight w r f)≤1 := by
  intro k
  induction k with
  | zero =>
    intro S r hr hw hsum
    have hS : prattUnchosenTuples S 0=Finset.univ := by
      ext f
      simp [prattUnchosenTuples,Function.Injective]
    rw [hS]
    simp [prattOrderedRemainingWeight]
  | succ k ih =>
    intro S r hr hw hsum
    have hTail (a : α) (ha : a∈S) :
        (∀ f∈prattUnchosenTuples (S.erase a) k,0≤prattOrderedRemainingWeight w (r-w a) f) ∧
          (∑ f∈prattUnchosenTuples (S.erase a) k,prattOrderedRemainingWeight w (r-w a) f)≤1 := by
      have hN (x : α) (hx : x∈S.erase a) := hw x (Finset.mem_erase.mp hx).2
      have hB : (∑ x∈S.erase a,w x)≤r-w a := by
        have hE := Finset.sum_erase_add S w ha
        linarith only [hE,hsum]
      exact ih _ _ ((Finset.sum_nonneg hN).trans hB) hN hB
    constructor
    · intro f hf
      let a := f 0
      let g : Fin k→α := fun i=>f i.succ
      have he : (Fin.cons a g : Fin (k+1)→α)=f := Fin.cons_self_tail f
      have hf' := (pratt_unchosen_cons_iff S a g).mp (he.symm ▸ hf)
      rw [←he,pratt_remaining_weight_cons]
      exact mul_nonneg (div_nonneg (hw a hf'.1) hr) ((hTail a hf'.1).1 g hf'.2)
    · rw [pratt_remaining_weight_sum_cons]
      calc
        _ ≤ ∑ a∈S,(w a/r) := by
          exact Finset.sum_le_sum (fun a ha=>by
            simpa only [mul_one] using
              (mul_le_mul_of_nonneg_left (hTail a ha).2 (div_nonneg (hw a ha) hr)))
        _ ≤ 1 := by
          rw [←Finset.sum_div]
          rcases eq_or_lt_of_le hr with h|h
          · rw [←h,div_zero]; norm_num
          · exact (div_le_one h).mpr hsum

theorem pratt_label_depth_actual_ordered_sampling_subprob
    (u : ℝ) (hu : 0<u) (p : ℕ) (hp : p∈prattLabelExpPrimeCut u) (k : ℕ) :
    let Q := prattLabelExpPrimeCut u
    let T := (prattPrimeTupleDistinct Q k).filter
      (fun f : PrattPrimeTuple Q k=>∀ i,(f i).val∈children p)
    (∀ f∈T,0≤prattLabelTupleSamplingWeight u f) ∧
      (∑ f∈T,prattLabelTupleSamplingWeight u f)≤1 := by
  intro Q T
  let A := {q : ℕ // q∈Q}
  let S : Finset A := Finset.univ.filter (fun a=>a.val∈children p)
  let w (a : A) := prattLabelChildMass u a.val
  obtain ⟨hpI,hpP⟩ := Finset.mem_filter.mp hp
  have h₀ : 0<(p:ℝ) := by exact_mod_cast hpP.pos
  have hE : (p:ℝ)≤Real.exp u :=
    (Nat.le_floor_iff (Real.exp_pos u).le).mp (Finset.mem_Icc.mp hpI).2
  have hUp : Real.log (p:ℝ)≤u := (Real.log_le_log h₀ hE).trans_eq (Real.log_exp _)
  have hP := pratt_label_depth_actual_child_subprobability p hpP u hu hUp
  have hS (a : A) (ha : a∈S) : a.val∈children p := (Finset.mem_filter.mp ha).2
  have hB : (∑ a∈S,w a)≤1 := by
    have hR : S.image Subtype.val⊆children p := by
      intro j hj
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
      exact hS a ha
    calc
      _ = ∑ a∈S.image Subtype.val,prattLabelChildMass u a := by
        rw [Finset.sum_image (fun a _ b _ h=>Subtype.val_injective h)]
      _ ≤ ∑ a∈children p,prattLabelChildMass u a :=
        Finset.sum_le_sum_of_subset_of_nonneg hR (fun a ha _=>(hP.1 a ha).le)
      _ ≤ 1 := hP.2
  have hEq : T=prattUnchosenTuples S k := by
    ext f
    simp [T,S,prattUnchosenTuples,prattPrimeTupleDistinct]
  have hW (f : PrattPrimeTuple Q k) :
      prattLabelTupleSamplingWeight u f=prattOrderedRemainingWeight w 1 f := rfl
  rw [hEq]
  simp only [hW]
  exact pratt_remaining_weight_subprob w k S 1 (by norm_num) (fun a ha=>(hP.1 a.val (hS a ha)).le) hB

#print axioms pratt_label_depth_actual_ordered_sampling_subprob
#print axioms pratt_remaining_weight_subprob
end
end Pratt
