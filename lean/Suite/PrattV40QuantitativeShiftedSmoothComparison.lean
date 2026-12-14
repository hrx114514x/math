import Suite.PrattV40QuantitativeShiftedFiniteHistory

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

def shiftHistoryStates {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime) :
    (n : ℕ) → (b : Pratt.PrattFKLState P) → ShiftHistory P S hP n b → List (Pratt.PrattFKLState P)
  | 0, b, _ => [b]
  | n+1, b, t => b :: shiftHistoryStates hP n (shiftChoiceNext t.1) t.2

theorem shiftHistoryStates_head {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (n : ℕ) (b : Pratt.PrattFKLState P) (u : ShiftHistory P S hP n b) :
    (shiftHistoryStates hP n b u).head?=some b := by cases n <;> rfl

theorem source_shiftTrace_injective {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime) :
    ∀ n b,Function.Injective (fun u : ShiftHistory P S hP n b =>
      (shiftHistoryWord hP n b u,shiftHistoryStates hP n b u)) := by
  intro n
  induction n with
  | zero => intro b u v _; cases u; cases v; rfl
  | succ n ih =>
    intro b u v h
    rcases u with ⟨⟨m,a⟩,u⟩
    rcases v with ⟨⟨k,c⟩,v⟩
    have hw := List.cons.inj (congrArg Prod.fst h)
    have hs := (List.cons.inj (congrArg Prod.snd h)).2
    have he : m=k := Subtype.ext hw.1
    subst k
    have H := congrArg List.head? hs
    rw [shiftHistoryStates_head,shiftHistoryStates_head] at H
    have hd : a=c := Subtype.ext (Option.some.inj H)
    subst c
    have hrev : u=v := ih _ (Prod.ext hw.2 hs)
    rw [hrev]

theorem source_shiftHistory_realized_smooth {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (hS : ∀ m∈S,2≤m) :
    ∀ n b (u : ShiftHistory P S hP n b), sourceWordSmooth P (shiftHistoryWord hP n b u) →
      ∃ v : SmoothHistory P hP n b, smoothHistoryWord hP n b v=shiftHistoryWord hP n b u ∧
        smoothHistoryStates hP n b v=shiftHistoryStates hP n b u := by
  intro n
  induction n with
  | zero => intro b u _; exact ⟨PUnit.unit,rfl,rfl⟩
  | succ n ih =>
    intro b u hu
    obtain ⟨v,hv,hn⟩ := source_shiftChoice_of_smooth hP hS b u.1
      (hu _ List.mem_cons_self)
    obtain ⟨w,hw,hs⟩ := ih (shiftChoiceNext u.1) u.2
      (fun m hm=>hu m (List.mem_cons_of_mem _ hm))
    let w' : SmoothHistory P hP n (smoothChoiceNext v) := hn.symm ▸ w
    have transport {c d : Pratt.PrattFKLState P} (he : c=d) (z : SmoothHistory P hP n d)
        {α : Type} (F : (a : Pratt.PrattFKLState P) → SmoothHistory P hP n a → α) :
        F c (he.symm ▸ z) = F d z := by cases he; rfl
    refine ⟨⟨v,w'⟩,?_,?_⟩
    · change smoothChoiceMultiplier v :: smoothHistoryWord hP n (smoothChoiceNext v) w' =
        u.1.1.val :: shiftHistoryWord hP n (shiftChoiceNext u.1) u.2
      rw [hv]
      congr 1
      exact (transport hn w (smoothHistoryWord hP n)).trans hw
    · change b :: smoothHistoryStates hP n (smoothChoiceNext v) w' =
        b :: shiftHistoryStates hP n (shiftChoiceNext u.1) u.2
      congr 1
      exact (transport hn w (smoothHistoryStates hP n)).trans hs

theorem source_shift_weight_le_smooth {P S : Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (hS : ∀ m∈S,2≤m) (s : ℝ) (hs : 1≤s) :
    ∀ n b (v : SmoothHistory P hP n b),
      (∀ m∈smoothHistoryWord hP n b v,m∈S) →
      shiftWordWeight s (smoothHistoryWord hP n b v)≤smoothHistoryWeight hP n b v := by
  intro n
  induction n with
  | zero => simp [shiftWordWeight,smoothHistoryWeight,smoothHistoryWord]
  | succ n ih =>
    intro b v hV
    change ENNReal.ofReal ((smoothChoiceMultiplier v.1:ℝ)^(-s)) *
      shiftWordWeight s (smoothHistoryWord hP n (smoothChoiceNext v.1) v.2) ≤
      smoothChoiceWeight v.1 * smoothHistoryWeight hP n (smoothChoiceNext v.1) v.2
    apply mul_le_mul'
    · apply ENNReal.ofReal_le_ofReal
      have hm := hS _ (hV _ List.mem_cons_self)
      have H : (1:ℝ)≤smoothChoiceMultiplier v.1 := by exact_mod_cast (show 1≤smoothChoiceMultiplier v.1 by omega)
      change (smoothChoiceMultiplier v.1:ℝ)^(-s) ≤ 1/(smoothChoiceMultiplier v.1:ℝ)
      simpa only [one_div,Real.rpow_neg_one] using
        Real.rpow_le_rpow_of_exponent_le H (show -s≤(-1:ℝ) by linarith)
    · exact ih _ _ (fun m hm => hV m (List.mem_cons_of_mem _ hm))

theorem source_shift_smooth_event_mass {P S : Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (hS : ∀ m∈S,2≤m) (s : ℝ) (hs : 1≤s)
    (n : ℕ) (b : Pratt.PrattFKLState P) (E : List ℕ → Prop) :
    (∑ u : ShiftHistory P S hP n b,
      if sourceWordSmooth P (shiftHistoryWord hP n b u) ∧ E (shiftHistoryWord hP n b u)
      then shiftWordWeight s (shiftHistoryWord hP n b u) else 0) ≤
    ∑' v : SmoothHistory P hP n b,
      if E (smoothHistoryWord hP n b v) then smoothHistoryWeight hP n b v else 0 := by
  classical
  let F := Finset.univ.filter (fun u : ShiftHistory P S hP n b =>
    sourceWordSmooth P (shiftHistoryWord hP n b u) ∧ E (shiftHistoryWord hP n b u))
  have H (u : F) := source_shiftHistory_realized_smooth hP hS n b u.val (Finset.mem_filter.mp u.property).2.1
  let f (u : F) : SmoothHistory P hP n b := (H u).choose
  have HF (u : F) := (H u).choose_spec
  have hI : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    apply source_shiftTrace_injective hP n b
    exact Prod.ext ((HF u).1.symm.trans ((congrArg (smoothHistoryWord hP n b) h).trans (HF v).1))
      ((HF u).2.symm.trans ((congrArg (smoothHistoryStates hP n b) h).trans (HF v).2))
  rw [←Finset.sum_filter]
  calc
    _ = ∑ u : F,shiftWordWeight s (shiftHistoryWord hP n b u.val) := (Finset.sum_coe_sort _ _).symm
    _ ≤ ∑ u : F, if E (smoothHistoryWord hP n b (f u)) then smoothHistoryWeight hP n b (f u) else 0 := by
      apply Finset.sum_le_sum
      intro u _
      have he : E (smoothHistoryWord hP n b (f u)) := by
        rw [(HF u).1]
        exact (Finset.mem_filter.mp u.property).2.2
      rw [if_pos he,←(HF u).1]
      apply source_shift_weight_le_smooth hP hS s hs
      rw [(HF u).1]
      exact shiftHistoryWord_mem hP n b u.val
    _ ≤ _ := by
      let g (v : SmoothHistory P hP n b) :=
        if E (smoothHistoryWord hP n b v) then smoothHistoryWeight hP n b v else 0
      calc
        (∑ u : F,g (f u)) = ∑ v∈Finset.univ.image f,g v :=
          (Finset.sum_image (fun a _ b _ h=>hI h)).symm
        _ ≤ ∑' v,g v := ENNReal.sum_le_tsum _

#print axioms source_shift_smooth_event_mass
end
end QuantitativePratt
