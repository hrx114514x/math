import Suite.PrattResumePrimeWordInjective
import Suite.PrattResumeTriePrefixes
import Suite.PrattResumePathCoefficients
import Mathlib.Data.Fintype.Option

namespace Pratt
noncomputable section
set_option maxHeartbeats 1200000

def prattTinyTreeFormIndex (T : PrattLabelledForest) :
    Option {p : List ℕ // p∈T.prefixWords} ≃ Fin (T.prefixWords.card+1) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_option,Fintype.card_coe])

def prattTinyTreePrefix (T : PrattLabelledForest) (i : Fin (T.prefixWords.card+1)) : List ℕ :=
  ((prattTinyTreeFormIndex T).symm i).elim [] Subtype.val

theorem pratt_tiny_tree_prefix_injective (T : PrattLabelledForest) :
    Function.Injective (prattTinyTreePrefix T) := by
  intro i j H
  let F := (prattTinyTreeFormIndex T).symm
  apply F.injective
  change (F i).elim [] Subtype.val=(F j).elim [] Subtype.val at H
  cases E : F i with
  | none =>
    cases E' : F j with
    | none => rfl
    | some v =>
      rw [E,E'] at H
      have hn := ((T.prefix_words_exact v.val).mp v.prop).1
      exact (hn H.symm).elim
  | some u =>
    cases E' : F j with
    | none =>
      rw [E,E'] at H
      have hn := ((T.prefix_words_exact u.val).mp u.prop).1
      exact (hn H).elim
    | some v =>
      rw [E,E'] at H
      exact congrArg some (Subtype.ext H)

theorem pratt_tiny_tree_prefix_of_leaf (T : PrattLabelledForest)
    (i : Fin (T.prefixWords.card+1)) :
    prattTinyTreePrefix T i=[] ∨ ∃ w∈T.leafWords, prattTinyTreePrefix T i <+: w := by
  unfold prattTinyTreePrefix
  cases E : (prattTinyTreeFormIndex T).symm i with
  | none => exact Or.inl rfl
  | some v =>
    exact Or.inr (((T.prefix_words_exact v.val).mp v.prop).2)

/-- Actual affine forms of the canonical shape are prime, positive, and
    pairwise nonproportional whenever the true leaf words are realized
    in the quadratic window. This supplies all j+1 forms, root included. -/
theorem pratt_tiny_tree_affine_realized (Q q : ℕ) (T : PrattLabelledForest)
    (hq : q.Prime) (hQ : Q<q) (hq₂ : q≤Q*Q)
    (hM : ∀ w∈T.leafWords,∀ m∈w,0<m)
    (hWin : ∀ w∈T.leafWords,∀ n ≤ w.length,Q<readPrimePath q (w.take n) ∧
      readPrimePath q (w.take n)≤Q*Q ∧ (readPrimePath q (w.take n)).Prime)
    (hL : 0≤Real.log (Q:ℝ))
    (hCoeff : ∀ w∈T.leafWords,∀ n ≤ w.length,
      ((primePathForm (w.take n)).1:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧
      ((primePathForm (w.take n)).2:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3)) :
    let a (i : Fin (T.prefixWords.card+1)) := (primePathForm (prattTinyTreePrefix T i)).1
    let b (i : Fin (T.prefixWords.card+1)) := (primePathForm (prattTinyTreePrefix T i)).2
    (∀ i,0<a i) ∧ (∀ i,(a i*q+b i).Prime) ∧
    (∀ i j,i≠j→a i*b j≠a j*b i) ∧
    (∀ i,(a i:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧ (b i:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3)) := by
  dsimp only
  let u := prattTinyTreePrefix T
  have info (i : Fin (T.prefixWords.card+1)) :
      (∀ m∈u i,0<m) ∧ (readPrimePath q (u i)).Prime ∧
      LabelledRoute (lowWindowPrimeLink Q) q (readPrimePath q (u i)) (primePathTrace q (u i)) ∧
      ((primePathForm (u i)).1:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧
      ((primePathForm (u i)).2:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) := by
    rcases pratt_tiny_tree_prefix_of_leaf T i with E|⟨w,hw,hp⟩
    · change u i=[] at E
      rw [E]
      exact ⟨(by simp),hq,LabelledRoute.empty,by
        simp [primePathForm,Real.one_le_exp (pow_nonneg hL _),(Real.exp_pos _).le]⟩
    · change u i <+: w at hp
      obtain ⟨s,E⟩ := hp
      have EI : w.take (u i).length=u i := by rw [←E,List.take_left]
      have hLen : (u i).length≤w.length := by rw [←E,List.length_append]; omega
      have HP : ∀ m∈u i,0<m := fun m hm=>hM w hw m (by rw [←E]; exact List.mem_append_left _ hm)
      have HC : ∀ n ≤ (u i).length,Q<readPrimePath q ((u i).take n) ∧
          readPrimePath q ((u i).take n)≤Q*Q ∧ (readPrimePath q ((u i).take n)).Prime := by
        intro n hn
        rw [←EI,List.take_take,Nat.min_eq_left hn]
        exact hWin w hw n (hn.trans hLen)
      have H' := hWin w hw (u i).length hLen
      have H'' := hCoeff w hw (u i).length hLen
      rw [EI] at H' H''
      exact ⟨HP,H'.2.2,primePath_word_actual_route Q q (u i) HC HP,H''⟩
  refine ⟨fun i=>primePathForm_positive _ (info i).1,?_,?_,fun i=>(info i).2.2.2⟩
  · intro i
    simpa only [← primePathForm_read] using (info i).2.1
  · intro i j H
    apply primePathForm_nonproportional_of_prime_values _ _ q (info i).1 (info j).1
      (info i).2.1 (info j).2.1 _ hq.two_le
    intro E
    exact H (pratt_tiny_tree_prefix_injective T
      (pratt_actual_prime_words_endpoint_injective Q q _ _ hq.pos
        (info i).2.2.1 (info j).2.2.1 E))

#print axioms pratt_tiny_tree_affine_realized
end
end Pratt
