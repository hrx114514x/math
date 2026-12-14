import Suite.PrattV40QuantitativeInfiniteActualTraceProjection

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

def sourceInfiniteHistory_project {P : Finset ℕ} (hP : ∀ p∈P,p.Prime) :
    (n : ℕ)→(b : SourceInfiniteState)→SourceInfiniteSmoothHistory P n b →
    SmoothHistory P hP n (sourceInfiniteAtCutoff hP b)
  | 0,_,_ => PUnit.unit
  | n+1,b,t => ⟨sourceInfiniteChoice_project hP b t.1,
      (sourceInfiniteChoice_project_next hP b t.1).symm ▸
        sourceInfiniteHistory_project hP n t.1.val.next t.2⟩

theorem sourceInfiniteHistory_project_word {P : Finset ℕ} (hP : ∀ p∈P,p.Prime) :
    ∀ n b (t : SourceInfiniteSmoothHistory P n b),
      smoothHistoryWord hP n (sourceInfiniteAtCutoff hP b) (sourceInfiniteHistory_project hP n b t) =
      sourceInfiniteSmoothWord n b t := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro b t
    change smoothChoiceMultiplier (sourceInfiniteChoice_project hP b t.1) ::
        smoothHistoryWord hP n (smoothChoiceNext (sourceInfiniteChoice_project hP b t.1))
          ((sourceInfiniteChoice_project_next hP b t.1).symm ▸
            sourceInfiniteHistory_project hP n t.1.val.next t.2) =
      t.1.val.m :: sourceInfiniteSmoothWord n t.1.val.next t.2
    rw [sourceInfiniteChoice_project_word]
    congr 1
    have H {a b : Pratt.PrattFKLState P} (he : a=b) (r : SmoothHistory P hP n b) :
        smoothHistoryWord hP n a (he.symm ▸ r)=smoothHistoryWord hP n b r := by
      cases he
      rfl
    exact (H (sourceInfiniteChoice_project_next hP b t.1) _).trans (ih _ t.2)

theorem sourceInfiniteHistory_project_injective {P : Finset ℕ} (hP : ∀ p∈P,p.Prime) :
    ∀ n b,Function.Injective (sourceInfiniteHistory_project hP n b) := by
  intro n
  induction n with
  | zero =>
    intro b u v _
    cases u
    cases v
    rfl
  | succ n ih =>
    intro b u v he
    rcases u with ⟨p,u⟩
    rcases v with ⟨q,v⟩
    have hf := congrArg Sigma.fst he
    have hpq : p=q := sourceInfiniteChoice_project_injective hP b hf
    subst q
    let b₀ := smoothChoiceNext (sourceInfiniteChoice_project hP b p)
    let b₁ := sourceInfiniteAtCutoff hP p.val.next
    let H : b₀=b₁ := sourceInfiniteChoice_project_next hP b p
    let f (x : SmoothHistory P hP n b₁) : SmoothHistory P hP n b₀ := H.symm ▸ x
    have hI : Function.Injective f := by
      have hC {a b : Pratt.PrattFKLState P} (h : a=b) :
          Function.Injective (fun x : SmoothHistory P hP n b=> h.symm ▸ x) := by
        cases h
        exact fun a b h=>h
      exact hC H
    have hTail : f (sourceInfiniteHistory_project hP n p.val.next u) =
        f (sourceInfiniteHistory_project hP n p.val.next v) := by
      change (@Sigma.mk (SmoothChoice P hP (sourceInfiniteAtCutoff hP b))
        (fun z=>SmoothHistory P hP n (smoothChoiceNext z)) (sourceInfiniteChoice_project hP b p) (f _)) =
        (@Sigma.mk (SmoothChoice P hP (sourceInfiniteAtCutoff hP b))
        (fun z=>SmoothHistory P hP n (smoothChoiceNext z)) (sourceInfiniteChoice_project hP b p) (f _)) at he
      exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
    have hu : u=v := ih _ (hI hTail)
    rw [hu]

def sourceInfiniteWordProbability (l : List ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1/(Pratt.wordMultiplier l:ℝ))

theorem sourceInfiniteSmoothDeficientMass {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (n : ℕ) (b : SourceInfiniteState) (E : List ℕ→Prop) :
    (∑' t : SourceInfiniteSmoothHistory P n b,
      if E (sourceInfiniteSmoothWord n b t) then sourceInfiniteWordProbability (sourceInfiniteSmoothWord n b t) else 0) ≤
    ∑' t : SmoothHistory P hP n (sourceInfiniteAtCutoff hP b),
      if E (smoothHistoryWord hP n (sourceInfiniteAtCutoff hP b) t)
      then smoothHistoryWeight hP n (sourceInfiniteAtCutoff hP b) t else 0 := by
  let f := sourceInfiniteHistory_project hP n b
  let g (t : SmoothHistory P hP n (sourceInfiniteAtCutoff hP b)) :=
    if E (smoothHistoryWord hP n (sourceInfiniteAtCutoff hP b) t)
    then smoothHistoryWeight hP n (sourceInfiniteAtCutoff hP b) t else 0
  have he (t : SourceInfiniteSmoothHistory P n b) :
      (if E (sourceInfiniteSmoothWord n b t)
      then sourceInfiniteWordProbability (sourceInfiniteSmoothWord n b t) else 0)=g (f t) := by
    dsimp [g,f]
    rw [smoothHistoryWeight_eq_reciprocal,sourceInfiniteHistory_project_word]
    rfl
  simp_rw [he]
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  calc
    _ = ∑ u∈F.image f,g u := (Finset.sum_image (fun a _ b _ he=>sourceInfiniteHistory_project_injective hP n _ he)).symm
    _ ≤ _ := ENNReal.sum_le_tsum _

#print axioms sourceInfiniteSmoothDeficientMass
end
end QuantitativePratt
