import Suite.PrattV40QuantitativeActualUnrestrictedMass

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators ENNReal
noncomputable section

def SourceUnrestrictedShiftChoice (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) (b : Pratt.PrattFKLState P) :=
  Σ m : {m : ℕ // 2≤m}, ↥(Pratt.prattFKLRowFiber P hP b m.val)

def SourceUnrestrictedShiftHistory (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) :
    ℕ→Pratt.PrattFKLState P→Type
  | 0,_ => PUnit
  | n+1,b => Σ u : SourceUnrestrictedShiftChoice P hP b,
      SourceUnrestrictedShiftHistory P hP n u.2.val

def sourceUnrestrictedShiftWord {P : Finset ℕ} (hP : ∀ p∈P,p.Prime) :
    (n : ℕ)→(b : Pratt.PrattFKLState P)→SourceUnrestrictedShiftHistory P hP n b→List ℕ
  | 0,_,_ => []
  | n+1,_,t => t.1.1.val :: sourceUnrestrictedShiftWord hP n t.1.2.val t.2

theorem sourceUnrestrictedShiftWord_ge_two {P : Finset ℕ} (hP : ∀ p∈P,p.Prime) :
    ∀ n b (t : SourceUnrestrictedShiftHistory P hP n b), ∀ m∈sourceUnrestrictedShiftWord hP n b t,2≤m := by
  intro n
  induction n with
  | zero => simp [sourceUnrestrictedShiftWord]
  | succ n ih =>
    intro b t m hm
    rcases List.mem_cons.mp hm with h|h
    · exact h ▸ t.1.1.property
    · exact ih _ _ _ h

def sourceUnrestrictedShiftRestrict {P : Finset ℕ} (hP : ∀ p∈P,p.Prime) (S : Finset ℕ) :
    (n : ℕ)→(b : Pratt.PrattFKLState P)→(t : SourceUnrestrictedShiftHistory P hP n b)→
    (∀ m∈sourceUnrestrictedShiftWord hP n b t,m∈S)→ShiftHistory P S hP n b
  | 0,_,_,_ => PUnit.unit
  | n+1,_,t,H => ⟨⟨⟨t.1.1.val,H _ List.mem_cons_self⟩,t.1.2⟩,
      sourceUnrestrictedShiftRestrict hP S n t.1.2.val t.2 (fun m hm=>H m (List.mem_cons_of_mem _ hm))⟩

def sourceUnrestrictedShiftForget {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime) (hS : ∀ m∈S,2≤m) :
    (n : ℕ)→(b : Pratt.PrattFKLState P)→ShiftHistory P S hP n b→SourceUnrestrictedShiftHistory P hP n b
  | 0,_,_ => PUnit.unit
  | n+1,_,t => ⟨⟨⟨t.1.1.val,hS _ t.1.1.property⟩,t.1.2⟩,
      sourceUnrestrictedShiftForget hP hS n t.1.2.val t.2⟩

theorem source_unrestricted_shift_restriction_leftInverse {P S : Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (hS : ∀ m∈S,2≤m) :
    ∀ n b (t : SourceUnrestrictedShiftHistory P hP n b) (H : ∀ m∈sourceUnrestrictedShiftWord hP n b t,m∈S),
      sourceUnrestrictedShiftForget hP hS n b (sourceUnrestrictedShiftRestrict hP S n b t H)=t := by
  intro n
  induction n with
  | zero => intro b t H; cases t; rfl
  | succ n ih =>
    intro b t H
    rcases t with ⟨⟨⟨m,hm⟩,a⟩,t⟩
    let u : SourceUnrestrictedShiftChoice P hP b := ⟨⟨m,hm⟩,a⟩
    change (@Sigma.mk (SourceUnrestrictedShiftChoice P hP b) (fun z=>SourceUnrestrictedShiftHistory P hP n z.2.val)
      u (sourceUnrestrictedShiftForget hP hS n _ (sourceUnrestrictedShiftRestrict hP S n _ t _))) =
      (@Sigma.mk (SourceUnrestrictedShiftChoice P hP b) (fun z=>SourceUnrestrictedShiftHistory P hP n z.2.val) u t)
    rw [ih]

theorem source_unrestricted_shift_restriction_word {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime) :
    ∀ n b (t : SourceUnrestrictedShiftHistory P hP n b) (H : ∀ m∈sourceUnrestrictedShiftWord hP n b t,m∈S),
      shiftHistoryWord hP n b (sourceUnrestrictedShiftRestrict hP S n b t H)=sourceUnrestrictedShiftWord hP n b t := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro b t H
    exact congrArg (List.cons t.1.1.val) (ih _ _ _)

/-- Section 7 on the actual unbounded alphabet of all eligible
multipliers. Every finite cylinder slices injectively into a single
finite-alphabet model, with all word probabilities preserved. -/
theorem source_unrestricted_countable_cheap_mass :
    ∃ c₃ γ : ℝ,0<c₃ ∧ 0<γ ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) [Fintype (Pratt.PrattFKLState P)],
      sourceAllPrimesThrough P T→∀ h : ℕ,T≤h→∀ b : Pratt.PrattFKLState P,
      let R := Real.log T
      let s := 1+4*Real.log R/R
      (∑' t : SourceUnrestrictedShiftHistory P hP h b,
        if sourceFullWordLog (sourceUnrestrictedShiftWord hP h b t)≤c₃*Real.exp (γ*(sourceLogStar T:ℝ))*h
        then shiftWordWeight s (sourceUnrestrictedShiftWord hP h b t) else 0)≤
          ENNReal.ofReal (Real.exp (-((h:ℝ)/(44*R^(1/4:ℝ))))) := by
  obtain ⟨c₃,γ,hc₃,hγ,H⟩ := source_unrestricted_mass_actual
  refine ⟨c₃,γ,hc₃,hγ,?_⟩
  filter_upwards [H] with T H
  intro P hP inst hPT h hh b R s
  let E (w : List ℕ) := sourceFullWordLog w≤c₃*Real.exp (γ*(sourceLogStar T:ℝ))*h
  let g (w : List ℕ) := if E w then shiftWordWeight s w else 0
  change (∑' t : SourceUnrestrictedShiftHistory P hP h b,g (sourceUnrestrictedShiftWord hP h b t))≤_
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  let S := F.biUnion (fun t=>(sourceUnrestrictedShiftWord hP h b t).toFinset)
  have hS (m : ℕ) (hm : m∈S) : 2≤m := by
    obtain ⟨t,ht,hm⟩:=Finset.mem_biUnion.mp hm
    exact sourceUnrestrictedShiftWord_ge_two hP h b t m (List.mem_toFinset.mp hm)
  let restrict (t : F) := sourceUnrestrictedShiftRestrict hP S h b t.val
    (fun m hm=>Finset.mem_biUnion.mpr ⟨t.val,t.property,List.mem_toFinset.mpr hm⟩)
  have hI : Function.Injective restrict := by
    intro u v he
    apply Subtype.ext
    have HH := congrArg (sourceUnrestrictedShiftForget hP hS h b) he
    simpa only [restrict,source_unrestricted_shift_restriction_leftInverse] using HH
  calc
    _ = ∑ t : F,g (sourceUnrestrictedShiftWord hP h b t.val) := (Finset.sum_coe_sort _ _).symm
    _ = ∑ t : F,g (shiftHistoryWord hP h b (restrict t)) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [source_unrestricted_shift_restriction_word]
    _ = ∑ t∈Finset.univ.image restrict,g (shiftHistoryWord hP h b t) :=
      by rw [Finset.sum_image (fun u _ v _ he=>hI he)]
    _ ≤ ∑ t : ShiftHistory P S hP h b,g (shiftHistoryWord hP h b t) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := H P S hP hPT hS h hh b

#print axioms source_unrestricted_countable_cheap_mass
end
end QuantitativePratt
