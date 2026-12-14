import Suite.PrattV40QuantitativeActualSmoothChoiceSurj

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

abbrev SourcePrimeIndex := {p : ℕ // p.Prime}
abbrev SourceInfiniteState := (p : SourcePrimeIndex) → (ZMod p.val)ˣ

def sourceInfiniteAtCutoff {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (b : SourceInfiniteState) : Pratt.PrattFKLState P :=
  fun p=>b ⟨p.val,hP p.val p.property⟩

def sourceInfiniteRowMatch (b a : SourceInfiniteState) (m : ℕ) : Prop :=
  ∀ p : SourcePrimeIndex,(m:ZMod p.val)*(a p:ZMod p.val)+1=(b p:ZMod p.val)

theorem sourceInfiniteRowMatch_projects {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (b a : SourceInfiniteState) (m : ℕ) (h : sourceInfiniteRowMatch b a m) :
    Pratt.prattFKLRowMatch P (sourceInfiniteAtCutoff hP b) (sourceInfiniteAtCutoff hP a) m := by
  intro p
  simpa only [mul_comm] using h ⟨p.val,hP p.val p.property⟩

theorem sourceInfiniteRow_proj_injective_for_smooth_multiplier {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (m : ℕ) (hm : m≠0) (hSmooth : m.primeFactors⊆P)
    (b a a' : SourceInfiniteState)
    (h : sourceInfiniteRowMatch b a m) (h' : sourceInfiniteRowMatch b a' m)
    (he : sourceInfiniteAtCutoff hP a=sourceInfiniteAtCutoff hP a') : a=a' := by
  funext p
  by_cases hp : p.val∈P
  · exact congrFun he ⟨p.val,hp⟩
  · have hd : ¬p.val∣m := fun hd=>hp (hSmooth (Nat.mem_primeFactors.mpr ⟨p.property,hd,hm⟩))
    have h0 : (m:ZMod p.val)≠0 := fun he=>hd ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp he)
    letI : Fact p.val.Prime := ⟨p.property⟩
    have HH := add_right_cancel ((h p).trans (h' p).symm)
    exact Units.ext (mul_left_cancel₀ h0 HH)

structure SourceInfiniteChoice (b : SourceInfiniteState) where
  m : ℕ
  pos : 0<m
  next : SourceInfiniteState
  valid : sourceInfiniteRowMatch b next m

/-- A multiplier is eligible exactly on its literal dividing coordinates. -/
theorem source_infinite_choice_radical_iff {b : SourceInfiniteState}
    (u : SourceInfiniteChoice b) (p : SourcePrimeIndex) :
    p.val∣u.m ↔ b p=1 := by
  constructor
  · intro hd
    have H := u.valid p
    rw [(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hd,zero_mul,zero_add] at H
    exact Units.ext H.symm
  · intro hb
    have H := u.valid p
    rw [hb,Units.val_one] at H
    have hz : (u.m:ZMod p.val)*(u.next p:ZMod p.val)=0 :=
      add_right_cancel (show (u.m:ZMod p.val)*(u.next p:ZMod p.val)+1=0+1 by
        simpa only [zero_add] using H)
    letI : Fact p.val.Prime := ⟨p.property⟩
    have hm := (mul_eq_zero.mp hz).resolve_right (Units.ne_zero _)
    exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hm

/-- Actual all-prime words that keep all their multipliers in the
finite cutoff, not an auxiliary or postulated finite-law projection. -/
def SourceInfiniteSmoothHistory (P : Finset ℕ) :
    ℕ→SourceInfiniteState→Type
  | 0,_ => PUnit
  | n+1,b => Σ u : {u : SourceInfiniteChoice b // u.m.primeFactors⊆P},
      SourceInfiniteSmoothHistory P n u.val.next

def sourceInfiniteSmoothWord {P : Finset ℕ} :
    (n : ℕ)→(b : SourceInfiniteState)→SourceInfiniteSmoothHistory P n b→List ℕ
  | 0,_,_ => []
  | n+1,_,t => t.1.val.m :: sourceInfiniteSmoothWord n t.1.val.next t.2

theorem sourceInfiniteChoice_project_exists {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (b : SourceInfiniteState) (u : {u : SourceInfiniteChoice b // u.m.primeFactors⊆P}) :
    ∃ v : SmoothChoice P hP (sourceInfiniteAtCutoff hP b),
      smoothChoiceMultiplier v=u.val.m ∧ smoothChoiceNext v=sourceInfiniteAtCutoff hP u.val.next :=
  source_actualSmoothChoice_exists hP _ _ _ u.val.pos
    (sourceInfiniteRowMatch_projects hP _ _ _ u.val.valid) u.property

def sourceInfiniteChoice_project {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (b : SourceInfiniteState) (u : {u : SourceInfiniteChoice b // u.m.primeFactors⊆P}) :
    SmoothChoice P hP (sourceInfiniteAtCutoff hP b) :=
  (sourceInfiniteChoice_project_exists hP b u).choose

theorem sourceInfiniteChoice_project_word {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (b : SourceInfiniteState) (u : {u : SourceInfiniteChoice b // u.m.primeFactors⊆P}) :
    smoothChoiceMultiplier (sourceInfiniteChoice_project hP b u)=u.val.m :=
  (sourceInfiniteChoice_project_exists hP b u).choose_spec.1

theorem sourceInfiniteChoice_project_next {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (b : SourceInfiniteState) (u : {u : SourceInfiniteChoice b // u.m.primeFactors⊆P}) :
    smoothChoiceNext (sourceInfiniteChoice_project hP b u)=sourceInfiniteAtCutoff hP u.val.next :=
  (sourceInfiniteChoice_project_exists hP b u).choose_spec.2

theorem sourceInfiniteChoice_project_injective {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (b : SourceInfiniteState) : Function.Injective (sourceInfiniteChoice_project hP b) := by
  intro u v h
  have hm := congrArg smoothChoiceMultiplier h
  have ha := congrArg smoothChoiceNext h
  rw [sourceInfiniteChoice_project_word,sourceInfiniteChoice_project_word] at hm
  rw [sourceInfiniteChoice_project_next,sourceInfiniteChoice_project_next] at ha
  apply Subtype.ext
  rcases u with ⟨⟨m,hm0,a,hR⟩,hSupp⟩
  rcases v with ⟨⟨m',hm0',a',hR'⟩,hSupp'⟩
  change m=m' at hm
  subst m'
  have ht := sourceInfiniteRow_proj_injective_for_smooth_multiplier hP m hm0.ne' hSupp b a a' hR hR' ha
  subst a'
  rfl

#print axioms sourceInfiniteChoice_project_injective
end
end QuantitativePratt
