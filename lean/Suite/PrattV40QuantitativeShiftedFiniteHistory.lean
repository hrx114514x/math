import Suite.PrattV40QuantitativeActualSmoothChoiceSurj

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

def ShiftChoice (P S : Finset ℕ) (hP : ∀ p∈P,p.Prime) (b : Pratt.PrattFKLState P) :=
  Σ m : S, ↥(Pratt.prattFKLRowFiber P hP b m.val)

def shiftChoiceNext {P S : Finset ℕ} {hP : ∀ p∈P,p.Prime} {b : Pratt.PrattFKLState P}
    (u : ShiftChoice P S hP b) : Pratt.PrattFKLState P := u.2.val

instance {P S : Finset ℕ} {hP : ∀ p∈P,p.Prime} {b : Pratt.PrattFKLState P} :
    Fintype (ShiftChoice P S hP b) := by
  unfold ShiftChoice
  infer_instance

def ShiftHistory (P S : Finset ℕ) (hP : ∀ p∈P,p.Prime) :
    ℕ → Pratt.PrattFKLState P → Type
  | 0, _ => PUnit
  | n+1, b => Σ u : ShiftChoice P S hP b, ShiftHistory P S hP n (shiftChoiceNext u)

noncomputable instance {P S : Finset ℕ} {hP : ∀ p∈P,p.Prime} {n : ℕ} {b : Pratt.PrattFKLState P} :
    Fintype (ShiftHistory P S hP n b) := by
  induction n generalizing b with
  | zero => change Fintype PUnit; infer_instance
  | succ n ih =>
    letI (u : ShiftChoice P S hP b) : Fintype (ShiftHistory P S hP n (shiftChoiceNext u)) := ih
    change Fintype (Σ u : ShiftChoice P S hP b, ShiftHistory P S hP n (shiftChoiceNext u))
    infer_instance

def shiftHistoryWord {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime) :
    (n : ℕ) → (b : Pratt.PrattFKLState P) → ShiftHistory P S hP n b → List ℕ
  | 0, _, _ => []
  | n+1, _, t => t.1.1.val :: shiftHistoryWord hP n (shiftChoiceNext t.1) t.2

def shiftHistoryEndpoint {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime) :
    (n : ℕ) → (b : Pratt.PrattFKLState P) → ShiftHistory P S hP n b → Pratt.PrattFKLState P
  | 0, b, _ => b
  | n+1, _, t => shiftHistoryEndpoint hP n (shiftChoiceNext t.1) t.2

def shiftWordWeight (s : ℝ) (l : List ℕ) : ℝ≥0∞ :=
  (l.map (fun m : ℕ => ENNReal.ofReal ((m:ℝ)^(-s)))).prod

def sourceWordSmooth (P : Finset ℕ) (l : List ℕ) := ∀ m∈l,m.primeFactors⊆P

theorem shiftHistoryWord_mem {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime) :
    ∀ n b (t : ShiftHistory P S hP n b),∀ m∈shiftHistoryWord hP n b t,m∈S := by
  intro n
  induction n with
  | zero => simp [shiftHistoryWord]
  | succ n ih =>
    intro b t m hm
    obtain hm|hm := List.mem_cons.mp hm
    · exact hm ▸ t.1.1.property
    · exact ih _ _ _ hm

theorem shiftHistoryWord_length {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime) :
    ∀ n b (t : ShiftHistory P S hP n b),(shiftHistoryWord hP n b t).length=n := by
  intro n
  induction n with
  | zero => simp [shiftHistoryWord]
  | succ n ih => intro b t; simp [shiftHistoryWord,ih]

theorem source_shiftChoice_of_smooth {P S : Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (hS : ∀ m∈S,2≤m)
    (b : Pratt.PrattFKLState P) (u : ShiftChoice P S hP b)
    (hSmooth : u.1.val.primeFactors⊆P) :
    ∃ v : SmoothChoice P hP b, smoothChoiceMultiplier v=u.1.val ∧
      smoothChoiceNext v=shiftChoiceNext u := by
  exact source_actualSmoothChoice_exists hP b (shiftChoiceNext u) u.1.val
    (by linarith [hS _ u.1.property])
    ((Pratt.pratt_fkl_row_fiber_mem P hP b _ _).mp u.2.property) hSmooth

#print axioms source_shiftChoice_of_smooth
end
end QuantitativePratt
