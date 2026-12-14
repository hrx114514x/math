import Suite.PrattV40QuantitativeTraceMass

namespace QuantitativePratt
open scoped BigOperators

def projectPrimeState {P L : Finset ℕ} (hLP : L ⊆ P) (b : P → ℕ) (p : L) : ℕ :=
  b ⟨p.val,hLP p.property⟩

theorem projectNormalizedTrace {P L : Finset ℕ} (hLP : L ⊆ P)
    {w : List ℕ} {z : P → ℕ} {t : List (P → ℕ)} (h : NormalizedTrace P w z t) :
    NormalizedTrace L w (projectPrimeState hLP z) (t.map (projectPrimeState hLP)) := by
  induction h with
  | nil z => exact NormalizedTrace.nil (projectPrimeState hLP z)
  | @cons w z tail m a q ha step next ih =>
    exact NormalizedTrace.cons m (projectPrimeState hLP a) (projectPrimeState hLP q)
      (fun p => ha ⟨p.val,hLP p.property⟩) (fun p => step ⟨p.val,hLP p.property⟩) ih

theorem low_endpoint_injective_fixed_start_word {P L : Finset ℕ} (hLP : L ⊆ P)
    (hP : ∀ p : P, p.val.Prime) (a : P → ℕ) (w : List ℕ)
    (hM : ∀ p : P, p.val ∉ L → ¬p.val ∣ Pratt.wordMultiplier w)
    {z₁ z₂ : P → ℕ} {t₁ t₂ : List (P → ℕ)}
    (h₁ : NormalizedTrace P w z₁ t₁) (h₂ : NormalizedTrace P w z₂ t₂)
    (ha₁ : t₁.head? = some a) (ha₂ : t₂.head? = some a)
    (hz₁ : ∀ p : P, z₁ p < p.val) (hz₂ : ∀ p : P, z₂ p < p.val)
    (hL : projectPrimeState hLP z₁ = projectPrimeState hLP z₂) :
    z₁ = z₂ := by
  funext p
  by_cases hp : p.val ∈ L
  · exact congrFun hL ⟨p.val,hp⟩
  · have h1 := normalized_trace_affine h₁ ha₁ p
    have h2 := normalized_trace_affine h₂ ha₂ p
    have hh := Nat.ModEq.add_left_cancel' (Pratt.wordOffset w) (h1.symm.trans h2)
    have hcop := (hP p).coprime_iff_not_dvd.2 (hM p hp)
    have he := Nat.ModEq.cancel_left_of_coprime hcop hh
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hz₁ p), Nat.mod_eq_of_lt (hz₂ p)] using he

/-- The actual low-prime restriction of a finite smooth light event
does not increase the virtual weight. The map keeps the whole multiplier
word and projects the actual history; all high-prime states are forced by
the initial state together with that word. -/
theorem virtual_projection_mass_bound {P L : Finset ℕ} (hLP : L ⊆ P)
    (hP : ∀ p : P, p.val.Prime) (a : P → ℕ)
    (X : Finset (List ℕ × ((P → ℕ) × List (P → ℕ))))
    (Y : Finset (List ℕ × ((L → ℕ) × List (L → ℕ))))
    (hX : ∀ x ∈ X, NormalizedTrace P x.1 x.2.1 x.2.2 ∧
      x.2.2.head? = some a ∧ (∀ p : P, x.2.1 p < p.val) ∧
      (∀ p : P, p.val ∉ L → ¬p.val ∣ Pratt.wordMultiplier x.1))
    (hY : ∀ x ∈ X, (x.1, projectPrimeState hLP x.2.1,
      x.2.2.map (projectPrimeState hLP)) ∈ Y) :
    (∑ x ∈ X, (1 : ℝ) / Pratt.wordMultiplier x.1) ≤
      ∑ y ∈ Y, (1 : ℝ) / Pratt.wordMultiplier y.1 := by
  classical
  let f := fun x : List ℕ × ((P → ℕ) × List (P → ℕ)) =>
    (x.1, projectPrimeState hLP x.2.1, x.2.2.map (projectPrimeState hLP))
  have hi : Set.InjOn f (↑X : Set (List ℕ × ((P → ℕ) × List (P → ℕ)))) := by
    intro x hx y hy hxy
    obtain ⟨w,z,t⟩ := x
    obtain ⟨w',z',t'⟩ := y
    have hw : w = w' := congrArg Prod.fst hxy
    subst w'
    obtain ⟨h1,ha1,hz1,hM⟩ := hX (w,z,t) hx
    obtain ⟨h2,ha2,hz2,_⟩ := hX (w,z',t') hy
    have hproj : projectPrimeState hLP z = projectPrimeState hLP z' :=
      congrArg (fun y => y.2.1) hxy
    have hz := low_endpoint_injective_fixed_start_word hLP hP a w hM h1 h2 ha1 ha2 hz1 hz2 hproj
    change z = z' at hz
    subst z'
    have ht : t = t' := trace_of_word_endpoint_unique h1 h2
    rw [ht]
  have hs : X.image f ⊆ Y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hY x hx
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hs (f := fun y => (1 : ℝ) / Pratt.wordMultiplier y.1)
      (fun _ _ _ => by positivity)
  rwa [Finset.sum_image (fun _ hx _ hy h => hi hx hy h)] at hsum

theorem normalized_trace_take {P : Finset ℕ} {w : List ℕ} {z : P → ℕ}
    {t : List (P → ℕ)} (ht : NormalizedTrace P w z t) (j : ℕ) (hj : j ≤ w.length) :
    ∃ z' : P → ℕ, t[j]? = some z' ∧ NormalizedTrace P (w.take j) z' (t.take (j+1)) := by
  induction ht generalizing j with
  | nil z =>
    have h0 : j = 0 := by simpa using hj
    subst j
    exact ⟨z,rfl,NormalizedTrace.nil z⟩
  | @cons w z tail m a q ha step next ih =>
    cases j with
    | zero => exact ⟨a,rfl,NormalizedTrace.nil a⟩
    | succ j =>
      have h0 : j ≤ w.length := Nat.le_of_succ_le_succ hj
      obtain ⟨y,hy,hyt⟩ := ih j h0
      have hn : NormalizedTrace P (w.take j) y (q :: tail.take j) := by
        simpa only [List.take_succ_cons] using hyt
      exact ⟨y,hy,NormalizedTrace.cons m a q ha step hn⟩

/-- At every observed position of a genuine original light trajectory,
the prefix offset avoids the starting residue at each unused prime.
This is the complete pathwise event containment in the original §3. -/
theorem normalized_trace_avoid_every_prefix {P : Finset ℕ} {w : List ℕ}
    {z a : P → ℕ} {t : List (P → ℕ)} (ht : NormalizedTrace P w z t)
    (ha : t.head? = some a) (p : P) (hp : p.val.Prime)
    (hu : ∀ z' ∈ t, ¬p.val ∣ z' p) (hj0 : ¬p.val ∣ Pratt.wordMultiplier w) :
    ∀ j ≤ w.length, ¬Pratt.wordOffset (w.take j) ≡ a p [MOD p.val] := by
  intro j hj H
  obtain ⟨z',hz',hh⟩ := normalized_trace_take ht j hj
  have hz : z' ∈ t := List.mem_of_getElem? hz'
  have ha' : (t.take (j+1)).head? = some a := by
    cases t <;> simpa only [List.take_nil, List.take_succ_cons] using ha
  have hm : ¬p.val ∣ Pratt.wordMultiplier (w.take j) := by
    intro h
    apply hj0
    have hprod : Pratt.wordMultiplier w =
        Pratt.wordMultiplier (w.take j) * Pratt.wordMultiplier (w.drop j) := by
      simp only [Pratt.wordMultiplier, ← List.prod_append, List.take_append_drop]
    rw [hprod]
    exact dvd_mul_of_dvd_left h _
  have haf := H.trans (normalized_trace_affine hh ha' p)
  have haf' : Pratt.wordOffset (w.take j) + 0 ≡ Pratt.wordOffset (w.take j) +
      Pratt.wordMultiplier (w.take j) * z' p [MOD p.val] := by simpa only [add_zero] using haf
  have he := Nat.ModEq.add_left_cancel' (Pratt.wordOffset (w.take j)) haf'
  exact hu z' hz ((hp.dvd_mul.mp (Nat.modEq_zero_iff_dvd.mp he.symm)).resolve_left hm)

#print axioms normalized_trace_take
#print axioms normalized_trace_avoid_every_prefix

#print axioms projectNormalizedTrace
#print axioms low_endpoint_injective_fixed_start_word
#print axioms virtual_projection_mass_bound
end QuantitativePratt
