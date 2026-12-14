import Suite.FranklPivotAssembly

namespace FranklQueryRestriction
open Finset
open scoped Classical
noncomputable section

/-- Query labels may merge after restriction. If merged labels have identical
responses on every surviving input, relabeling preserves the exact number
of distinct profiles. -/
theorem relabel_profiles {A B C : Type*} [DecidableEq A] [DecidableEq C]
    (Q : Finset A) (X : Finset B) (f : A → C)
    (p : B → A → Prop) (q : B → C → Prop)
    [∀ b, DecidablePred (p b)] [∀ b, DecidablePred (q b)]
    (he : ∀ b ∈ X, ∀ a ∈ Q, p b a ↔ q b (f a)) :
    (X.image (fun b => Q.filter (p b))).card =
      (X.image (fun b => (Q.image f).filter (q b))).card := by
  have hm (b : B) (hb : b ∈ X) :
      (Q.filter (p b)).image f = (Q.image f).filter (q b) := by
    ext c
    constructor
    · intro hc
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
      have ha' := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image.mpr ⟨a,ha'.1,rfl⟩, (he b hb a ha'.1).mp ha'.2⟩
    · intro hc
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_filter.mp hc).1
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, (he b hb a ha).mpr (mem_filter.mp hc).2⟩,rfl⟩
  have himg :
      (X.image (fun b => Q.filter (p b))).image (fun Y => Y.image f) =
        X.image (fun b => (Q.image f).filter (q b)) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro b hb
    exact hm b hb
  have hi : (↑(X.image (fun b => Q.filter (p b))) : Set (Finset A)).InjOn
      (fun Y => Y.image f) := by
    intro U hU W hW hUW
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hU
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hW
    change (Q.filter (p x)).image f = (Q.filter (p y)).image f at hUW
    rw [hm x hx, hm y hy] at hUW
    ext a
    by_cases ha : a ∈ Q
    · have hq : q x (f a) ↔ q y (f a) := by
        have hmem : f a ∈ Q.image f := mem_image.mpr ⟨a,ha,rfl⟩
        have h := congrArg (fun R => f a ∈ R) hUW
        simpa [hmem] using h
      simp [ha, he x hx a ha, he y hy a ha, hq]
    · simp [ha]
  exact (Finset.card_image_of_injOn hi).symm.trans (congrArg Finset.card himg)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact row reduction before the lower-dimensional induction of §3.
Inactive tests are deleted, the pivot is changed to the trivial axis, and
even coincident projected queries do not change the number of profiles. -/
theorem row_restrict_profiles (Q X : Finset (V → ℕ)) (i : V) (h : ℕ) :
    (((FranklPivotAssembly.row X i h).image (FranklThreshold.answers Q)).card) =
    ((((FranklPivotAssembly.row X i h).image (fun v => Function.update v i 1)).image
      (FranklThreshold.answers ((Q.filter (fun e => h+1 ≤ e i)).image
        (fun e => Function.update e i 1)))).card) := by
  let R := FranklPivotAssembly.row X i h
  let A := Q.filter (fun e => h+1 ≤ e i)
  let f : (V → ℕ) → (V → ℕ) := fun u => Function.update u i 1
  change (R.image (FranklThreshold.answers Q)).card =
    ((R.image f).image (FranklThreshold.answers (A.image f))).card
  have hAct : R.image (FranklThreshold.answers Q) = R.image (FranklThreshold.answers A) := by
    apply Finset.image_congr
    intro v hv
    have hv' : v i = h+1 := (mem_filter.mp hv).2
    ext e
    change (e ∈ Q.filter (fun e => v ≤ e)) ↔ (e ∈ A.filter (fun e => v ≤ e))
    simp only [A, mem_filter]
    exact ⟨fun ⟨he,hve⟩ => ⟨⟨he,hv' ▸ hve i⟩,hve⟩,fun ⟨⟨he,_⟩,hve⟩ => ⟨he,hve⟩⟩
  rw [hAct, Finset.image_image]
  exact relabel_profiles A R f (fun v e => v ≤ e) (fun v e => f v ≤ e) (by
    intro v hv e he
    have hv' : v i = h+1 := (mem_filter.mp hv).2
    have he' : h+1 ≤ e i := (mem_filter.mp he).2
    constructor
    · intro hve j
      by_cases hj : j = i
      · subst j
        simp [f]
      · simpa [f,Function.update_of_ne hj] using hve j
    · intro hve j
      by_cases hj : j = i
      · subst j
        simpa [hv'] using he'
      · simpa [f,Function.update_of_ne hj] using hve j)

/-- The complete clipping equivalence: after restricting to a smaller box,
clipping every query to the box sizes preserves the exact profile count. -/
theorem clipped_queries_profile_count (Q X : Finset (V → ℕ)) (n : V → ℕ)
    (hX : ∀ x ∈ X, x ≤ n) :
    (X.image (FranklThreshold.answers Q)).card =
      (X.image (FranklThreshold.answers (Q.image (fun e j => min (e j) (n j))))).card := by
  exact relabel_profiles Q X (fun e j => min (e j) (n j))
    (fun v e => v ≤ e) (fun v e => v ≤ e) (by
      intro v hv e he
      constructor
      · exact fun h j => le_min (h j) (hX v hv j)
      · exact fun h j => (h j).trans (min_le_left _ _))

end
end FranklQueryRestriction

#print axioms FranklQueryRestriction.relabel_profiles
#print axioms FranklQueryRestriction.row_restrict_profiles
#print axioms FranklQueryRestriction.clipped_queries_profile_count
