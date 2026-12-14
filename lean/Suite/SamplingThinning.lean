import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Erase
import Mathlib.Tactic

/-! An executable rational thinning pass for the FKS sampling manuscript.
Each pass changes exactly one marginal, introduces at most one extra atom,
and preserves feasibility under any predicate closed under deleting labels.
No matching-search or analytic input is used. -/

namespace LeanSuite.SamplingThinning

variable {E : Type*} [DecidableEq E]

abbrev Atom (E : Type*) := ℚ × Finset E

def total : List (Atom E) → ℚ
  | [] => 0
  | a :: L => a.1 + total L

def marginal (e : E) : List (Atom E) → ℚ
  | [] => 0
  | a :: L => (if e ∈ a.2 then a.1 else 0) + marginal e L

/-- Remove exactly the specified mass from the marginal of `e`. The caller
    supplies a nonnegative demand no larger than the current marginal. -/
def thin (e : E) : (L : List (Atom E)) → ℚ → List (Atom E)
  | [], _ => []
  | a :: L, R =>
    if e ∈ a.2 then
      if R ≤ a.1 then
        (a.1 - R, a.2) :: (R, a.2.erase e) :: L
      else
        (a.1, a.2.erase e) :: thin e L (R - a.1)
    else
      a :: thin e L R

def admissible (valid : Finset E → Prop) (L : List (Atom E)) : Prop :=
  ∀ a ∈ L, 0 ≤ a.1 ∧ valid a.2

theorem thin_exact (e : E) (valid : Finset E → Prop)
    (hvalid : ∀ A, valid A → valid (A.erase e))
    (L : List (Atom E)) (R : ℚ)
    (hL : admissible valid L) (hR : 0 ≤ R) (hcap : R ≤ marginal e L) :
    admissible valid (thin e L R) ∧
    total (thin e L R) = total L ∧
    (∀ f, marginal f (thin e L R) = marginal f L - if f = e then R else 0) ∧
    (thin e L R).length ≤ L.length + 1 := by
  induction L generalizing R with
  | nil =>
    have h0 : R = 0 := le_antisymm (by simpa [marginal] using hcap) hR
    subst R
    simp [thin, admissible, total, marginal]
  | cons a L ih =>
    have ha := hL a (List.mem_cons_self ..)
    have htail : admissible valid L := fun b hb => hL b (List.mem_cons_of_mem a hb)
    by_cases he : e ∈ a.2
    · by_cases hsplit : R ≤ a.1
      · rw [thin, if_pos he, if_pos hsplit]
        refine ⟨?_, ?_, ?_, by simp⟩
        · intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | rfl | hb
          · exact ⟨sub_nonneg.mpr hsplit, ha.2⟩
          · exact ⟨hR, hvalid _ ha.2⟩
          · exact htail b hb
        · simp [total]; ring
        · intro f
          by_cases hf : f = e
          · subst f
            simp [marginal, he]
            ring
          · by_cases hfa : f ∈ a.2
            · simp [marginal, hfa, Finset.mem_erase, hf]
              ring
            · simp [marginal, hfa, Finset.mem_erase, hf]
      · have hR' : 0 ≤ R - a.1 := by linarith
        have hcap' : R - a.1 ≤ marginal e L := by
          simp [marginal, he] at hcap
          linarith
        obtain ⟨hV,hT,hM,hN⟩ := ih _ htail hR' hcap'
        rw [thin, if_pos he, if_neg hsplit]
        refine ⟨?_, ?_, ?_, by simpa using Nat.succ_le_succ hN⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hh
          · exact ⟨ha.1, hvalid _ ha.2⟩
          · exact hV b hh
        · simp [total, hT]
        · intro f
          by_cases hf : f = e
          · subst f
            simp [marginal, he, hM]
            ring
          · simp [marginal, Finset.mem_erase, hf, hM]
    · have hcap' : R ≤ marginal e L := by
        simpa [marginal, he] using hcap
      obtain ⟨hV,hT,hM,hN⟩ := ih _ htail hR hcap'
      rw [thin, if_neg he]
      refine ⟨?_, ?_, ?_, by simpa using Nat.succ_le_succ hN⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hh
        · exact ha
        · exact hV b hh
      · simp [total, hT]
      · intro f
        simp [marginal, hM]
        ring

def thinMany (y : E → ℚ) (labels : List E) (L : List (Atom E)) : List (Atom E) :=
  match labels with
  | [] => L
  | e :: es => thinMany y es (thin e L (marginal e L - y e))

/-- An arbitrary list of demands (including all the edges in the finite
    instance) can be met exactly, in one pass per label. -/
theorem thinMany_exact (y : E → ℚ) (valid : Finset E → Prop)
    (hvalid : ∀ e A, valid A → valid (A.erase e))
    (labels : List E) (L : List (Atom E))
    (hL : admissible valid L)
    (hy : ∀ e ∈ labels, 0 ≤ y e ∧ y e ≤ marginal e L) :
    admissible valid (thinMany y labels L) ∧
    total (thinMany y labels L) = total L ∧
    (∀ f, marginal f (thinMany y labels L) =
      if f ∈ labels then y f else marginal f L) ∧
    (thinMany y labels L).length ≤ L.length + labels.length := by
  induction labels generalizing L with
  | nil => simpa [thinMany] using hL
  | cons e es ih =>
    have hye := hy e (List.mem_cons_self ..)
    obtain ⟨hV,hT,hM,hN⟩ :=
      thin_exact e valid (hvalid e) L (marginal e L - y e) hL
        (sub_nonneg.mpr hye.2) (by linarith [hye.1])
    let L' := thin e L (marginal e L - y e)
    have hM' (f : E) : marginal f L' = if f = e then y f else marginal f L := by
      dsimp [L']
      rw [hM]
      by_cases hf : f = e
      · subst f
        simp
      · simp [hf]
    have hy' (f : E) (hf : f ∈ es) : 0 ≤ y f ∧ y f ≤ marginal f L' := by
      have h := hy f (List.mem_cons_of_mem _ hf)
      rw [hM']
      split
      · exact ⟨h.1, le_rfl⟩
      · exact h
    obtain ⟨hVV,hTT,hMM,hNN⟩ := ih L' hV hy'
    change admissible valid (thinMany y es L') ∧
      total (thinMany y es L') = total L ∧
      (∀ f, marginal f (thinMany y es L') =
        if f ∈ e :: es then y f else marginal f L) ∧
      (thinMany y es L').length ≤ L.length + (e :: es).length
    refine ⟨hVV, hTT.trans hT, ?_, ?_⟩
    · intro f
      rw [hMM, hM']
      by_cases hf : f = e <;> by_cases hs : f ∈ es <;> simp [List.mem_cons, hf, hs]
    · simp only [List.length_cons]
      change L'.length ≤ L.length + 1 at hN
      omega

#print axioms thin_exact
#print axioms thinMany_exact
end LeanSuite.SamplingThinning
