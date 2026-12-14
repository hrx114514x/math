import Suite.PPTV23UniformCleanMain

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {N : ℕ} {A : Type} [Fintype A] [DecidableEq A]
local notation "I" => Fin (N+1)
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M

def orderedForwardMaps (G : ℕ→L) (i : ℕ) : ℕ→L
  | 0 => LinearMap.id
  | n+1 => (G (i+n+1)).comp (orderedForwardMaps G i n)

theorem finite_clean_shortcut_vanish (F : I→I→L)
    (zero : ∀ i j,i.val+1<j.val → F i j=0) (n : ℕ) (i j : I)
    (far : i.val+n<j.val) : stepPathBlocks F n i j=0 := by
  induction n generalizing j with
  | zero =>
    have h : i≠j := fun e => by subst j; omega
    simp [stepPathBlocks,h]
  | succ n ih =>
    rw [stepPathBlocks]
    apply Finset.sum_eq_zero
    intro k _
    by_cases e : k.val+1<j.val
    · simp [zero k j e]
    · simp [ih k (by omega)]

theorem finite_clean_shortest_exact (F : I→I→L) (G : ℕ→L) (w : ℂ)
    (zero : ∀ i j,i.val+1<j.val → F i j=0)
    (hop : ∀ i j,i.val+1=j.val → F i j=w•G j.val)
    (n : ℕ) (i j : I) (dist : i.val+n=j.val) :
    stepPathBlocks F n i j=w^n•orderedForwardMaps G i.val n := by
  induction n generalizing j with
  | zero =>
    have h : i=j := Fin.ext (by omega)
    subst j
    simp [stepPathBlocks,orderedForwardMaps]
  | succ n ih =>
    let k : I := ⟨i.val+n,by have h := j.isLt; omega⟩
    simp only [stepPathBlocks]
    rw [Finset.sum_eq_single k]
    · have d : k.val+1=j.val := by dsimp [k]; omega
      rw [hop k j d,ih k rfl,LinearMap.smul_comp,LinearMap.comp_smul,smul_smul,orderedForwardMaps,pow_succ',
       show j.val=i.val+n+1 by omega]
    · intro u _ ne
      have un : u.val≠i.val+n := fun e => ne (Fin.ext e)
      by_cases e : u.val < i.val+n
      · rw [zero u j (by omega)]
        simp
      · rw [finite_clean_shortcut_vanish F zero n i u (by omega)]
        simp
    · intro ne
      exact (ne (Finset.mem_univ k)).elim

#print axioms finite_clean_shortest_exact
end
end LeanSuite.PPTSlot
