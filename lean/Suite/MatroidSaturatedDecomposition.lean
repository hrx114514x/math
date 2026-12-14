import Suite.MatroidTightChainExist

namespace MatroidBounds
open scoped BigOperators
set_option maxHeartbeats 0
variable {E : Type} [Fintype E] [DecidableEq E]

structure SaturatedGap (x : E → ℝ) (r : Finset E → ℕ) where
  lo : Finset E
  hi : Finset E
  loTight : Tight x r lo
  hiTight : Tight x r hi
  loLeHi : lo ⊆ hi
  hiNeLo : hi ≠ lo
  saturated : ∀ P, Tight x r P → lo ⊆ P → P ⊆ hi → P = lo ∨ P = hi

def SaturatedGap.block {x : E → ℝ} {r : Finset E → ℕ} (p : SaturatedGap x r) : Finset E :=
  p.hi \ p.lo

/-- Construct a finite gap decomposition of the entire tight interval by
    repeatedly taking verified saturated successors. The gap blocks cover
    the entire difference and are genuinely pairwise disjoint. -/
theorem construct_saturated_decomposition (x : E → ℝ) (r : Finset E → ℕ)
    (A T : Finset E) (hAT : A ⊆ T) (hA : Tight x r A) (hT : Tight x r T) :
    ∃ n : ℕ, ∃ G : Fin n → SaturatedGap x r,
      (∀ i, A ⊆ (G i).lo ∧ (G i).hi ⊆ T) ∧
      (∀ i j, i ≠ j → Disjoint (G i).block (G j).block) ∧
      (∀ e ∈ T \ A, ∃ i, e ∈ (G i).block) := by
  classical
  suffices h : ∀ (n : ℕ) (A : Finset E), T.card - A.card = n →
      A ⊆ T → Tight x r A →
      ∃ m : ℕ, ∃ G : Fin m → SaturatedGap x r,
        (∀ i, A ⊆ (G i).lo ∧ (G i).hi ⊆ T) ∧
        (∀ i j, i ≠ j → Disjoint (G i).block (G j).block) ∧
        (∀ e ∈ T \ A, ∃ i, e ∈ (G i).block) from h _ A rfl hAT hA
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hn hAT hA
    by_cases heq : T = A
    · refine ⟨0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,?_⟩
      intro e he
      have hh := Finset.mem_sdiff.mp he
      exact (hh.2 (heq ▸ hh.1)).elim
    · obtain ⟨B,hB,hAB,hBT,hBA,hcov⟩ := next_tight_exists x r A T hAT heq hT
      have hABc : A.card < B.card :=
        lt_of_le_of_ne (Finset.card_le_card hAB) (fun hc =>
          hBA (Finset.eq_of_subset_of_card_le hAB hc.ge).symm)
      have hBTc : B.card ≤ T.card := Finset.card_le_card hBT
      have hn' : T.card-B.card < n := by omega
      obtain ⟨m,G,hGbound,hGdis,hGcover⟩ := ih _ hn' B rfl hBT hB
      let p : SaturatedGap x r := ⟨A,B,hA,hB,hAB,hBA,hcov⟩
      let G' : Fin (m+1) → SaturatedGap x r := Fin.cases p G
      refine ⟨m+1,G',?_,?_,?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact ⟨Finset.Subset.refl _,hBT⟩
        · exact ⟨hAB.trans (hGbound j).1,(hGbound j).2⟩
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;>
          refine Fin.cases ?_ (fun j' => ?_) j
        · intro ne
          exact (ne rfl).elim
        · intro _
          apply Finset.disjoint_left.mpr
          intro e he hf
          exact (Finset.mem_sdiff.mp hf).2
            ((hGbound j').1 (Finset.mem_sdiff.mp he).1)
        · intro _
          apply Finset.disjoint_left.mpr
          intro e hf he
          exact (Finset.mem_sdiff.mp hf).2
            ((hGbound i').1 (Finset.mem_sdiff.mp he).1)
        · intro hne
          exact hGdis i' j' (fun h => hne (congrArg Fin.succ h))
      · intro e he
        obtain ⟨het,hea⟩ := Finset.mem_sdiff.mp he
        by_cases heb : e ∈ B
        · exact ⟨0,Finset.mem_sdiff.mpr ⟨heb,hea⟩⟩
        · obtain ⟨j,hj⟩ := hGcover e (Finset.mem_sdiff.mpr ⟨het,heb⟩)
          exact ⟨j.succ,hj⟩

#print axioms construct_saturated_decomposition
end MatroidBounds
