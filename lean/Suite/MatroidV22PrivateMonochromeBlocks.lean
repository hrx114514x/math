import Suite.MatroidV10PrivateColorAtoms
open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C : Type} [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C]

/-- Actual saturated tight blocks in a color. The last block lies
outside all tight rank rows; every earlier live block has >=2
fractional variables and is all-in or all-out of each tight row. -/
theorem private_actual_fractional_monochrome_tight_blocks
    (r : Finset E → ℕ) (h0 : r ∅=0)
    (hm : ∀ ⦃A B⦄,A⊆B → r A≤r B)
    (hs : ∀ A B,r (A∪B)+r (A∩B)≤r A+r B)
    (x : E → ℝ) (hBox : ∀ e,0≤x e ∧ x e≤1)
    (hx : ∀ A,rankLoad x A≤r A)
    (rc : C → Finset E → ℕ) (color : E → C)
    (hSplit : ∀ A,r A=∑ c,rc c (A.filter (fun e => color e=c)))
    (hFeas : ∀ c (A : Finset E),rankLoad x (A.filter (fun e => color e=c))≤rc c (A.filter (fun e => color e=c))) :
    ∃ (n : ℕ) (B : Fin (n+1) → Finset E),
      (∀ e,∃! i,e∈B i) ∧
      (∀ A,Tight x r A → Disjoint (B (Fin.last n)) A) ∧
      ∀ i : Fin n,
        (∀ A,Tight x r A → B i.castSucc⊆A ∨ Disjoint (B i.castSucc) A) ∧
        (((B i.castSucc).filter (fun e => 0<x e ∧ x e<1)).Nonempty →
          2≤((B i.castSucc).filter (fun e => 0<x e ∧ x e<1)).card) ∧
        (∀ u∈B i.castSucc,∀ v∈B i.castSucc,color u=color v) := by
  classical
  obtain ⟨T,hT,hTop⟩ := top_tight_exists x r h0 hx hs
  obtain ⟨n,P,hP0,hPn,hMono,hTight,hStep⟩ := ordered_saturated_tight_chain x r ∅ T
    (Finset.empty_subset _) (by simp [Tight,rankLoad,h0]) hT
  obtain ⟨Q,part,hQmono,hQ0,hQend,hQP,hQT,hPart⟩ :=
    append_chain_and_partition x r n P hP0 hMono hTight
  let B (i : Fin (n+1)) := Q (i.val+1)\Q i.val
  refine ⟨n,B,?_,?_,?_⟩
  · intro e
    exact ⟨part e,(hPart e (part e)).1 rfl,fun i hi => ((hPart e i).2 hi).symm⟩
  · intro A hA
    apply Finset.disjoint_left.mpr
    intro e he hEA
    have heQ : e∉Q n := (Finset.mem_sdiff.mp he).2
    rw [hQP _ le_rfl,hPn] at heQ
    exact heQ (hTop A hA hEA)
  · intro i
    have hLeft := hQT i.val i.isLt.le
    have hRight := hQT (i.val+1) (by omega)
    have hAB := hQmono (Nat.le_succ i.val)
    have hSat : ∀ U,Tight x r U → Q i.val⊆U → U⊆Q (i.val+1) →
        U=Q i.val ∨ U=Q (i.val+1) := by
      rw [hQP _ i.isLt.le,hQP _ (by omega)]
      exact (hStep.2 i.val i.isLt).2
    refine ⟨fun A hA => tight_cover_no_partial_trace x r hx hs _ _ A hAB hLeft hRight hA hSat,?_,?_⟩
    · have hMass := (tight_minor_feasible x r hx hm _ _ hAB hLeft hRight).2
      exact integer_mass_row_has_no_single_fractional _ x hBox _ hMass
    · exact private_direct_sum_tight_color_atoms r rc color hSplit x hFeas _ _ hAB hLeft hRight hSat

#print axioms private_actual_fractional_monochrome_tight_blocks
end
end MatroidBounds
