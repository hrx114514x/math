import Suite.RankV10AbstractGramCone

open scoped Matrix BigOperators ComplexOrder InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1800000

/-- Actual PPT cone nonextremality of a nonzero two-block second-side
Gram split. This is the final split after simultaneous representatives
in rank-bound §4 and five-final.tex: once opposite second inputs
have orthogonal full Gram outputs, both blocks are PPT, nonzero, and
not proportional. No abstract prohibition of such a split is assumed. -/
theorem nonextreme_of_two_nonzero_orthogonal_second_blocks
    {A B₁ B₂ F F' : Type*} [Fintype A] [Fintype B₁] [Fintype B₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (C : A → B₁ ⊕ B₂ → F) (Cp : A → B₁ ⊕ B₂ → F')
    (gram : CrossGram C Cp)
    (orth : ∀ x z i j, ⟪C x (Sum.inl i), C z (Sum.inr j)⟫_ℂ = 0)
    (hnl : ∃ a b, C a (Sum.inl b) ≠ 0)
    (hnr : ∃ a b, C a (Sum.inr b) ≠ 0) :
    let M := actualGramMatrix (fun p : A × (B₁ ⊕ B₂) => C p.1 p.2)
    ∃ Y Z, Y+Z=M ∧ Y.PosSemidef ∧ (partialFirst Y).PosSemidef ∧
      Z.PosSemidef ∧ (partialFirst Z).PosSemidef ∧
      ∀ r : ℂ, Y ≠ r • M := by
  classical
  dsimp only
  let M := actualGramMatrix (fun p : A × (B₁ ⊕ B₂) => C p.1 p.2)
  let L (x : A) : B₁ ⊕ B₂ → F :=
    Sum.elim (fun i => C x (Sum.inl i)) (fun _ => 0)
  let R (x : A) : B₁ ⊕ B₂ → F :=
    Sum.elim (fun _ => 0) (fun i => C x (Sum.inr i))
  let Lp (x : A) : B₁ ⊕ B₂ → F' :=
    Sum.elim (fun i => Cp x (Sum.inl i)) (fun _ => 0)
  let Rp (x : A) : B₁ ⊕ B₂ → F' :=
    Sum.elim (fun _ => 0) (fun i => Cp x (Sum.inr i))
  have gL : CrossGram L Lp := by
    intro x z y w
    cases y <;> cases w
    · apply gram
    all_goals simp [L,Lp]
  have gR : CrossGram R Rp := by
    intro x z y w
    cases y <;> cases w
    · simp [R,Rp]
    · simp [R,Rp]
    · simp [R,Rp]
    · apply gram
  let Y := actualGramMatrix (fun p : A × (B₁ ⊕ B₂) => L p.1 p.2)
  let Yp := actualGramMatrix (fun p : A × (B₁ ⊕ B₂) => Lp p.1 p.2)
  let Z := actualGramMatrix (fun p : A × (B₁ ⊕ B₂) => R p.1 p.2)
  let Zp := actualGramMatrix (fun p : A × (B₁ ⊕ B₂) => Rp p.1 p.2)
  have hYL : partialFirst Y = Yp := by
    apply Matrix.ext
    intro i j
    exact (gL i.1 j.1 i.2 j.2).symm
  have hZR : partialFirst Z = Zp := by
    apply Matrix.ext
    intro i j
    exact (gR i.1 j.1 i.2 j.2).symm
  have osymm (x z i j) : ⟪C x (Sum.inr j),C z (Sum.inl i)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, orth, map_zero]
  have hs : Y+Z=M := by
    apply Matrix.ext
    intro i j
    rcases i with ⟨x,i⟩
    rcases j with ⟨z,j⟩
    change ⟪L x i,L z j⟫_ℂ + ⟪R x i,R z j⟫_ℂ = ⟪C x i,C z j⟫_ℂ
    cases i <;> cases j <;> simp [L,R,orth,osymm]
  refine ⟨Y,Z,hs,actualGramMatrix_psd _,?_,actualGramMatrix_psd _,?_,?_⟩
  · rw [hYL]; exact actualGramMatrix_psd _
  · rw [hZR]; exact actualGramMatrix_psd _
  · intro r heq
    obtain ⟨x,i,hx⟩ := hnl
    obtain ⟨z,j,hz⟩ := hnr
    have hr : r ≠ 0 := by
      intro h
      have hh := congrArg (fun T : Matrix (A × (B₁ ⊕ B₂)) (A × (B₁ ⊕ B₂)) ℂ =>
        T (x,Sum.inl i) (x,Sum.inl i)) heq
      change ⟪C x (Sum.inl i),C x (Sum.inl i)⟫_ℂ =
        r * ⟪C x (Sum.inl i),C x (Sum.inl i)⟫_ℂ at hh
      exact hx ((@inner_self_eq_zero ℂ _ _ _ _).mp (by simpa [h] using hh))
    have hh := congrArg (fun T : Matrix (A × (B₁ ⊕ B₂)) (A × (B₁ ⊕ B₂)) ℂ =>
      T (z,Sum.inr j) (z,Sum.inr j)) heq
    change ⟪(0:F),0⟫_ℂ = r * ⟪C z (Sum.inr j),C z (Sum.inr j)⟫_ℂ at hh
    have he : r * ⟪C z (Sum.inr j),C z (Sum.inr j)⟫_ℂ = 0 := by simpa using hh.symm
    exact hz ((@inner_self_eq_zero ℂ _ _ _ _).mp ((mul_eq_zero.mp he).resolve_left hr))

#print axioms nonextreme_of_two_nonzero_orthogonal_second_blocks
end PPTRank
