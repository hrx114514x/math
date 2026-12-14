import Suite.GlueV13Reindex
import Suite.GlueSeedLemma

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

noncomputable def optFin (n : ℕ) : Option (Fin n) ≃ GlueSeed.IX n :=
  (finSuccEquiv n).symm

def optBit : Option PUnit ≃ Fin 2 where
  toFun a := if a = none then 0 else 1
  invFun i := if i = 0 then none else some PUnit.unit
  left_inv := by intro a; cases a <;> simp
  right_inv := by intro i; fin_cases i <;> rfl

noncomputable def shiftLabel (n : ℕ) :
    Option PUnit × Option (Fin n) ≃ GlueSeed.IX n ⊕ GlueSeed.IX n where
  toFun p := match p.1 with
    | none => .inl (optFin n p.2)
    | some _ => .inr (optFin n p.2)
  invFun p := match p with
    | .inl i => (none,(optFin n).symm i)
    | .inr i => (some PUnit.unit,(optFin n).symm i)
  left_inv := by
    rintro ⟨a,b⟩; cases a <;> simp
  right_inv := by intro p; cases p <;> simp

abbrev ShiftBox (n : ℕ) := Matrix (Option PUnit × Option (Fin n)) (Option PUnit × Option (Fin n)) ℂ

noncomputable def rawShift (n : ℕ) : GlueSeed.MX n :=
  GlueSeed.seed (GlueSeed.shift n) (GlueSeed.uCol n)

noncomputable def shiftBox (n : ℕ) : ShiftBox n :=
  (rawShift n).submatrix (shiftLabel n) (shiftLabel n)

theorem shiftLabel_pt (n : ℕ) (Z : GlueSeed.MX n) :
    localPT (Z.submatrix (shiftLabel n) (shiftLabel n)) =
      (GlueSeed.ptFirst Z).submatrix (shiftLabel n) (shiftLabel n) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases c <;> rfl

theorem shift_marginalL (n : ℕ) :
    marginalL (shiftBox n) = (GlueSeed.reducedFirst (rawShift n)).submatrix optBit optBit := by
  ext a c
  change (∑ b : Option (Fin n), rawShift n (shiftLabel n (a,b)) (shiftLabel n (c,b))) =
    ∑ b : GlueSeed.IX n, rawShift n (GlueSeed.label (optBit a) b) (GlueSeed.label (optBit c) b)
  apply Fintype.sum_equiv (optFin n)
  intro b
  cases a <;> cases c <;> rfl

theorem shift_marginalR (n : ℕ) :
    marginalR (shiftBox n) = (GlueSeed.reducedSecond (rawShift n)).submatrix (optFin n) (optFin n) := by
  ext b d
  change (∑ a : Option PUnit, rawShift n (shiftLabel n (a,b)) (shiftLabel n (a,d))) =
    rawShift n (.inl (optFin n b)) (.inl (optFin n d)) + rawShift n (.inr (optFin n b)) (.inr (optFin n d))
  simp [Fintype.sum_option,shiftLabel]

theorem shift_extreme_box (n : ℕ) (hn : 3 ≤ n) : localExtreme (shiftBox n) := by
  obtain ⟨_,_,_,_,_,_,_,hR,_⟩ := GlueSeed.original_shift_seed n hn
  let s := shiftLabel n
  intro Y Z hYZ hY hZ hYT hZT
  have hh := congrArg (fun T : ShiftBox n => T.submatrix s.symm s.symm) hYZ
  change Y.submatrix s.symm s.symm+Z.submatrix s.symm s.symm =
    ((rawShift n).submatrix s s).submatrix s.symm s.symm at hh
  rw [submatrix_equiv_twice] at hh
  have hYT' : (GlueSeed.ptFirst (Y.submatrix s.symm s.symm)).PosSemidef := by
    have hz := shiftLabel_pt n (Y.submatrix s.symm s.symm)
    have hq : (Y.submatrix s.symm s.symm).submatrix s s = Y := submatrix_equiv_twice s.symm Y
    change localPT ((Y.submatrix s.symm s.symm).submatrix s s) =
      (GlueSeed.ptFirst (Y.submatrix s.symm s.symm)).submatrix s s at hz
    rw [hq] at hz
    have he : ((localPT Y).submatrix s.symm s.symm) = GlueSeed.ptFirst (Y.submatrix s.symm s.symm) := by
      rw [hz,submatrix_equiv_twice]
    exact he ▸ (hYT.submatrix _)
  have hZT' : (GlueSeed.ptFirst (Z.submatrix s.symm s.symm)).PosSemidef := by
    have hz := shiftLabel_pt n (Z.submatrix s.symm s.symm)
    have hq : (Z.submatrix s.symm s.symm).submatrix s s = Z := submatrix_equiv_twice s.symm Z
    change localPT ((Z.submatrix s.symm s.symm).submatrix s s) =
      (GlueSeed.ptFirst (Z.submatrix s.symm s.symm)).submatrix s s at hz
    rw [hq] at hz
    have he : ((localPT Z).submatrix s.symm s.symm) = GlueSeed.ptFirst (Z.submatrix s.symm s.symm) := by
      rw [hz,submatrix_equiv_twice]
    exact he ▸ (hZT.submatrix _)
  obtain ⟨r,hr,eq⟩ := hR _ _ hh (hY.submatrix _) (hZ.submatrix _) hYT' hZT'
  have eq' := congrArg (fun T : GlueSeed.MX n => T.submatrix s s) eq
  change (Y.submatrix s.symm s.symm).submatrix s s = (r:ℂ) • shiftBox n at eq'
  have hq : (Y.submatrix s.symm s.symm).submatrix s s = Y := submatrix_equiv_twice s.symm Y
  rw [hq] at eq'
  exact ⟨r,hr,eq'⟩

theorem shift_box_data (n : ℕ) (hn : 3 ≤ n) :
    let X := shiftBox n
    X.PosSemidef ∧ (localPT X).PosSemidef ∧ localExtreme X ∧
    X.rank = n+2 ∧ (localPT X).rank = n+2 ∧
    (marginalL X).PosDef ∧ (marginalR X).PosDef ∧
    ∃ a : Option PUnit → ℂ, ∃ b : Option (Fin n) → ℂ,
      a ≠ 0 ∧ b ≠ 0 ∧ tensorVec a b ∈ LinearMap.range X.mulVecLin := by
  dsimp only
  obtain ⟨h0,h1,h2,h3,l0,r0,_,_,pr⟩ := GlueSeed.original_shift_seed n hn
  have h0' : (shiftBox n).PosSemidef := h0.submatrix _
  have h1' : (localPT (shiftBox n)).PosSemidef := by
    rw [shiftBox,shiftLabel_pt]
    exact h1.submatrix _
  have l0' : (marginalL (shiftBox n)).rank = Fintype.card (Option PUnit) := by
    rw [shift_marginalL,Matrix.rank_submatrix]
    simpa using l0
  have r0' : (marginalR (shiftBox n)).rank = Fintype.card (Option (Fin n)) := by
    rw [shift_marginalR,Matrix.rank_submatrix]
    simpa using r0
  refine ⟨h0',h1',shift_extreme_box n hn,?_,?_,
    (pd_iff_rank_full_of_psd (marginalL_psd h0')).mpr l0',
    (pd_iff_rank_full_of_psd (marginalR_psd h0')).mpr r0',?_⟩
  · rw [shiftBox,Matrix.rank_submatrix]
    exact h2
  · rw [shiftBox,shiftLabel_pt,Matrix.rank_submatrix]
    exact h3
  obtain ⟨z,hz,hp⟩ := (pr 1 one_ne_zero).1
  let a : Option PUnit → ℂ := fun _ => 1
  let b : Option (Fin n) → ℂ := z ∘ optFin n
  have ha : a ≠ 0 := by intro h; have he := congrFun h none; norm_num [a] at he
  have hb : b ≠ 0 := by
    intro h; apply hz; funext j
    have e := congrFun h ((optFin n).symm j)
    simpa [b] using e
  have e : tensorVec a b = (GlueSeed.productVec 1 1 z) ∘ shiftLabel n := by
    ext ⟨i,k⟩
    cases i <;> simp [tensorVec,a,b,shiftLabel,GlueSeed.productVec]
  refine ⟨a,b,ha,hb,?_⟩
  rw [e]
  exact submatrix_equiv_range (shiftLabel n) (rawShift n) _ hp

#print axioms shift_box_data
end LeanSuite.GlueV10
