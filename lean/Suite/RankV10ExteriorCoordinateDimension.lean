import Suite.RankV10ExteriorCoordinatePairing
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2300000

/-- Coordinates of a basis of the second exterior power. -/
abbrev UpperPair (I : Type*) [LT I] := {p : I × I // p.1 < p.2}

theorem card_upper_pair_eq_choose {I : Type*} [Fintype I] [LinearOrder I] :
    Fintype.card (UpperPair I) = (Fintype.card I).choose 2 := by
  classical
  let f : UpperPair I → {s : Sym2 I // ¬s.IsDiag} := fun p =>
    ⟨Sym2.mk p.1,fun h => p.2.ne ((Sym2.isDiag_iff_proj_eq p.1).mp h)⟩
  have hF : Function.Bijective f := by
    constructor
    · intro p q he
      have h := Sym2.mk_eq_mk_iff.mp (congrArg (fun s : {s : Sym2 I // ¬s.IsDiag} => s.1) he)
      rcases h with h|h
      · exact Subtype.ext h
      · have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        exact False.elim ((lt_asymm p.2) (by simpa only [h₁,h₂] using q.2))
    · rintro ⟨s,hs⟩
      obtain ⟨p,rfl⟩ := Quot.exists_rep s
      by_cases h : p.1 < p.2
      · exact ⟨⟨p,h⟩,rfl⟩
      · have hn : p.2 ≠ p.1 := fun he => hs ((Sym2.isDiag_iff_proj_eq p).mpr he.symm)
        have hp : p.2 < p.1 := lt_of_le_of_ne (le_of_not_gt h) hn
        exact ⟨⟨p.swap,hp⟩,Subtype.ext (Sym2.mk_eq_mk_iff.mpr (Or.inr rfl))⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hF)).trans Sym2.card_subtype_not_diag

/-- The actual skew coordinates in the full tensor space. -/
noncomputable def skewCoordinateSubspace (I : Type*) : Submodule ℂ (I × I → ℂ) where
  carrier := {w | ∀ i j, w (i,j) = -w (j,i)}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb i j; simp only [Pi.add_apply,ha i j,hb i j,neg_add]
  smul_mem' := by intro c a ha i j; simp only [Pi.smul_apply,ha i j,smul_neg]

theorem coordinate_wedge_mem_skew {I : Type*} (u v : I → ℂ) :
    coordinateWedge u v ∈ skewCoordinateSubspace I := by
  intro i j
  simp only [coordinateWedge]
  ring

/-- Actual finrank of the exterior-square coordinate space. Only
strict upper-triangular coordinates are free; diagonal terms vanish. -/
theorem skew_coordinate_finrank_eq_choose
    {I : Type*} [Fintype I] [LinearOrder I] :
    Module.finrank ℂ (skewCoordinateSubspace I) = (Fintype.card I).choose 2 := by
  classical
  let F : skewCoordinateSubspace I →ₗ[ℂ] (UpperPair I → ℂ) := {
    toFun := fun w p => w.1 p.1
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl
  }
  have hDiag (w : skewCoordinateSubspace I) (i : I) : w.1 (i,i)=0 := by
    have h := w.2 i i
    have h' : 2 * w.1 (i,i) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (by norm_num)
  have hi : Function.Injective F := by
    intro w v h
    apply Subtype.ext
    funext p
    obtain ⟨i,j⟩ := p
    rcases lt_trichotomy i j with hlt|he|hgt
    · exact congrFun h ⟨(i,j),hlt⟩
    · subst j; rw [hDiag,hDiag]
    · rw [w.2 i j,v.2 i j]
      exact congrArg Neg.neg (congrFun h ⟨(j,i),hgt⟩)
  have hs : Function.Surjective F := by
    intro u
    let w (p : I × I) : ℂ :=
      if h : p.1<p.2 then u ⟨p,h⟩ else if h' : p.2<p.1 then -u ⟨p.swap,h'⟩ else 0
    have hw : w ∈ skewCoordinateSubspace I := by
      intro i j
      rcases lt_trichotomy i j with h|rfl|h
      · simp [w,h,not_lt_of_ge h.le]
      · simp [w]
      · simp [w,h,not_lt_of_ge h.le]
    refine ⟨⟨w,hw⟩,?_⟩
    funext p
    change w p.1 = u p
    simp [w,p.2]
  rw [(LinearEquiv.ofBijective F ⟨hi,hs⟩).finrank_eq,Module.finrank_fintype_fun_eq_card,card_upper_pair_eq_choose]

#print axioms card_upper_pair_eq_choose
#print axioms skew_coordinate_finrank_eq_choose
end PPTRank
