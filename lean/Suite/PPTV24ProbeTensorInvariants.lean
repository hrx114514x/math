import Suite.PPTV24ProbeTensorChannel
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B U V : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
local notation "C" => Matrix (A×B) (A×B) ℂ

theorem probe_posDef_det_ne {D : Type} [Fintype D] [DecidableEq D]
    (X : Matrix D D ℂ) (h : X.PosDef) : X.det≠0 := by
  have inj : Function.Injective (X *ᵥ ·) := by
    intro u v e
    change X *ᵥ u = X *ᵥ v at e
    by_contra hh
    have z := h.2 (u-v) (sub_ne_zero.mpr hh)
    rw [Matrix.mulVec_sub,e,sub_self,dotProduct_zero] at z
    exact (lt_irrefl 0) z
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det X).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)))

theorem probe_psd_nonsingular_posDef {D : Type} [Fintype D] [DecidableEq D]
    (X : Matrix D D ℂ) (h : X.PosSemidef) (det : X.det≠0) : X.PosDef := by
  refine ⟨h.1,fun u hu => lt_of_le_of_ne (h.2 u) ?_⟩
  intro eq
  have z := (h.dotProduct_mulVec_zero_iff u).mp eq.symm
  have i := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det X).mpr (isUnit_iff_ne_zero.mpr det))
  exact hu (i (z.trans (Matrix.mulVec_zero _).symm))

theorem trialPower_strict (X : C) (h : X.PosDef) (n : ℕ) : (trialPower X n).PosDef := by
  induction n with
  | zero =>
    have j : trialPower X 0=1 := by
      ext p q
      have e : p=q := by cases p; cases q; rfl
      subst q
      simp [trialPower]
    rw [j]
    exact Matrix.PosDef.one
  | succ n ih =>
    apply probe_psd_nonsingular_posDef _ (trialPower_pos _ h.posSemidef _)
    change (Matrix.submatrix ((X⊗ₖtrialPower X n)) (Equiv.prodProdProdComm A (trialTower A n) B (trialTower B n))
       (Equiv.prodProdProdComm A (trialTower A n) B (trialTower B n))).det≠0
    rw [Matrix.det_submatrix_equiv_self,Matrix.det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ (probe_posDef_det_ne _ h)) (pow_ne_zero _ (probe_posDef_det_ne _ ih))

theorem trialPower_rational (X : C) (h : EntryRat X) (n : ℕ) : EntryRat (trialPower X n) := by
  induction n with
  | zero => intro i j; exact coeffRat_one
  | succ n ih => intro i j; exact coeffRat_mul (h _ _) (ih _ _)

theorem trialPower_ptWord_comm (X : C) (n : ℕ) : ptWord (trialPower X n)=trialPower (ptWord X) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext i j
    change ptWord X (i.1.1,i.2.1) (j.1.1,j.2.1)*
      ptWord (trialPower X n) (i.1.2,i.2.2) (j.1.2,j.2.2)=_
    rw [ih]
    rfl

theorem trialPower_ptLabel_comm (X : C) (n : ℕ) : ptLabel (trialPower X n)=trialPower (ptLabel X) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext i j
    change ptLabel X (i.1.1,i.2.1) (j.1.1,j.2.1)*
      ptLabel (trialPower X n) (i.1.2,i.2.2) (j.1.2,j.2.2)=_
    rw [ih]
    rfl

theorem trialPower_rationalPPT (X : C) (h : RationalPPTLink X) (n : ℕ) :
    RationalPPTLink (trialPower X n) := by
  refine ⟨trialPower_pos _ h.1 _,?_,?_,trialPower_rational _ h.2.2.2 _⟩
  · rw [trialPower_ptWord_comm,h.2.1]
  · rw [trialPower_ptLabel_comm,h.2.2.1]

#print axioms trialPower_strict
#print axioms trialPower_rationalPPT
end
end LeanSuite.PPTSlot
