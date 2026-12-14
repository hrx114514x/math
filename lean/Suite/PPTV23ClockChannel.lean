import Suite.PPTV23ClockMaps

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "J" => PPTChoi.choi

theorem clockEnd_bijective (K : ℕ) (h : 0<K) (n : ℕ) : Function.Bijective (fun i => clockEnd K h i n) := by
  apply Finite.injective_iff_bijective.mp
  intro i j e
  have m : i.val+n≡j.val+n [MOD K] := congrArg Fin.val e
  have e' := Nat.ModEq.add_right_cancel' n m
  apply Fin.ext
  simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using e'

theorem actual_clock_bistochastic (G : M→ₗ[ℂ]M) (K : ℕ) (h : 0<K) (n : ℕ)
    (u : G 1=1) (t : ∀ X,(G X).trace=X.trace) :
    let F := assembledBlockLinearMap (fun _ : Fin K => A) (clockMaps G K h n)
    F 1=1 ∧ ∀ X,(F X).trace=X.trace := by
  constructor
  · apply assembledBlockChannel_unital
    intro j
    obtain ⟨i,hi⟩ := (clockEnd_bijective K h n).2 j
    rw [Finset.sum_eq_single i]
    · simpa only [clockMaps,hi,if_true] using (mapPower0_unital_tp G u t (clockWraps K i n)).1
    · intro l _ hl
      have ne : clockEnd K h l n≠j := fun he => hl ((clockEnd_bijective K h n).1 (he.trans hi.symm))
      simp [clockMaps,ne]
    · simp
  · apply assembledBlockChannel_tp
    intro i X
    rw [Finset.sum_eq_single (clockEnd K h i n)]
    · simpa only [clockMaps,if_true] using (mapPower0_unital_tp G u t (clockWraps K i n)).2 X
    · intro j _ hj
      simp [clockMaps,Ne.symm hj]
    · simp

theorem identity_choi_psd : (J (LinearMap.id : M→ₗ[ℂ]M)).PosSemidef := by
  let v : A×A→ℂ := fun p => if p.1=p.2 then 1 else 0
  let E : Matrix (A×A) Unit ℂ := fun p _ => v p
  have e : E*Eᴴ=J (LinearMap.id : M→ₗ[ℂ]M) := by
    ext p q
    simp only [Matrix.mul_apply,Fintype.sum_unique,Matrix.conjTranspose_apply,E,v,PPTChoi.choi,
      Matrix.of_apply,LinearMap.id_apply,Matrix.stdBasisMatrix]
    split_ifs <;> simp_all
  rw [← e]
  exact Matrix.posSemidef_self_mul_conjTranspose E

theorem mapPower0_choi_psd (G : M→ₗ[ℂ]M) (h : (J G).PosSemidef) (n : ℕ) :
    (J (mapPower0 G n)).PosSemidef := by
  induction n with
  | zero => exact identity_choi_psd
  | succ n ih => rw [mapPower0,entryContract_from_Choi]; exact entryContract_psd _ _ ih h

theorem mapPower0_ppt_invariant (G : M→ₗ[ℂ]M) (w : ptWord (J G)=J G) (l : ptLabel (J G)=J G) (n : ℕ) :
    ptWord (J (mapPower0 G (n+1)))=J (mapPower0 G (n+1)) ∧
      ptLabel (J (mapPower0 G (n+1)))=J (mapPower0 G (n+1)) := by
  induction n with
  | zero => simpa [mapPower0] using And.intro w l
  | succ n ih =>
    change ptWord (J (G.comp (mapPower0 G (n+1))))=_ ∧
      ptLabel (J (G.comp (mapPower0 G (n+1))))=_
    rw [show mapPower0 G (n+1+1)=G.comp (mapPower0 G (n+1)) from rfl,entryContract_from_Choi,
      ptWord_entryContract,ptLabel_entryContract,w,ih.2]
    exact ⟨rfl,rfl⟩

theorem actual_clock_late_ppt (G : M→ₗ[ℂ]M) (K : ℕ) (h : 0<K) (n : ℕ) (hn : K≤n)
    (p : (J G).PosSemidef) (w : ptWord (J G)=J G) (l : ptLabel (J G)=J G) :
    let X := J (assembledBlockLinearMap (fun _ : Fin K => A) (clockMaps G K h n))
    X.PosSemidef ∧ ptWord X=X ∧ ptLabel X=X := by
  have cert (i j : Fin K) :
      (J (clockMaps G K h n i j)).PosSemidef ∧ ptWord (J (clockMaps G K h n i j))=J (clockMaps G K h n i j) ∧
        ptLabel (J (clockMaps G K h n i j))=J (clockMaps G K h n i j) := by
    unfold clockMaps
    split
    · have hW := every_clock_start_wraps K h i n hn
      obtain ⟨z,eq⟩ := Nat.exists_eq_add_of_le hW
      rw [eq,Nat.add_comm]
      exact ⟨mapPower0_choi_psd G p _,mapPower0_ppt_invariant G w l z⟩
    · rw [choi_linear_zero]
      exact ⟨Matrix.PosSemidef.zero,rfl,rfl⟩
  exact assembled_choi_both_pt _ _ (fun i j => (cert i j).1)
    (fun i j => (cert i j).2.1) (fun i j => (cert i j).2.2)

#print axioms actual_clock_bistochastic
#print axioms actual_clock_late_ppt
end
end LeanSuite.PPTSlot
