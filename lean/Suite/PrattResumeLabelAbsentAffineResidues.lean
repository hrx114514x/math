import Suite.PrattResumeLabelVariableResidueSieve

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

def prattLabelAbsentAndAffineResidues (d p : ℕ) (a b : Prop) : Finset (ZMod p) :=
  (if a then {0} else ∅) ∪
    (if h : b ∧ d.Coprime p then
        {-((((ZMod.unitOfCoprime d h.2)⁻¹ : (ZMod p)ˣ)):ZMod p)} else ∅)

private theorem pratt_label_affine_root_iff (d m p : ℕ) (h : d.Coprime p) :
    ((m:ℕ):ZMod p)= -((((ZMod.unitOfCoprime d h)⁻¹ : (ZMod p)ˣ)):ZMod p) ↔ p∣d*m+1 := by
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime d h
  have hu : (u:ZMod p)=(d:ZMod p) := ZMod.coe_unitOfCoprime d h
  rw [←ZMod.natCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [←hu]
  change (m:ZMod p)= -((u⁻¹ : (ZMod p)ˣ):ZMod p) ↔ _
  constructor
  · intro H
    rw [H,mul_neg,Units.mul_inv,neg_add_cancel]
  · intro H
    have H' : (u:ZMod p)*(m:ZMod p)= -1 := by linear_combination H
    calc
      _ = ((u⁻¹ : (ZMod p)ˣ):ZMod p)*((u:ZMod p)*(m:ZMod p)) := by
        rw [←mul_assoc,Units.inv_mul,one_mul]
      _ = _ := by rw [H',mul_neg,mul_one]

theorem pratt_label_absent_and_affine_mem (d m p : ℕ) (hp : p.Prime) (a b : Prop) :
    ((m:ℕ):ZMod p)∈prattLabelAbsentAndAffineResidues d p a b ↔
      (a ∧ p∣m) ∨ (b ∧ p∣d*m+1) := by
  classical
  unfold prattLabelAbsentAndAffineResidues
  have H1 : ((m:ℕ):ZMod p)∈(if a then ({0}:Finset (ZMod p)) else ∅) ↔ a ∧ p∣m := by
    by_cases ha : a <;> simp only [ha,if_true,if_false,Finset.mem_singleton,Finset.not_mem_empty,
      true_and,false_and,ZMod.natCast_zmod_eq_zero_iff_dvd]
  rw [Finset.mem_union,H1]
  by_cases h : b ∧ d.Coprime p
  · rw [dif_pos h,Finset.mem_singleton,pratt_label_affine_root_iff d m p h.2]
    exact or_congr Iff.rfl ⟨fun H=>⟨h.1,H⟩,And.right⟩
  · rw [dif_neg h]
    simp only [Finset.not_mem_empty,or_false]
    refine ⟨Or.inl,?_⟩
    rintro (H|⟨hb,hpSum⟩)
    · exact H
    · exfalso
      have hn : ¬d.Coprime p := fun hc=>h ⟨hb,hc⟩
      have hd : p∣d := by
        by_contra hD
        exact hn ((hp.coprime_iff_not_dvd.mpr hD).symm)
      have hdm : p∣d*m := dvd_mul_of_dvd_left hd m
      have h1 : p∣1 := (Nat.dvd_add_iff_left hdm).mpr (by simpa [Nat.add_comm] using hpSum)
      exact hp.ne_one (Nat.dvd_one.mp h1)

theorem pratt_label_absent_and_affine_card (d p : ℕ) (hp : p.Prime) (a b : Prop) :
    (prattLabelAbsentAndAffineResidues d p a b).card =
      (if a then 1 else 0)+(if b ∧ ¬p∣d then 1 else 0) := by
  classical
  have hCop : d.Coprime p↔¬p∣d := by rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
  have h0 (h : d.Coprime p) :
      -((((ZMod.unitOfCoprime d h)⁻¹ : (ZMod p)ˣ)):ZMod p) ≠ 0 := by
    intro H
    have HH := (pratt_label_affine_root_iff d 0 p h).mp (by simpa using H.symm)
    simp only [mul_zero,zero_add,Nat.dvd_one] at HH
    exact hp.ne_one HH
  unfold prattLabelAbsentAndAffineResidues
  by_cases ha : a <;> by_cases h : b ∧ d.Coprime p
  · have hb' : b ∧ ¬p∣d := ⟨h.1,hCop.mp h.2⟩
    rw [dif_pos h,if_pos ha,if_pos hb']
    rw [show ({0}:Finset (ZMod p))∪
        {-((((ZMod.unitOfCoprime d h.2)⁻¹ : (ZMod p)ˣ)):ZMod p)} =
      insert (-((((ZMod.unitOfCoprime d h.2)⁻¹ : (ZMod p)ˣ)):ZMod p)) {0} by
        ext x; simp [or_comm]]
    rw [Finset.card_insert_of_not_mem (fun hx=>h0 h.2 (Finset.mem_singleton.mp hx)),
      Finset.card_singleton]
    simp [ha]
  · have hb' : ¬(b ∧ ¬p∣d) := fun h'=>h ⟨h'.1,hCop.mpr h'.2⟩
    rw [dif_neg h,if_pos ha,if_neg hb']
    simp [ha]
  · have hb' : b ∧ ¬p∣d := ⟨h.1,hCop.mp h.2⟩
    rw [dif_pos h,if_neg ha,if_pos hb']
    simp [ha]
  · have hb' : ¬(b ∧ ¬p∣d) := fun h'=>h ⟨h'.1,hCop.mpr h'.2⟩
    rw [dif_neg h,if_neg ha,if_neg hb']
    simp [ha]

#print axioms pratt_label_absent_and_affine_mem
#print axioms pratt_label_absent_and_affine_card
end
end Pratt
