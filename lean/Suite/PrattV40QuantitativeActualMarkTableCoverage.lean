import Suite.PrattV40QuantitativeParentPairMarkPredicate
import Suite.PrattV40QuantitativeActualAllClockJointMass

namespace QuantitativePratt
open Classical
noncomputable section

theorem source_full_pair_marks_cover_time {Ω : Type*} (G : Finset Ω) (ρ : Ω → ℝ)
    (C : ℕ → Ω → ℕ) {P T : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (hT : ∀ p ∈ T,p.Prime) (b : Pratt.PrattFKLState P) (p q : P)
    (hp : p.val ∈ T) (hq : q.val ∈ T) (hneq : p ≠ q)
    (s J j l : ℕ) (hj : j ∈ (Finset.range J).image (fun a => s+a+1))
    (hl : l ∈ (Finset.range J).image (fun a => s+a+1)) :
    letI : NeZero p.val := ⟨(hP _ p.property).ne_zero⟩
    letI : NeZero q.val := ⟨(hP _ q.property).ne_zero⟩
    (sourceParentPivotDigit hP b p,sourceParentPivotDigit hP b q) ∈
      sourcePairMarkDigits G p.val q.val ρ (C j) (C l) →
    sourceIsParentMarkedPair hP b (sourceFullPairClockMarks T hT G ρ
      (fun a => C (s+a+1)) J) p q := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hl
  intro hm
  rw [sourceIsParentMarkedPair_known hP b _ p q hp hq hneq]
  exact Finset.mem_biUnion.mpr ⟨(a,d),Finset.mem_product.mpr ⟨ha,hd⟩,hm⟩

set_option maxHeartbeats 500000 in
theorem source_full_single_marks_avoid_time {Ω : Type*} (G : Finset Ω) (ρ : Ω → ℝ)
    (C : ℕ → Ω → ℕ) {P T : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (hT : ∀ p ∈ T,p.Prime) (b : Pratt.PrattFKLState P) (p : P) (hp : p.val ∈ T)
    (s J j : ℕ) (hj : j ∈ (Finset.range J).image (fun a => s+a+1)) :
    sourceParentPivotDigit hP b p ∉ sourceFullSingleClockMarks T hT G ρ (fun a => C (s+a+1)) J ⟨p.val,hp⟩ →
    letI : NeZero p.val := ⟨(hP _ p.property).ne_zero⟩
    sourceParentPivotDigit hP b p ∉ sourceSingleMarkDigits G p.val ρ (C j) := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
  intro hm ht
  apply hm
  exact Finset.mem_biUnion.mpr ⟨a,ha,ht⟩

theorem sourceFiniteJointMass_nonneg {Ω : Type*} (G : Finset Ω) (ρ : Ω → ℝ)
    (hρ : ∀ t ∈ G,0 ≤ ρ t) (C D : Ω → ℕ) (p q x y : ℕ) :
    0 ≤ sourceFiniteJointMass G ρ C D p q x y := by
  rw [sourceFiniteJointMass_eq_filter]
  exact Finset.sum_nonneg (fun t ht => hρ t (Finset.mem_filter.mp ht).1)

#print axioms source_full_pair_marks_cover_time
#print axioms source_full_single_marks_avoid_time
end
end QuantitativePratt
