import Suite.PrattV40QuantitativeActualMarkMomentLedger
import Suite.PrattV40QuantitativeMoments
import Suite.PrattV40QuantitativeActualMultiCountableContinuation

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

/-- The two moment identities on the original low virtual history law,
centered at the reciprocal prime load. In particular the signed
centered pair ledger survives summation, rather than being replaced
with an upper bound on the uncentered moment. -/
theorem actual_multi_centered_block_moments {P L : Finset ℕ}
    (hLP : L ⊆ P) (hL : ∀ p∈L,p.Prime) (h2 : 2∈L)
    (m : ℕ) (b : Pratt.PrattFKLState P) (n eta : ℝ) (s : ℕ)
    (F : Finset (P×ℕ)) :
    let c := restrictFKLState hLP b
    let G := sourceMultiVirtualFinset hL h2 m c n eta s
    let ρ := fun t=> (smoothHistoryWeight hL m c t).toReal
    let C := sourceActualSolidOffset hL m c
    let x := normalizedFKLState b
    let u := fun a : P×ℕ => 1/(a.1.val:ℝ)
    let S := fun a : P×ℕ => sourceResidueSingleMass G ρ (C a.2) a.1.val (x a.1)
    let J := fun a d : P×ℕ =>
        sourceFiniteJointMass G ρ (C a.2) (C d.2) a.1.val d.1.val (x a.1) (x d.1)
    let W := ∑ t∈G,ρ t
    let Λ := ∑ a∈F,u a
    let Z := fun t=>∑ a∈F,natResidueHit a.1.val (x a.1) (C a.2 t)
    (∑ t∈G,ρ t*(Z t-Λ)) = ∑ a∈F,(S a-W*u a) ∧
    (∑ t∈G,ρ t*(Z t-Λ)^2) =
      ∑ a∈F,∑ d∈F,(J a d-u d*S a-u a*S d+W*u a*u d) := by
  intro c G ρ C x u S J W Λ Z
  let z := fun t (a : P×ℕ) => natResidueHit a.1.val (x a.1) (C a.2 t)
  have H := residue_hit_moments G F ρ (fun t a=>z t a-u a)
  have hZ (t) : (∑ a∈F,(z t a-u a))=Z t-Λ := Finset.sum_sub_distrib
  simp only [hZ] at H
  constructor
  · refine H.1.trans (Finset.sum_congr rfl (fun a _=>?_))
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    rfl
  · refine H.2.trans (Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun d _=>?_)))
    calc
      _ = ∑ t∈G,(ρ t*z t a*z t d-u d*(ρ t*z t a)-u a*(ρ t*z t d)+ρ t*u a*u d) := by
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
          ← Finset.mul_sum,← Finset.sum_mul]
        rfl

/-- Before/after clock blocks can use different target sets. The
mixed moment on a single actual virtual row is the signed rectangular
sum of the canonical centered pair entries; no independence is used. -/
theorem actual_multi_centered_cross_block {P L : Finset ℕ}
    (hLP : L ⊆ P) (hL : ∀ p∈L,p.Prime) (h2 : 2∈L)
    (m : ℕ) (b : Pratt.PrattFKLState P) (n eta : ℝ) (s : ℕ)
    (F D : Finset (P×ℕ)) :
    let c := restrictFKLState hLP b
    let G := sourceMultiVirtualFinset hL h2 m c n eta s
    let ρ := fun t=> (smoothHistoryWeight hL m c t).toReal
    let C := sourceActualSolidOffset hL m c
    let x := normalizedFKLState b
    let u := fun a : P×ℕ => 1/(a.1.val:ℝ)
    let S := fun a : P×ℕ => sourceResidueSingleMass G ρ (C a.2) a.1.val (x a.1)
    let J := fun a d : P×ℕ =>
        sourceFiniteJointMass G ρ (C a.2) (C d.2) a.1.val d.1.val (x a.1) (x d.1)
    let W := ∑ t∈G,ρ t
    let Z := fun (A : Finset (P×ℕ)) t =>
       (∑ a∈A,natResidueHit a.1.val (x a.1) (C a.2 t))-(∑ a∈A,u a)
    (∑ t∈G,ρ t*Z F t*Z D t) =
      ∑ a∈F,∑ d∈D,(J a d-u d*S a-u a*S d+W*u a*u d) := by
  intro c G ρ C x u S J W Z
  let z := fun t (a : P×ℕ) => natResidueHit a.1.val (x a.1) (C a.2 t)-u a
  have hZ (A : Finset (P×ℕ)) (t) : Z A t = ∑ a∈A,z t a := Finset.sum_sub_distrib.symm
  have hSwap :
      (∑ t∈G,ρ t*Z F t*Z D t) = ∑ a∈F,∑ d∈D,∑ t∈G,ρ t*z t a*z t d := by
    simp_rw [hZ,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm (s := G) (t := D), Finset.sum_comm (s := F) (t := D)]
    apply Finset.sum_congr rfl
    intro d _
    exact Finset.sum_comm
  rw [hSwap]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  calc
    _ = ∑ t∈G,(ρ t*(z t a+u a)*(z t d+u d) -
          u d*(ρ t*(z t a+u a))-u a*(ρ t*(z t d+u d))+ρ t*u a*u d) := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
      simp only [z,sub_add_cancel,S,J,W,sourceResidueSingleMass,sourceFiniteJointMass]

/-- Removing the conditional means from a baseline-centered mixed
moment on the virtual row (a subprobability).  Thus dividing by W turns
the right side into an exact conditional covariance, not just a
baseline-centered product. -/
theorem source_finite_conditional_covariance {Ω : Type*}
    (G : Finset Ω) (ρ A B : Ω → ℝ) (a b : ℝ)
    (hW : (∑ t∈G,ρ t) ≠ 0) :
    let W := ∑ t∈G,ρ t
    let dA := ∑ t∈G,ρ t*(A t-a)
    let dB := ∑ t∈G,ρ t*(B t-b)
    (∑ t∈G,ρ t*(A t-a-dA/W)*(B t-b-dB/W)) =
       (∑ t∈G,ρ t*(A t-a)*(B t-b)) - dA*dB/W := by
  intro W dA dB
  calc
    _ = ∑ t∈G,(ρ t*(A t-a)*(B t-b) -
      (dA/W)*(ρ t*(B t-b))-(dB/W)*(ρ t*(A t-a))+
      ρ t*((dA/W)*(dB/W))) := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
      change _-(dA/W)*dB-(dB/W)*dA+W*((dA/W)*(dB/W)) = _-dA*dB/W
      change W≠0 at hW
      field_simp
      <;> ring

#print axioms source_finite_conditional_covariance

/-- Exact baseline-centered mixed bound for a block with no cross marks. -/
theorem actual_multi_unmarked_centered_cross_block {P L : Finset ℕ}
    (hLP : L ⊆ P) (hP : ∀ p∈P,p.Prime) (hL : ∀ p∈L,p.Prime) (h2 : 2∈L)
    (m : ℕ) (b : Pratt.PrattFKLState P) (n eta : ℝ) (s : ℕ)
    (F D : Finset (P×ℕ)) :
    let c := restrictFKLState hLP b
    let G := sourceMultiVirtualFinset hL h2 m c n eta s
    let ρ := fun t=> (smoothHistoryWeight hL m c t).toReal
    let C := sourceActualSolidOffset hL m c
    let x := normalizedFKLState b
    let u := fun a : P×ℕ => 1/(a.1.val:ℝ)
    let Z := fun (A : Finset (P×ℕ)) t =>
       (∑ a∈A,natResidueHit a.1.val (x a.1) (C a.2 t))-(∑ a∈A,u a)
    (∀ a∈F,∀ d∈D,
      letI : NeZero a.1.val := ⟨(hP _ a.1.property).ne_zero⟩
      letI : NeZero d.1.val := ⟨(hP _ d.1.property).ne_zero⟩
      ((⟨x a.1,(normalizedFKLState_bounds hP b a.1).2⟩ : Fin a.1.val),
       (⟨x d.1,(normalizedFKLState_bounds hP b d.1).2⟩ : Fin d.1.val)) ∉
       sourcePairMarkDigits G a.1.val d.1.val ρ (C a.2) (C d.2)) →
    |∑ t∈G,ρ t*Z F t*Z D t| ≤ (∑ a∈F,u a)*(∑ d∈D,u d) := by
  intro c G ρ C x u Z hm
  let S := fun a : P×ℕ=>sourceResidueSingleMass G ρ (C a.2) a.1.val (x a.1)
  let J := fun a d : P×ℕ=>
      sourceFiniteJointMass G ρ (C a.2) (C d.2) a.1.val d.1.val (x a.1) (x d.1)
  let W := ∑ t∈G,ρ t
  let K := fun a d : P×ℕ=>J a d-u d*S a-u a*S d+W*u a*u d
  have he := actual_multi_centered_cross_block hLP hL h2 m b n eta s F D
  change (∑ t∈G,ρ t*Z F t*Z D t) = ∑ a∈F,∑ d∈D,K a d at he
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a ha
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  letI : NeZero a.1.val := ⟨(hP _ a.1.property).ne_zero⟩
  letI : NeZero d.1.val := ⟨(hP _ d.1.property).ne_zero⟩
  exact source_pair_good_mark_ledger G ρ (C a.2) (C d.2) a.1.val d.1.val
    ⟨x a.1,(normalizedFKLState_bounds hP b a.1).2⟩
    ⟨x d.1,(normalizedFKLState_bounds hP b d.1).2⟩ (hm a ha d hd)

#print axioms actual_multi_unmarked_centered_cross_block

#print axioms actual_multi_centered_cross_block

#print axioms actual_multi_centered_block_moments
end
end QuantitativePratt
