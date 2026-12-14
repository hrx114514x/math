import Suite.PrattV40QuantitativeTwoSegmentMass
import Suite.PrattV40QuantitativeActualProfiles
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

theorem endpointMultiplicity_le_supportRadical (P : Finset ℕ)
    (hp : ∀ p : P, p.val.Prime) (M : ℕ) (hM : M ≠ 0) :
    endpointMultiplicity P M ≤ supportRadical M := by
  classical
  let W := P.filter (fun p => p ∣ M)
  have hsub : W ⊆ M.primeFactors := by
    intro p h
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨hp ⟨p,h1⟩,h2,hM⟩
  unfold endpointMultiplicity supportRadical
  have he0 : (∏ p : P, if p.val ∣ M then p.val-1 else 1) =
      ∏ p ∈ P, if p ∣ M then p-1 else 1 :=
    Finset.prod_coe_sort P (fun p => if p ∣ M then p-1 else 1)
  rw [he0]
  have he : (∏ p ∈ P, if p ∣ M then p-1 else 1) = ∏ p ∈ W, (p-1) := by
    change _ = ∏ p ∈ P.filter (fun p => p ∣ M), (p-1)
    rw [Finset.prod_filter]
  rw [he]
  apply le_trans (Finset.prod_le_prod' (f := fun p => p-1) (g := id) (fun p _ => Nat.sub_le p 1))
  apply Finset.prod_le_prod_of_subset_of_one_le' hsub
  intro p h _
  exact (Nat.prime_of_mem_primeFactors h).one_lt.le

/-- Original light-prefix entropy transfer for a fixed target residue
vector: if all qualifying products exceed its modulus, the fixed-product
mass bounds sum at most 2 × radical-cap × profile-count divided by modulus. -/
theorem prefix_target_profile_entropy {X : Type*} (W : Finset X)
    (f : X → ℕ) (w : X → ℝ) (P : ℕ) (hP : 0 < P) (R B : ℝ) (hR : 0 ≤ R)
    (hB : ((W.image f).card : ℝ) ≤ B)
    (hM : ∀ m ∈ W.image f, P ≤ m)
    (hbound : ∀ m ∈ W.image f, (∑ x ∈ W.filter (fun x => f x = m), w x) ≤
      ((m:ℝ)/P+1)*R/m) :
    (∑ x ∈ W, w x) ≤ 2*R*B/P := by
  classical
  have hP' : (0:ℝ) < P := by exact_mod_cast hP
  have hfib (m : ℕ) (hm : m ∈ W.image f) :
      ((m:ℝ)/P+1)*R/m ≤ 2*R/P := by
    have hm' : (0:ℝ) < m := by exact_mod_cast hP.trans_le (hM m hm)
    have hPm : (P:ℝ) ≤ m := by exact_mod_cast hM m hm
    have ht : (1:ℝ) ≤ (m:ℝ)/P := (le_div_iff₀ hP').2 (by simpa only [one_mul] using hPm)
    calc
      _ ≤ (2*((m:ℝ)/P))*R/m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hR) hm'.le
      _ = _ := by field_simp <;> ring
  calc
    ∑ x ∈ W, w x = ∑ m ∈ W.image f, ∑ x ∈ W.filter (fun x => f x = m), w x := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem f hx) _
    _ ≤ ∑ _m ∈ W.image f, 2*R/P :=
      Finset.sum_le_sum (fun m hm => (hbound m hm).trans (hfib m hm))
    _ = ((W.image f).card:ℝ)*(2*R/P) := by simp
    _ ≤ B*(2*R/P) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := by ring

/-- Genuine finite smooth prefix weight after imposing all source
qualifying product and radical restrictions, and fixing a target vector. -/
theorem actual_prefix_target_entropy (P T : Finset ℕ) (a : P → ℕ) (v : ℕ → ℕ)
    (X : Finset (List ℕ × ((P → ℕ) × List (P → ℕ))))
    (R B : ℝ) (hR : 0 ≤ R) (hp : ∀ p ∈ P, p.Prime) (hT : T ⊆ P)
    (hB : ((X.image (fun x => Pratt.wordMultiplier x.1)).card : ℝ) ≤ B)
    (hM : ∀ x ∈ X, ∏ p ∈ T, p ≤ Pratt.wordMultiplier x.1)
    (hRad : ∀ x ∈ X, (supportRadical (Pratt.wordMultiplier x.1):ℝ) ≤ R)
    (hX : ∀ x ∈ X, NormalizedTrace P x.1 x.2.1 x.2.2 ∧
      x.2.2.head? = some a ∧ (∀ p : P, 0 < x.2.1 p ∧ x.2.1 p < p.val) ∧
      (∀ z ∈ x.2.2, ∀ p : P, ¬p.val ∣ z p) ∧
      (∀ m ∈ x.1, 2 ≤ m ∧ ∀ p, p.Prime → p ∣ m → p ∈ P) ∧
      (∀ p : P, p.val ∈ T → x.2.1 p ≡ v p.val [MOD p.val])) :
    (∑ x ∈ X, (1 : ℝ)/Pratt.wordMultiplier x.1) ≤
      2*R*B/(∏ p ∈ T, p : ℕ) := by
  classical
  let f := fun x : List ℕ × ((P → ℕ) × List (P → ℕ)) => Pratt.wordMultiplier x.1
  let Q := ∏ p ∈ T, p
  have hQ : 0 < Q := Finset.prod_pos (fun p h => (hp p (hT h)).pos)
  have hM' (m : ℕ) (hm : m ∈ X.image f) : Q ≤ m := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
    exact hM x hx
  apply prefix_target_profile_entropy X f (fun x => (1 : ℝ)/f x) Q hQ R B hR hB hM'
  intro m hm
  let Y := X.filter (fun x => f x = m)
  have hmp : 0 < m := hQ.trans_le (hM' m hm)
  have hmass := normalized_trace_target_mass P T m a v Y hp hT hmp (by
    intro x hx
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := hX x (Finset.mem_filter.mp hx).1
    exact ⟨ha,hb,hc,hd,he,(Finset.mem_filter.mp hx).2,hf⟩)
  have hRe : (endpointMultiplicity P m : ℝ) ≤ R := by
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hm
    have h1 : (endpointMultiplicity P m : ℝ) ≤ supportRadical m := by
      exact_mod_cast endpointMultiplicity_le_supportRadical P (fun p => hp p p.property) m hmp.ne'
    refine h1.trans ?_
    rw [← he]
    exact hRad x hx
  calc
    _ = ∑ _x ∈ Y, (1:ℝ)/m := Finset.sum_congr rfl
      (fun x hx => congrArg (fun k : ℕ => (1:ℝ)/k) (Finset.mem_filter.mp hx).2)
    _ ≤ _ := hmass.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hRe (by positivity)) (by positivity))

#print axioms actual_prefix_target_entropy

#print axioms endpointMultiplicity_le_supportRadical
#print axioms prefix_target_profile_entropy
end
end QuantitativePratt
