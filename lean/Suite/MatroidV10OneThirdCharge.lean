import Suite.MatroidV10OneThirdPivotAggregate
import Suite.MatroidBounds

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E Ω : Type} [Fintype E] [Fintype Ω] [DecidableEq E]

/-- Aggregate exact Part II charge, keeping the reverse neighbor term
    until the one-for-one expected cancellation. -/
theorem one_third_expected_charge
    (x : E → ℝ) (P : Finset E) (μ : Ω → ℝ) (S : Ω → Finset E)
    (τ d : ℝ) (hτ : 0 < τ) (hx : ∀ e, 0 ≤ x e) (hμ : ∀ o, 0 ≤ μ o)
    (hm : ∀ e, (∑ o ∈ Finset.univ.filter (fun o => e ∈ S o), μ o) = x e/τ)
    (a b c R low : Ω → E → ℕ) (s : Ω → ℝ)
    (hb : ∀ o e, e ∉ S o → 1 ≤ b o e)
    (ha : ∀ o e, e ∉ S o → a o e ≤ b o e)
    (hc : ∀ o e, e ∉ S o → c o e ≤ b o e)
    (hNp : ∀ o e, e ∉ P → c o e = 0)
    (hOne : ∀ o e, e ∉ S o → b o e = 1 → c o e = 0 ∧ a o e ≤ R o e + low o e)
    (hTwo : ∀ o e, e ∈ P → e ∉ S o → b o e=2 → a o e=2 → c o e=2 → 1 ≤ R o e)
    (hId : ∀ f ∈ P, d+1-d*x f =
      τ*(1+∑ o : Ω, μ o*(if f ∈ S o then 0 else (b o f : ℝ)-1)))
    (hSlot : ∀ o, (∑ f ∈ S o ∩ P, (1-d*x f)) ≤ s o +
      ∑ e ∈ Finset.univ \ S o, x e*((a o e : ℝ)-R o e))
    (hLow : (∑ o : Ω, μ o*(∑ e ∈ Finset.univ \ S o, x e*(low o e : ℝ))) ≤
      ∑ o : Ω, μ o*(∑ e ∈ Finset.univ \ S o, x e*(c o e : ℝ))) :
    (τ-d)*rankLoad x P ≤ τ*(∑ o : Ω, μ o*(s o +
      2*(∑ e ∈ Finset.univ \ S o, x e*((b o e : ℝ)-1)))) := by
  classical
  let xDup (o : Ω) := ∑ f ∈ P, x f*(if f ∈ S o then 0 else (b o f : ℝ)-1)
  let kDup (o : Ω) := ∑ e ∈ Finset.univ \ S o, x e*((b o e : ℝ)-1)
  let loss (o : Ω) := ∑ e ∈ Finset.univ \ S o, x e*(low o e : ℝ)
  let chg (o : Ω) := ∑ e ∈ Finset.univ \ S o, x e*(c o e : ℝ)
  have hSum (o : Ω) : xDup o =
      ∑ f ∈ Finset.univ \ S o, x f*(if f∈P then (b o f : ℝ)-1 else 0) := by
    unfold xDup
    have hEq : P = (Finset.univ : Finset E).filter (fun e => e ∈ P) := (Finset.filter_univ_mem P).symm
    conv_lhs => rw [hEq,Finset.sum_filter]
    conv_rhs => rw [Finset.sdiff_eq_filter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : f∈P <;> by_cases hs : f∈S o <;> simp [hf,hs]
  have hCount (o : Ω) (e : E) (he : e ∉ S o) :
      (a o e : ℝ)-R o e-(if e∈P then (b o e : ℝ)-1 else 0) ≤
        2*((b o e : ℝ)-1)+(low o e : ℝ)-c o e := by
    by_cases h1 : b o e=1
    · obtain ⟨hC,hA⟩ := hOne o e he h1
      have hAR : (a o e : ℝ) ≤ (R o e : ℝ) + (low o e : ℝ) := by exact_mod_cast hA
      simp only [h1,hC,Nat.cast_one,Nat.cast_zero,sub_self,ite_self,mul_zero,zero_add,sub_zero]
      linarith
    have h2 : 2 ≤ b o e := by have h3 := hb o e he; omega
    let δ : ℤ := if e∈P then 1 else 0
    have hz : (a o e : ℤ) - R o e + c o e - δ*((b o e : ℤ)-1) ≤ 2*((b o e : ℤ)-1) := by
      apply pivot_count_bound
      · exact_mod_cast h2
      · exact_mod_cast ha o e he
      · exact_mod_cast hc o e he
      · exact_mod_cast (Nat.zero_le (R o e))
      · by_cases hp : e∈P <;> simp [δ,hp]
      · intro hp
        have hNp' : e∉P := fun h => by simp [δ,h] at hp
        exact_mod_cast hNp o e hNp'
      · intro hp hB hA hC
        have hP' : e∈P := by
          apply Classical.byContradiction
          intro h
          simp [δ,h] at hp
        exact_mod_cast hTwo o e hP' he (by exact_mod_cast hB) (by exact_mod_cast hA) (by exact_mod_cast hC)
    have hz' : (a o e : ℝ) - R o e + c o e - (δ : ℝ)*((b o e : ℝ)-1) ≤ 2*((b o e : ℝ)-1) := by
      exact_mod_cast hz
    have hlo : (0 : ℝ) ≤ low o e := Nat.cast_nonneg _
    by_cases hp : e∈P
    · simp [δ,hp] at hz' ⊢
      linarith
    · simp [δ,hp] at hz' ⊢
      linarith
  have hPt (o : Ω) : (∑ f ∈ S o ∩ P, (1-d*x f)) - xDup o ≤ s o + 2*kDup o + loss o - chg o := by
    have hh := Finset.sum_le_sum (s := Finset.univ \ S o) (fun e he =>
      mul_le_mul_of_nonneg_left (hCount o e (Finset.mem_sdiff.mp he).2) (hx e))
    simp only [mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hh
    dsimp [kDup,loss,chg]
    simp_rw [show ∀ z : ℝ, ∀ a, z*(2*a) = 2*(z*a) from fun _ _ => by ring,
      ← Finset.mul_sum] at hh
    rw [hSum]
    have hSlot' := hSlot o
    simp only [mul_sub,Finset.sum_sub_distrib,mul_one] at hSlot' ⊢
    simp only [mul_one] at hh
    linarith only [hh,hSlot']
  let lead (o : Ω) := ∑ f ∈ S o ∩ P, (1-d*x f)
  have hExp := Finset.sum_le_sum (s := Finset.univ) (fun o _ => mul_le_mul_of_nonneg_left
    (show lead o - xDup o ≤ s o + 2*kDup o + loss o - chg o from hPt o) (hμ o))
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hExp
  simp_rw [show ∀ z : ℝ, ∀ a, z*(2*a) = 2*(z*a) from fun _ _ => by ring, ← Finset.mul_sum] at hExp
  change (∑ o : Ω, μ o*loss o) ≤ ∑ o : Ω, μ o*chg o at hLow
  have hKey : (∑ o : Ω, μ o*(∑ f ∈ S o ∩ P, (1-d*x f))) - (∑ o : Ω, μ o * xDup o) ≤
      ∑ o : Ω, μ o*(s o + 2*kDup o) := by
    change (∑ o : Ω, μ o*lead o) - (∑ o : Ω, μ o*xDup o) ≤ _
    simp only [mul_add,Finset.sum_add_distrib]
    simp_rw [show ∀ z : ℝ, ∀ a, z*(2*a) = 2*(z*a) from fun _ _ => by ring, ← Finset.mul_sum]
    linarith
  have hA := one_third_simple_pivot_aggregate x P μ S τ d hτ hm b hId
  have h := mul_le_mul_of_nonneg_left hKey hτ.le
  rw [mul_sub,hA] at h
  change (τ-d)*rankLoad x P ≤ _
  linarith only [h]

#print axioms one_third_expected_charge
end
end MatroidBounds
