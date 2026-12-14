import Suite.PrattResumeLabelDivisorCube
import Suite.PrattResumeLabelWeightedCofactor

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

/-- High-divisor part of the marked-cofactor transform. It is enough
    that each pair (a,h) is distinct and ah lies in the ambient range.
    Precisely the cube of the number of divisors absorbs the large-h
    tail. No cofactor cancellation is invoked in this part. -/
theorem pratt_marked_divisor_high_tail (X : ℕ) (S : Finset (ℕ×ℕ))
    (W ρ Δ : ℕ→ℝ) (A B R : ℝ)
    (hA : 0≤A) (hB : 0≤B) (hR : 0<R)
    (hW : ∀ d,|W d|≤A) (hρ : ∀ v,|ρ v|≤1)
    (hS : ∀ z∈S,0<z.1 ∧ 0<z.2 ∧ z.1*z.2≤X ∧
      R≤(z.2.divisors.card:ℝ) ∧ |Δ (z.1*z.2)|≤B) :
    |∑ z∈S,prattMarkedCoefficient W ρ z.2*Δ (z.1*z.2)|≤
      (A*B/R)*((X:ℝ)*(1+Real.log (X:ℝ))^7) := by
  classical
  let N := Finset.Icc 1 X
  let f (z : ℕ×ℕ) := z.1*z.2
  let V (n : ℕ) := S.filter (fun z=>f z=n)
  have hMaps : ∀ z∈S,f z∈N := by
    intro z hz
    have H := hS z hz
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos H.1 H.2.1,H.2.2.1⟩
  have hCard (n : ℕ) (hn : n∈N) : ((V n).card:ℝ)≤n.divisors.card := by
    have hn' : 0<n := (Finset.mem_Icc.mp hn).1
    have Hsub : (V n).image Prod.snd ⊆ n.divisors := by
      intro h hh
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hh
      have HE := (Finset.mem_filter.mp hz).2
      apply Nat.mem_divisors.mpr
      refine ⟨⟨z.1,?_⟩,hn'.ne'⟩
      exact HE.symm.trans (Nat.mul_comm _ _)
    have HInj : ∀ u∈V n,∀ v∈V n,u.2=v.2→u=v := by
      intro u hu v hv H
      have huN := (Finset.mem_filter.mp hu).2
      have hvN := (Finset.mem_filter.mp hv).2
      have hV := (hS v (Finset.mem_filter.mp hv).1).2.1
      change u.1*u.2=n at huN
      change v.1*v.2=n at hvN
      have E : u.1*v.2=v.1*v.2 := by
        rw [←H]
        exact huN.trans (by simpa only [←H] using hvN.symm)
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hV E) H
    have HH := Finset.card_le_card Hsub
    rw [Finset.card_image_of_injOn HInj] at HH
    exact_mod_cast HH
  have hTerm (n : ℕ) (hn : n∈N) (z : ℕ×ℕ) (hz : z∈V n) :
      |prattMarkedCoefficient W ρ z.2*Δ (f z)|≤(A*B/R)*(n.divisors.card:ℝ)^2 := by
    obtain ⟨hz,hF⟩:=Finset.mem_filter.mp hz
    have hn' : 0<n := (Finset.mem_Icc.mp hn).1
    have H := hS z hz
    have hDiv : z.2∣n := ⟨z.1,hF.symm.trans (Nat.mul_comm _ _)⟩
    have HC : (z.2.divisors.card:ℝ)≤(n.divisors.card:ℝ) := by
      exact_mod_cast Finset.card_le_card
        (show z.2.divisors⊆n.divisors from fun d hd=>
          Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans hDiv,hn'.ne'⟩)
    have hT : R≤(n.divisors.card:ℝ) := H.2.2.2.1.trans HC
    have hhN : 0≤(n.divisors.card:ℝ) := by positivity
    rw [abs_mul]
    calc
      _ ≤ (A*(n.divisors.card:ℝ))*B := by
        apply mul_le_mul _ H.2.2.2.2 (abs_nonneg _) (by positivity)
        exact (pratt_marked_coefficient_bound _ _ _ hA hW hρ _).trans (mul_le_mul_of_nonneg_left HC hA)
      _ = (A*B/R)*(R*(n.divisors.card:ℝ)) := by field_simp [hR.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hT hhN).trans_eq (by ring)) (by positivity)
  calc
    _ ≤ ∑ z∈S,|prattMarkedCoefficient W ρ z.2*Δ (f z)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n∈N,∑ z∈V n,|prattMarkedCoefficient W ρ z.2*Δ (f z)| :=
      (Finset.sum_fiberwise_of_maps_to hMaps _).symm
    _ ≤ ∑ n∈N,(A*B/R)*(n.divisors.card:ℝ)^3 := by
      apply Finset.sum_le_sum
      intro n hn
      calc
        _ ≤ ∑ z∈V n,(A*B/R)*(n.divisors.card:ℝ)^2 :=
          Finset.sum_le_sum (fun z hz=>hTerm n hn z hz)
        _ = ((V n).card:ℝ)*((A*B/R)*(n.divisors.card:ℝ)^2) := by simp
        _ ≤ (n.divisors.card:ℝ)*((A*B/R)*(n.divisors.card:ℝ)^2) :=
          mul_le_mul_of_nonneg_right (hCard n hn) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (pratt_divisor_cube_summatory X) (by positivity)

#print axioms pratt_marked_divisor_high_tail
end
end Pratt
