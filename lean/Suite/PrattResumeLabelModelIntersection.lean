import Suite.PrattV14PrimeCRT
import Suite.PrattV14UpperSieveExpansion
import Suite.PrattV14ResidueIntervalCount

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- The true affine congruence d*m+1 for any admissible prime subset is a
single residue modulo their product, with interval endpoint error ≤1. -/
theorem pratt_label_model_intersection_count (P : Finset ℕ) (q N d : ℕ)
    (hP : ∀ p∈P,p.Prime) (hD : ∀ p∈P,¬p∣d) :
    |((((Finset.range N).filter (fun i=>∀ p∈P,p∣d*(q+i)+1)).card):ℝ)-
      (N:ℝ)*(∏ p∈P,(1/(p:ℝ)))|≤1 := by
  let D := ∏ p∈P,p
  have hD₀ : 0<D := Finset.prod_pos (fun p hp=>(hP p hp).pos)
  letI : NeZero D := ⟨hD₀.ne'⟩
  have hPrim : D.primeFactors=P := Nat.primeFactors_prod hP
  have hSq : Squarefree D := distinct_prime_product_squarefree P hP
  have hC : d.Coprime D := Nat.Coprime.prod_right (fun p hp=>
    ((hP p hp).coprime_iff_not_dvd.mpr (hD p hp)).symm)
  let u : (ZMod D)ˣ := ZMod.unitOfCoprime d hC
  let r : ZMod D := -((u⁻¹ : (ZMod D)ˣ):ZMod D)
  have hu : (u:ZMod D)=(d:ZMod D) := ZMod.coe_unitOfCoprime d hC
  have hV (m : ℕ) : (∀ p∈P,p∣d*m+1) ↔ ((m:ZMod D)=r) := by
    rw [←hPrim,←squarefree_dvd_iff_all_primeFactors hSq,←ZMod.natCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [←hu]
    constructor
    · intro H
      have H' : (u:ZMod D)*(m:ZMod D)= -1 := by linear_combination H
      calc
        _ = ((u⁻¹ : (ZMod D)ˣ):ZMod D)*((u:ZMod D)*(m:ZMod D)) := by
          rw [←mul_assoc,Units.inv_mul,one_mul]
        _ = r := by rw [H',mul_neg,mul_one]
    · intro H
      rw [H]
      unfold r
      rw [mul_neg,Units.mul_inv,neg_add_cancel]
  have E : (Finset.range N).filter (fun i=>∀ p∈P,p∣d*(q+i)+1)=
      (Finset.range N).filter (fun i=>((q+i:ℕ):ZMod D)∈({r} : Finset (ZMod D))) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_singleton,hV]
  rw [E]
  have H := residue_set_interval_endpoint_bound D q N ({r} : Finset (ZMod D))
  rw [Finset.card_singleton,Nat.cast_one,mul_one] at H
  have HB : (∏ p∈P,(1/(p:ℝ)))=1/(D:ℝ) := by
    unfold D
    rw [Nat.cast_prod]
    simp only [one_div,Finset.prod_inv_distrib]
  rwa [HB,mul_one_div] 

#print axioms pratt_label_model_intersection_count
end
end Pratt
