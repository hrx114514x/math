import Suite.PrattV14DenominatorPatternMass
import Suite.PrattV14FrequencyCongruence

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
variable {X I B : Type*} [Fintype I] [LinearOrder I] [Fintype B]

/-- Exact reciprocal conductor summation with a bounded set B of
    small-prime records and I ordered large-prime factor positions.
    The unit pad 1 is allowed in unused factor slots and costs exactly one;
    each large prime dividing the conductor is charged only once, and
    the original tuple must be recoverable from its two records. -/
theorem conductor_reciprocal_sum_of_padded_encoding (S : Finset X) (P : Finset ℕ)
    (hP : ∀ p∈P,p=1 ∨ p.Prime) (small : X→B) (large : X→I→↥P) (D : X→ℕ)
    (hInj : Set.InjOn (fun x => (small x,large x)) (↑S : Set X))
    (hD : ∀ x∈S,0<D x) (hDiv : ∀ x∈S,∀ i,(large x i).val ∣ D x) :
    (∑ x∈S,1/(D x:ℝ)) ≤
      (Fintype.card B:ℝ)*(Fintype.card I:ℝ)^(Fintype.card I)*
        (1+∑ p∈P,1/(p:ℝ))^(Fintype.card I) := by
  classical
  let w (p : ↥P) := 1/(p.val:ℝ)
  let mass (f : I→↥P) := ∏ p∈(Finset.univ : Finset I).image f,w p
  have hmass (f : I→↥P) : 0≤mass f :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  let encode (x : X) := (small x,large x)
  have bound (x : X) (hx : x∈S) : 1/(D x:ℝ)≤mass (large x) := by
    let Q := (Finset.univ : Finset I).image (large x)
    let V := Q.map (Function.Embedding.subtype (fun p=>p∈P))
    have hpV (p : ℕ) (hp : p∈V) : p=1 ∨ p.Prime := by
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hp
      exact hP _ a.prop
    have hd : (∏ p∈V,p)∣D x := by
      apply Finset.prod_dvd_of_isRelPrime
      · intro p hp q hq hne
        apply Nat.coprime_iff_isRelPrime.mp
        rcases hpV p hp with rfl | hpr
        · simp
        rcases hpV q hq with rfl | hqr
        · simp
        exact (Nat.coprime_primes hpr hqr).mpr hne
      · intro p hp
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hp
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
        exact hDiv x hx i
    have hprod : 0<(∏ p∈V,p:ℕ) := Finset.prod_pos (fun p hp => by
      rcases hpV p hp with rfl | h
      · decide
      · exact h.pos)
    have hle : (∏ p∈V,p:ℕ)≤D x := Nat.le_of_dvd (hD x hx) hd
    have Hrec := one_div_le_one_div_of_le (show (0:ℝ)<((∏ p∈V,p:ℕ):ℝ) by exact_mod_cast hprod)
      (show ((∏ p∈V,p:ℕ):ℝ)≤D x by exact_mod_cast hle)
    have Hm : (1:ℝ)/((∏ p∈V,p:ℕ):ℝ)=mass (large x) := by
      rw [Nat.cast_prod,one_div,← Finset.prod_inv_distrib,Finset.prod_map]
      simp [mass,w,one_div,Q]
    exact Hrec.trans_eq Hm
  have H : (∑ x∈S,mass (large x)) =
      ∑ a∈S.image encode,mass a.2 := by
    rw [Finset.sum_image (fun x hx y hy H => hInj hx hy H)]
  calc
    _ ≤ ∑ x∈S,mass (large x) := Finset.sum_le_sum bound
    _ = ∑ a∈S.image encode,mass a.2 := H
    _ ≤ ∑ a : B × (I→↥P),mass a.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _=>hmass a.2)
    _ = (Fintype.card B:ℝ)*(∑ f : I→↥P,mass f) := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : B,∑ f : I→↥P,mass f) = _
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    _ ≤ _ := by
      have Hq := denominator_pattern_mass_bound (I:=I) w (fun _=>by positivity)
      have Hp : (∑ p : ↥P,w p)=∑ p∈P,1/(p:ℝ) := Finset.sum_coe_sort P (fun p : ℕ=>1/(p:ℝ))
      rw [Hp] at Hq
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left Hq (show (0:ℝ)≤Fintype.card B by positivity)

#print axioms conductor_reciprocal_sum_of_padded_encoding
end
end Pratt
