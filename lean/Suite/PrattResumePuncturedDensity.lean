import Suite.PrattResumeMertensPrefix
import Suite.PrattResumeDiscriminantMass
import Suite.PrattV14EulerPrimeProduct

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000

/-- The Euler density after omitting the small-prime prefix and genuinely
    bad discriminant factors. Both omissions are quantified in the sense
    required by the manuscript's multilinear sieve. -/
theorem pratt_punctured_prime_density (Y Z D : ℕ) (hY : 2≤Y) (hYZ : Y≤Z) (hD : 0<D)
    (Bad : Finset ℕ) (hBad : Bad⊆(cutoffPrimes Z) \ (cutoffPrimes Y))
    (hF : Bad⊆D.primeFactors) :
    (∏ p ∈ (((cutoffPrimes Z) \ (cutoffPrimes Y)) \ Bad),(1-1/(p:ℝ))) ≤
      (1+Real.log (Y:ℝ))*Real.exp (8+2*(Real.log (D:ℝ)/((Y:ℝ)*Real.log (Y:ℝ))))/
        Real.log ((Z+1:ℕ):ℝ) := by
  classical
  let S := cutoffPrimes Y
  let V := cutoffPrimes Z
  let G := (V \ S) \ Bad
  let B (p : ℕ) : ℝ := 1-1/(p:ℝ)
  let β := Real.log (D:ℝ)/((Y:ℝ)*Real.log (Y:ℝ))
  let A := 1+Real.log (Y:ℝ)
  have hZ0 : 0 < Z := by omega
  have hY1 : (1:ℝ)<Y := by exact_mod_cast (by omega : 1<Y)
  have hLL : 0<Real.log ((Z+1:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<Z+1))
  have hA : 0<A := by unfold A; linarith [Real.log_pos hY1]
  have hSub : S⊆V := by
    intro p hp
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have H := Finset.mem_range.mp hi; omega),hp⟩
  have hS0 (p : ℕ) (hp : p∈S) : p.Prime ∧ p≤Y :=
    ⟨(Finset.mem_filter.mp hp).2,Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)⟩
  have hS₁ : Real.exp (-8)/A≤∏ p ∈ S,B p := pratt_mertens_prefix_lower S Y hY hS0
  have hBadY (p : ℕ) (hp : p∈Bad) : Y<p := by
    obtain ⟨hV,hS⟩ := Finset.mem_sdiff.mp (hBad hp)
    by_contra h
    exact hS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(Finset.mem_filter.mp hV).2⟩)
  have hMass : (∑ p ∈ Bad,1/(p:ℝ))≤β :=
    pratt_discriminant_large_factor_mass D hD Bad Y hY1 hF
      (fun p hp => by exact_mod_cast (hBadY p hp).le)
  have hBad₁ : Real.exp (-2*β)≤∏ p ∈ Bad,B p := by
    have H := bandDensity_exponential_lower Bad (fun p => 1/(p:ℝ)) (1/2:ℝ) (by norm_num) (by
      intro p hp
      have hP : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hF hp)).two_le
      exact ⟨by positivity,div_le_div_of_nonneg_left zero_le_one (by norm_num) hP⟩)
    refine (Real.exp_le_exp.mpr ?_).trans H
    change -2*β≤(-(∑ p ∈ Bad,1/(p:ℝ)))/(1-(1/2:ℝ))
    rw [show (1-(1/2):ℝ)=1/2 by norm_num]
    linarith only [hMass]
  have HF : (∏ p ∈ G,B p)*(∏ p ∈ Bad,B p)*(∏ p ∈ S,B p) = ∏ p ∈ V,B p := by
    unfold G
    rw [Finset.prod_sdiff (f:=B) hBad,Finset.prod_sdiff (f:=B) hSub]
  have hGnonneg : 0≤∏ p ∈ G,B p := by
    apply Finset.prod_nonneg
    intro p hp
    have hpV := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
    have hp2 : (2:ℝ)≤p := by exact_mod_cast (Finset.mem_filter.mp hpV).2.two_le
    unfold B
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (show (0:ℝ)<p by linarith)).mpr (by linarith)
  have Htot :
      (∏ p ∈ G,B p)*(Real.exp (-2*β)*(Real.exp (-8)/A))≤
        (Real.log ((Z+1:ℕ):ℝ))⁻¹ := by
    have Hle := mul_le_mul hBad₁ hS₁ (by positivity)
      (le_trans (Real.exp_pos _).le hBad₁)
    calc
      _ ≤ (∏ p ∈ G,B p)*((∏ p ∈ Bad,B p)*(∏ p ∈ S,B p)) :=
        mul_le_mul_of_nonneg_left Hle hGnonneg
      _ = ∏ p ∈ V,B p := by rw [← mul_assoc,HF]
      _ ≤ _ := by simpa only [B,one_div] using pratt_complete_prime_density_upper Z hZ0
  have Hprod : Real.exp (-2*β)*(Real.exp (-8)/A)=Real.exp (-(8+2*β))/A := by
    rw [← mul_div_assoc,← Real.exp_add]
    congr 2
    ring
  rw [Hprod] at Htot
  let L := Real.log ((Z+1:ℕ):ℝ)
  let τ := 8+2*β
  let g := ∏ p ∈ G,B p
  have hL : 0<L := hLL
  have hE : Real.exp (-τ)*Real.exp τ=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hEa := Real.exp_pos τ
  change g*(Real.exp (-τ)/A)≤L⁻¹ at Htot
  change g≤A*Real.exp τ/L
  apply (le_div_iff₀ hL).mpr
  have H := mul_le_mul_of_nonneg_right Htot
    (show 0≤L*(A*Real.exp τ) by exact mul_nonneg hL.le (mul_nonneg hA.le hEa.le))
  calc
    g*L = (g*(Real.exp (-τ)/A))*(L*(A*Real.exp τ)) := by
      symm
      field_simp [hA.ne']
      calc
        _ = (g*L*A)*(Real.exp (-τ)*Real.exp τ) := by ring
        _ = _ := by rw [hE,mul_one]
    _ ≤ L⁻¹*(L*(A*Real.exp τ)) := H
    _ = A*Real.exp τ := by rw [←mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]

#print axioms pratt_punctured_prime_density
end
end Pratt
