import Suite.PrattV40QuantitativePrimeDyadTail
import Suite.PrattV40QuantitativeFiniteEulerMajorant

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

theorem source_finite_euler_exp (P : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (e : ℝ) (he : 0<e) :
    (∏ p∈P,1/(1-(p:ℝ)^(-1-e))) ≤
      Real.exp (2*(∑ p∈P,(p:ℝ)^(-1-e))) := by
  rw [Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast (hP p hp).one_lt.le
    have hb := Real.rpow_le_one_of_one_le_of_nonpos hp' (show -1-e≤0 by linarith)
    exact one_div_nonneg.mpr (sub_nonneg.mpr hb)
  · intro p hp
    let x : ℝ := (p:ℝ)^(-1-e)
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    have hx : 0≤x := Real.rpow_nonneg (by positivity) _
    have hx' : x≤1/2 := by
      have hb := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) hp'
        (show -1-e≤0 by linarith)
      have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
        (show -1-e≤(-1:ℝ) by linarith)
      exact hb.trans (hc.trans_eq (by rw [Real.rpow_neg_one]; norm_num))
    have h1 : (1:ℝ)/(1-x) ≤ 1+2*x := by
      apply (div_le_iff₀ (show 0<1-x by linarith)).mpr
      nlinarith [mul_nonneg hx (show 0≤1-2*x by linarith)]
    exact h1.trans (by linarith [Real.add_one_le_exp (2*x)])

theorem source_finite_unrestricted_rough_mass
    (T : ℕ) (hT : 2≤T) (S : Finset ℕ)
    (hS : ∀ m∈S,0<m ∧ ∀ p∈m.primeFactors,T<p)
    {e : ℝ} (he : 0<e) (he1 : e≤1) :
    (∑ m∈S,(m:ℝ)^(-1-e)) ≤
      Real.exp ((56/5:ℝ)*Real.exp (-e*Real.log T)/(Real.log T*e)) := by
  let P := S.biUnion Nat.primeFactors
  have hP (p : ℕ) (hp : p∈P) : p.Prime ∧ T<p := by
    obtain ⟨m,hm,hp⟩:=Finset.mem_biUnion.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hp).1,(hS m hm).2 p hp⟩
  have H := Pratt.source_finite_euler_majorant P S (fun p hp=>(hP p hp).1) e he
    (fun m hm=>⟨(hS m hm).1,fun p hp=>Finset.mem_biUnion.mpr ⟨m,hm,hp⟩⟩)
  refine H.trans ((source_finite_euler_exp P (fun p hp=>(hP p hp).1) e he).trans ?_)
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left
    (source_dyadic_prime_tail_uniform T hT e he he1 P hP) (by norm_num : (0:ℝ)≤2)
  convert h using 1 <;> ring

theorem source_finite_only_nonsmooth_rough_mass
    (T : ℕ) (hT : 2≤T) (S : Finset ℕ)
    (hS : ∀ m∈S,1<m ∧ ∀ p∈m.primeFactors,T<p)
    {e : ℝ} (he : 0<e) (he1 : e≤1) :
    (∑ m∈S,(m:ℝ)^(-1-e)) ≤
      Real.exp ((56/5:ℝ)*Real.exp (-e*Real.log T)/(Real.log T*e))-1 := by
  have H := source_finite_unrestricted_rough_mass T hT (insert 1 S) (fun m hm=>by
    rcases Finset.mem_insert.mp hm with rfl|h
    · simp
    · exact ⟨by linarith [(hS m h).1],(hS m h).2⟩) he he1
  rw [Finset.sum_insert (fun h=> Nat.lt_irrefl 1 (hS 1 h).1),Nat.cast_one,Real.one_rpow] at H
  linarith

#print axioms source_finite_unrestricted_rough_mass
#print axioms source_finite_only_nonsmooth_rough_mass
end
end QuantitativePratt
