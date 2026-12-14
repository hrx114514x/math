import Suite.PrattResumeShiftedEulerBox
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def prattFKLRoughPart (P : Finset ℕ) (m : ℕ) : ℕ :=
  ∏ p∈m.primeFactors.filter (fun p=>p∉P),p^(m.factorization p)

theorem pratt_fkl_rough_part_pos (P : Finset ℕ) (m : ℕ) : 0<prattFKLRoughPart P m :=
  Finset.prod_pos (fun p hp=>pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _)

theorem pratt_fkl_rough_factorization (P D : Finset ℕ) (m : ℕ)
    (hP : ∀ p∈P,p.Prime) (hDP : D⊆P) (hm : m≠0)
    (hD : ∀ p∈P,p∈D ↔ p∣m) :
    m=prattFKLRoughPart P m * pratt_euler_number D (fun p=>m.factorization p.val) := by
  classical
  have E : m.primeFactors.filter (fun p=>p∈P)=D := by
    ext p
    simp only [Finset.mem_filter,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_,hd,_⟩,hp⟩
      exact (hD p hp).mpr hd
    · intro hp
      have hpP := hDP hp
      exact ⟨⟨hP p hpP,(hD p hpP).mp hp,hm⟩,hpP⟩
  rw [pratt_euler_number,Finset.prod_coe_sort D (fun p : ℕ=>p^(m.factorization p)),prattFKLRoughPart,mul_comm,←E,
    Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.factorization_prod_pow_eq_self hm).symm.trans (Nat.prod_factorization_eq_prod_primeFactors _)

theorem pratt_fkl_rough_part_large (P : Finset ℕ) (m y : ℕ)
    (hP : ∀ p, p.Prime → p≤y → p∈P) :
    prattFKLRoughPart P m=1 ∨ y<prattFKLRoughPart P m := by
  classical
  by_cases h : (m.primeFactors.filter (fun p=>p∉P)).Nonempty
  · obtain ⟨p,hp⟩:=h
    obtain ⟨hp₀,hpP⟩:=Finset.mem_filter.mp hp
    have HP := Nat.prime_of_mem_primeFactors hp₀
    have hy : y<p := lt_of_not_ge (fun h=>hpP (hP p HP h))
    have HE : m.factorization p≠0 :=
      (HP.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp₀).2.2 (Nat.mem_primeFactors.mp hp₀).2.1).ne'
    have Hd : p∣prattFKLRoughPart P m := (dvd_pow_self _ HE).trans (Finset.dvd_prod_of_mem _ hp)
    exact Or.inr (hy.trans_le (Nat.le_of_dvd (pratt_fkl_rough_part_pos P m) Hd))
  · exact Or.inl (by unfold prattFKLRoughPart; rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.prod_empty])

/-- Uniform finite tail bound for the rough factor; no Euler product
    or prime asymptotic is needed. -/
theorem pratt_fkl_rough_sum_eventual (s ε : ℝ) (hs : 1<s) (hε : 0<ε) :
    ∃ y₀ : ℕ, ∀ y≥y₀,∀ A : Finset ℕ,
      (∀ a∈A,a=1 ∨ y<a) →
      ∑ a∈A,(a:ℝ)^(-s)≤1+ε := by
  classical
  let f (n : ℕ) := ((n:ℝ)^s)⁻¹
  have Hf : Summable f := Real.summable_nat_rpow_inv.mpr hs
  obtain ⟨S,hS⟩:=summable_iff_vanishing_norm.mp Hf ε hε
  let y₀ := S.sup id
  refine ⟨y₀,fun y hy A hA=>?_⟩
  let T := A.erase 1
  have Hd : Disjoint T S := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    have hp₀ := Finset.mem_erase.mp hp
    have H := (hA p hp₀.2).resolve_left hp₀.1
    have H' : p≤y₀ := Finset.le_sup (f:=id) hp'
    omega
  have Ht : ∑ p∈T,(p:ℝ)^(-s)≤ε := by
    have HE : (∑ p∈T,(p:ℝ)^(-s))=∑ p∈T,f p :=
      Finset.sum_congr rfl (fun p _=>Real.rpow_neg (by positivity) s)
    rw [HE]
    exact (le_abs_self (∑ p∈T,f p)).trans (hS T Hd).le
  by_cases hOne : 1∈A
  · have HE := Finset.sum_erase_add A (fun p : ℕ=>(p:ℝ)^(-s)) hOne
    simp only [Nat.cast_one] at HE
    change (∑ p∈T,(p:ℝ)^(-s))+(1:ℝ)^(-s)=_ at HE
    rw [←HE,Real.one_rpow]
    linarith
  · have E : T=A := Finset.erase_eq_of_not_mem hOne
    linarith only [E ▸ Ht]

#print axioms pratt_fkl_rough_factorization
#print axioms pratt_fkl_rough_part_large
#print axioms pratt_fkl_rough_sum_eventual
end
end Pratt
