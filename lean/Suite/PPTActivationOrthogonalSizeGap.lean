import Suite.PPTActivationOrthogonalCount
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Prime.Infinite
namespace PPTActivationOrthogonal
open scoped BigOperators
open Filter
noncomputable section
set_option maxHeartbeats 3500000

theorem squarefree_choose_exp_upper (p : ℕ) :
    (∑ j∈Finset.range p,((4*p).choose j:ℝ)) ≤ (81/8:ℝ)^p := by
  have small (j : ℕ) (hj : j∈Finset.range p) :
      ((4*p).choose j:ℝ) ≤ (2:ℝ)^p*((4*p).choose j:ℝ)*(1/2:ℝ)^j := by
    have powb : (1/2:ℝ)^p≤(1/2:ℝ)^j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_range.mp hj).le
    have eq : (2:ℝ)^p*(1/2:ℝ)^p=1 := by rw [←mul_pow]; norm_num
    calc
      _ = (2:ℝ)^p*((4*p).choose j:ℝ)*(1/2:ℝ)^p := by linear_combination -((4*p).choose j:ℝ)*eq
      _ ≤ _ := mul_le_mul_of_nonneg_left powb (by positivity)
  have sub : Finset.range p ⊆ Finset.range (4*p+1) := Finset.range_mono (by omega)
  calc
    _ ≤ ∑ j∈Finset.range p,(2:ℝ)^p*((4*p).choose j:ℝ)*(1/2:ℝ)^j :=
      Finset.sum_le_sum small
    _ ≤ ∑ j∈Finset.range (4*p+1),(2:ℝ)^p*((4*p).choose j:ℝ)*(1/2:ℝ)^j :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)
    _ = (2:ℝ)^p*(3/2:ℝ)^(4*p) := by
      simp only [mul_assoc]
      rw [←Finset.mul_sum]
      congr 1
      rw [show (3/2:ℝ)=(1/2:ℝ)+1 by norm_num, add_pow]
      apply Finset.sum_congr rfl
      intro j _
      simp only [one_pow,mul_one]
      ring
    _ = _ := by rw [pow_mul,←mul_pow]; norm_num

theorem prime_with_orthogonal_size_gap (t : ℕ) :
    ∃ p : ℕ, p.Prime ∧
      (t:ℝ)*((4*p:ℕ):ℝ)^t*(81/8:ℝ)^p*(2*(4*p+1):ℝ) < (16:ℝ)^p := by
  let r : ℝ := 81/128
  let C : ℝ := 10*(t:ℝ)*4^t
  have lim : Tendsto (fun p : ℕ => C*((p:ℝ)^(t+1)*r^p)) atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one (t+1)
      (show 0≤r by norm_num [r]) (show r<1 by norm_num [r])).const_mul C
  have eventually : ∀ᶠ p : ℕ in atTop, C*((p:ℝ)^(t+1)*r^p)<1 :=
    lim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.mp eventually
  obtain ⟨p,ple,prime⟩ := Nat.exists_infinite_primes (max n 1)
  refine ⟨p,prime,?_⟩
  have h := hn p ((le_max_left _ _).trans ple)
  have p1 : (1:ℝ)≤p := by exact_mod_cast (le_max_right n 1).trans ple
  have dp : (0:ℝ)<16^p := by positivity
  have expo : (16:ℝ)^p*r^p=(81/8:ℝ)^p := by
    rw [←mul_pow]
    norm_num [r]
  have q : (t:ℝ)*((4*p:ℕ):ℝ)^t*(81/8:ℝ)^p*(2*(4*p+1):ℝ)≤
      16^p*(C*((p:ℝ)^(t+1)*r^p)) := by
    calc
      _ ≤ (t:ℝ)*((4*p:ℕ):ℝ)^t*(81/8:ℝ)^p*(10*(p:ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by
        simp only [Nat.cast_mul,Nat.cast_ofNat,mul_pow,C,pow_succ]
        calc
          _ = 10*(t:ℝ)*4^t*((p:ℝ)^t*(p:ℝ))*(81/8:ℝ)^p := by ring
          _ = _ := by rw [←expo]; ring
  exact q.trans_lt (by simpa using mul_lt_mul_of_pos_left h dp)

#print axioms squarefree_choose_exp_upper
#print axioms prime_with_orthogonal_size_gap
end
end PPTActivationOrthogonal
