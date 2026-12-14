import Suite.PrattV40QuantitativeDyadicTailNumeric
import Suite.PrattV40QuantitativeElementaryDyadCounts

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

def sourceDyadCutoff {T p : ℕ} (hT : 0 < T) (hp : T < p) : ℕ :=
  Nat.find (show ∃ j : ℕ,p ≤ 2^(j+1)*T by
    have H : p ≤ 2^(p+1) := (Nat.lt_two_pow_self (n:=p)).le.trans
      (pow_le_pow_right₀ (by decide) (Nat.le_succ _))
    exact ⟨p,H.trans (by
      have HP : 1 ≤ T := Nat.succ_le_of_lt hT
      simpa only [mul_one] using Nat.mul_le_mul_left (2^(p+1)) HP)⟩)

theorem sourceDyadCutoff_bounds {T p : ℕ} (hT : 0 < T) (hp : T < p) :
    2^(sourceDyadCutoff hT hp)*T < p ∧ p ≤ 2^(sourceDyadCutoff hT hp+1)*T := by
  classical
  constructor
  · by_cases h : sourceDyadCutoff hT hp = 0
    · simpa [h] using hp
    · have hj : sourceDyadCutoff hT hp-1 < sourceDyadCutoff hT hp :=
        Nat.sub_lt (Nat.pos_of_ne_zero h) (by decide)
      apply lt_of_not_ge
      intro he
      have hEq : sourceDyadCutoff hT hp-1+1=sourceDyadCutoff hT hp := by omega
      have he' : p ≤ 2^(sourceDyadCutoff hT hp-1+1)*T := by rwa [hEq]
      unfold sourceDyadCutoff at he' hj
      exact (not_le_of_gt hj) (Nat.find_min' (p := fun i : ℕ => p ≤ 2^(i+1)*T) _ he')
  · unfold sourceDyadCutoff
    exact Nat.find_spec (p := fun i : ℕ => p ≤ 2^(i+1)*T) _

theorem source_dyadic_prime_tail_uniform (T : ℕ) (hT : 2 ≤ T) (e : ℝ) (he : 0 < e) (he1 : e ≤ 1)
    (S : Finset ℕ) (hS : ∀ p∈S,p.Prime ∧ T<p) :
    (∑ p∈S,(p:ℝ)^(-1-e)) ≤
      (28/5:ℝ)*Real.exp (-e*Real.log T)/(Real.log T*e) := by
  let g (p : ℕ) := if hp : T<p then sourceDyadCutoff (by omega : 0<T) hp else 0
  let N := (S.image g).sup id + 1
  have hg (p : ℕ) (hp : p ∈ S) : g p ∈ Finset.range N := by
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) (Finset.mem_image_of_mem g hp)))
  have hR : 0 < Real.log T := Real.log_pos (by exact_mod_cast (show 1<T by omega))
  have H (j : ℕ) (hj : j ∈ Finset.range N) :
      (∑ p ∈ S.filter (fun p => g p = j),(p:ℝ)^(-1-e)) ≤
        (7/5:ℝ)/(Real.log T)*Real.exp (-e*Real.log T)*(Real.exp (-e*Real.log 2))^j := by
    let t := 2^j*T
    let A := S.filter (fun p => g p = j)
    have hSub : A ⊆ Pratt.prattSparsePrimeDyad t := by
      intro p hp
      obtain ⟨hpS,hj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hPrime,hTop⟩ := hS p hpS
      have h := sourceDyadCutoff_bounds (by omega : 0<T) hTop
      dsimp only [g] at hj
      rw [dif_pos hTop] at hj
      rw [hj, Nat.pow_succ] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h.1,by simpa only [t,mul_assoc,mul_left_comm,mul_comm] using h.2⟩,hPrime⟩
    have hTt : T ≤ t := by
      have H : 1 ≤ (2:ℕ)^j := one_le_pow₀ (by decide)
      exact (one_mul T).symm.le.trans (Nat.mul_le_mul_right _ H)
    have ht : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
    have htR : Real.log T ≤ Real.log t := Real.log_le_log
      (by exact_mod_cast (show 0<T by omega)) (by exact_mod_cast hTt)
    have hC : ((Pratt.prattSparsePrimeDyad t).card:ℝ)*Real.log T ≤ (7/5:ℝ)*t := by
      have H := source_sparse_dyad_log_upper t
      have hlog : Real.log 4 ≤ (7/5:ℝ) := by
        rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
        linarith [Real.log_two_lt_d9]
      refine le_trans ?_ (H.trans (mul_le_mul_of_nonneg_right hlog ht.le))
      rw [← nsmul_eq_mul,← Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      have Hp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le
      exact htR.trans (Real.log_le_log ht (by exact_mod_cast Hp))
    have hA : (A.card:ℝ) ≤ (7/5:ℝ)*t/Real.log T := (le_div_iff₀ hR).mpr
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hSub)) hR.le).trans hC)
    calc
      _ ≤ ∑ _ ∈ A,(t:ℝ)^(-1-e) := Finset.sum_le_sum (fun p hp =>
        Real.rpow_le_rpow_of_nonpos ht (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hSub hp)).1).1.le) (by linarith))
      _ = (A.card:ℝ)*(t:ℝ)^(-1-e) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ((7/5:ℝ)*t/Real.log T)*(t:ℝ)^(-1-e) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = _ := by
        have h₁ : (t:ℝ)*(t:ℝ)^(-1-e) = Real.exp (-e*Real.log t) := by
          calc
            _ = (t:ℝ)^(1:ℝ)*(t:ℝ)^(-1-e) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add ht,Real.rpow_def_of_pos ht]; congr 1; ring
        rw [show ((7/5:ℝ)*t/Real.log T)*(t:ℝ)^(-1-e) =
          (7/5:ℝ)/Real.log T*((t:ℝ)*(t:ℝ)^(-1-e)) by ring,h₁]
        have hlog : Real.log t = (j:ℝ)*Real.log 2+Real.log T := by
          dsimp only [t]
          push_cast
          rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
        rw [hlog,← Real.exp_nat_mul]
        have heq : -e*((j:ℝ)*Real.log 2+Real.log T) =
            -e*Real.log T+(j:ℝ)*(-e*Real.log 2) := by ring
        rw [heq,Real.exp_add,mul_assoc]
  rw [← Finset.sum_fiberwise_of_maps_to hg]
  exact (Finset.sum_le_sum H).trans (source_dyadic_prime_tail_ratio _ e hR he he1 N)

#print axioms source_dyadic_prime_tail_uniform
end
end QuantitativePratt
