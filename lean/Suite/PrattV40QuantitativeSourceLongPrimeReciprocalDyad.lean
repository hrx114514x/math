import Suite.PrattV40QuantitativePrimeDyadTail
import Suite.PrattV40QuantitativeFixedLongGeometricSeries

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

theorem source_dyadic_count_to_reciprocal
    (Q : Finset ℕ) (U : ℕ) (hU : 0<U) (δ C : ℝ) (hδ : 0<δ) (hC : 0≤C)
    (hUQ : ∀ p∈Q,U<p)
    (hCount : ∀ N≥U,((Q.filter (fun p=>p≤N)).card:ℝ)≤C*(N:ℝ)^(1-δ)) :
    (∑ p∈Q,1/(p:ℝ))≤
      C*(2:ℝ)^(1-δ)*(U:ℝ)^(-δ)/(1-Real.exp (-δ*Real.log 2)) := by
  let g (p : ℕ) := if hp : U<p then sourceDyadCutoff hU hp else 0
  let N := (Q.image g).sup id+1
  have hMap (p : ℕ) (hp : p∈Q) : g p∈Finset.range N :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) (Finset.mem_image_of_mem g hp)))
  have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hδ' : 0<δ*Real.log 2 := mul_pos hδ hLog
  have hU0 : (0:ℝ)<U := by exact_mod_cast hU
  have H (j : ℕ) (hj : j ∈ Finset.range N) :
      (∑ p∈Q.filter (fun p=>g p=j),1/(p:ℝ)) ≤
      (C*(2:ℝ)^(1-δ)*(U:ℝ)^(-δ))*Real.exp (-(δ*Real.log 2)*(j:ℝ)) := by
    let t : ℕ := 2^j*U
    let B := Q.filter (fun p=>g p=j)
    have ht0 : (0:ℝ)<t := by exact_mod_cast (show 0<t by dsimp [t]; positivity)
    have htU : U≤2*t := by
      dsimp [t]
      have H₀ : 1≤(2:ℕ)^j := one_le_pow₀ (by decide)
      exact (by simpa using Nat.mul_le_mul_right U H₀ : U≤2^j*U).trans (by omega)
    have hBounds (p : ℕ) (hp : p∈B) : t<p ∧ p≤2*t := by
      obtain ⟨hpQ,hpG⟩:=Finset.mem_filter.mp hp
      have J := hUQ p hpQ
      have H := sourceDyadCutoff_bounds hU J
      dsimp [g] at hpG
      rw [dif_pos J] at hpG
      rw [hpG,Nat.pow_succ] at H
      exact ⟨H.1,by simpa only [t,mul_assoc,mul_left_comm,mul_comm] using H.2⟩
    have hB : B ⊆ Q.filter (fun p=>p≤2*t) :=
      fun p hp=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(hBounds p hp).2⟩
    have hBcard : (B.card:ℝ)≤C*((2*t:ℕ):ℝ)^(1-δ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hB)).trans (hCount (2*t) htU)
    calc
      _ ≤ ∑ _∈B,1/(t:ℝ) :=
        Finset.sum_le_sum (fun p hp=>one_div_le_one_div_of_le ht0 (by exact_mod_cast (hBounds p hp).1.le))
      _ = (B.card:ℝ)*(1/(t:ℝ)) := by simp [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (C*((2*t:ℕ):ℝ)^(1-δ))*(1/(t:ℝ)) :=
        mul_le_mul_of_nonneg_right hBcard (by positivity)
      _ = _ := by
        have hT : (t:ℝ)^(1-δ)*(1/(t:ℝ))=(t:ℝ)^(-δ) := by
          rw [one_div,←Real.rpow_neg_one,←Real.rpow_add ht0]
          congr 1
          ring
        have hx : (t:ℝ)^(-δ)=(U:ℝ)^(-δ)*Real.exp (-(δ*Real.log 2)*(j:ℝ)) := by
          dsimp [t]
          push_cast
          rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast,
            ←Real.rpow_mul (by norm_num : 0≤(2:ℝ)),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
          rw [mul_comm]
          congr 2
          ring
        push_cast
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) ht0.le,
          show C*((2:ℝ)^(1-δ)*(t:ℝ)^(1-δ))*(1/(t:ℝ))=
            C*(2:ℝ)^(1-δ)*((t:ℝ)^(1-δ)*(1/(t:ℝ))) by ring,hT,hx]
        ring
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  refine (Finset.sum_le_sum H).trans ?_
  rw [←Finset.mul_sum]
  have H' := source_finite_exp_tail (δ*Real.log 2) hδ' N 0
  have hI : Finset.Ico 0 N = Finset.range N := by ext n; simp
  rw [Nat.cast_zero,mul_zero,Real.exp_zero,hI] at H'
  have HH := mul_le_mul_of_nonneg_left H' (show 0≤C*(2:ℝ)^(1-δ)*(U:ℝ)^(-δ) by positivity)
  convert HH using 1 <;> ring

#print axioms source_dyadic_count_to_reciprocal
end
end QuantitativePratt
