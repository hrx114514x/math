import Suite.PrattResumeTinyGroupExact
import Suite.PrattResumeActualStateIndex
import Suite.PrattResumeActualPathWords
import Suite.PrattResumeTrieValidDecoration
import Mathlib.Algebra.GeomSum

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000

theorem pratt_path_word_mem_exact (M : Finset ℕ) (G : ℕ→Prop) [DecidablePred G]
    (n q : ℕ) (w : List ℕ) :
    w∈prattPathWordSet M G n q ↔
      w.length=n ∧ prattWordAdmissible M G (fun m p=>m*p+1) q w := by
  induction n generalizing q w with
  | zero => cases w <;> simp [prattPathWordSet,prattWordAdmissible]
  | succ n ih =>
    cases w with
    | nil => simp [prattPathWordSet,Finset.mem_biUnion,Finset.mem_image]
    | cons m w =>
      simp only [prattPathWordSet,Finset.mem_biUnion,Finset.mem_image,Finset.mem_filter,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,prattWordAdmissible]
      constructor
      · rintro ⟨x,⟨hx,hG⟩,z,hz,rfl,rfl⟩
        obtain ⟨hLen,hA⟩ := (ih _ _).mp hz
        exact ⟨hLen,hx,hG,hA⟩
      · rintro ⟨hL,hm,hG,hA⟩
        exact ⟨m,⟨hm,hG⟩,w,(ih _ _).mpr ⟨hL,hA⟩,rfl,rfl⟩

theorem pratt_prime_dyadic_words_rate (I : Finset ℕ) (N n q : ℕ) (τ C : ℝ)
    (hI : ∀ i∈I,i ≤ N) (hq : q.Prime)
    (hτ : 0≤τ) (hτ₂ : τ≤2) (hC : 1≤C) (hC' : prattTVConstant 1≤C)
    (hC0 : 0≤prattTVConstant 1) :
    ∑ w∈prattPathWordSet (I.biUnion prattMultiplierIndex) Nat.Prime n q,
      (w.map (fun m : ℕ=>τ/(m:ℝ))).prod ≤ C^n*(prattScale N/prattScale 0)^(1/4:ℝ) := by
  classical
  rw [prattPathWordSet_weight,pratt_dyadic_union_path_mass I prattMultiplierIndex (fun _ _ hm=>hm)]
  cases n with
  | zero =>
    simp only [prattIndexSum,prattPathMass,pow_zero,one_mul]
    have H : 1≤prattScale N/prattScale 0 := by
      rw [le_div_iff₀ (prattScale_pos _),one_mul]
      unfold prattScale
      simp only [pow_zero,one_mul]
      exact le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) (one_le_pow₀ (by norm_num))
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) H
      (by norm_num : (0:ℝ)≤1/4)
  | succ n =>
    exact (pratt_prime_TV τ hτ hτ₂ I I 0 N n q (fun i _=>Nat.zero_le i) hI (fun _=>hI) hq).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC0 hC' _)
        (Real.rpow_nonneg (div_nonneg (prattScale_pos _).le (prattScale_pos _).le) _))

/-- Exact-ratio tiny paths through actual prime labels, summed over any
    chosen finite continuation lengths. -/
theorem pratt_prime_tiny_continuations_total (I J : Finset ℕ) (N h q : ℕ) (τ C : ℝ)
    (S : ℕ→Finset (List ℕ)) (hI : ∀ i∈I,i ≤ N) (hJ : ∀ j∈J,j ≤ h) (hq : q.Prime)
    (hτ : 0≤τ) (hτ₂ : τ≤2) (hC : 2≤C) (hC' : prattTVConstant 1≤C)
    (hSub : ∀ j∈J,S j⊆prattPathWordSet (I.biUnion prattMultiplierIndex) Nat.Prime j q)
    (hM : ∀ j∈J,∀ w∈S j,∀ m∈w,2≤m) :
    (∑ j∈J,∑ w∈S j,prattTinyWeight τ q w)≤
      2*C^h*(prattScale N/prattScale 0)^(1/4:ℝ) := by
  classical
  let D := (prattScale N/prattScale 0)^(1/4:ℝ)
  have hD : 0≤D := Real.rpow_nonneg (div_nonneg (prattScale_pos _).le (prattScale_pos _).le) _
  have hC0 : 0≤prattTVConstant 1 := by
    have H := (pratt_prime_path_rates_explicit τ hτ hτ₂).1
    unfold prattTVConstant
    exact mul_nonneg H.le (div_nonneg (by norm_num) (sub_nonneg.mpr prattDescentBase_lt_one.le))
  have H (j : ℕ) (hj : j∈J) : ∑ w∈S j,prattTinyWeight τ q w≤C^j*D := by
    calc
      _ ≤ ∑ w∈S j,(w.map (fun m : ℕ=>τ/(m:ℝ))).prod :=
        Finset.sum_le_sum (fun w hw=>primePath_harmonic_weight w q hq.pos (hM j hj w hw) τ hτ)
      _ ≤ ∑ w∈prattPathWordSet (I.biUnion prattMultiplierIndex) Nat.Prime j q,
          (w.map (fun m : ℕ=>τ/(m:ℝ))).prod := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (hSub j hj)
        intro w h1 h2
        clear h1 h2
        induction w with
        | nil => simp
        | cons m w ih => exact mul_nonneg (div_nonneg hτ (by positivity)) ih
      _ ≤ _ := pratt_prime_dyadic_words_rate I N j q τ C hI hq hτ hτ₂ (by linarith) hC' hC0
  have hGeom : ∑ j∈Finset.range (h+1),C^j≤2*C^h := by
    have hD' : 0≤∑ j∈Finset.range (h+1),C^j := by positivity
    have H' := geom_sum_mul C (h+1)
    rw [pow_succ] at H'
    apply (le_of_mul_le_mul_right ?_ (show 0<C-1 by linarith))
    rw [H']
    have HC := mul_le_mul_of_nonneg_left hC (pow_nonneg (by linarith : 0≤C) h)
    nlinarith only [HC]
  calc
    _ ≤ ∑ j∈J,C^j*D := Finset.sum_le_sum H
    _ ≤ ∑ j∈Finset.range (h+1),C^j*D :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun j hj=>Finset.mem_range.mpr (Nat.lt_succ_of_le (hJ j hj)))
        (fun j _ _=>by positivity)
    _ = (∑ j∈Finset.range (h+1),C^j)*D := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hGeom hD

#print axioms pratt_prime_tiny_continuations_total
end
end Pratt
