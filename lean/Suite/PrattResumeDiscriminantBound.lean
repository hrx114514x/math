import Suite.PrattResumeAffineDiscriminant

namespace Pratt
open scoped BigOperators
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 900000

/-- Literal size bound for the actual integer discriminant used to omit
    degenerate primes. The ordered-pair product loses only a fixed constant. -/
theorem pratt_affine_discriminant_log_le (a b : J→ℕ)
    (ha : ∀ i,0<a i)
    (hd : ∀ i j,i≠j → a i*b j≠a j*b i)
    (W : ℝ) (hW : 1≤W) (hCoeff : ∀ i,(a i:ℝ)≤W ∧ (b i:ℝ)≤W) :
    Real.log (prattAffineDiscriminant a b:ℝ) ≤
      (Fintype.card J:ℝ)*Real.log W+
        (Fintype.card J:ℝ)^2*(Real.log 2+2*Real.log W) := by
  let k := Fintype.card J
  let s (i : J) : Finset J := Finset.univ.erase i
  let F (i j : J) := Int.natAbs ((a i:ℤ)*b j-(a j:ℤ)*b i)
  let H := Real.log 2+2*Real.log W
  have hH : 0≤H := add_nonneg (Real.log_nonneg (by norm_num))
    (mul_nonneg (by norm_num) (Real.log_nonneg hW))
  have hFp (i j : J) (hij : j∈s i) : 0<F i j := by
    have hne := hd i j (Finset.mem_erase.mp hij).1.symm
    apply Int.natAbs_pos.mpr
    exact sub_ne_zero.mpr (by exact_mod_cast hne)
  have hFmax (i j : J) : (F i j:ℝ)≤2*W^2 := by
    have h₁ : (a i:ℝ)*(b j:ℝ)≤W*W :=
      mul_le_mul (hCoeff i).1 (hCoeff j).2 (by positivity) (by linarith)
    have h₂ : (a j:ℝ)*(b i:ℝ)≤W*W :=
      mul_le_mul (hCoeff j).1 (hCoeff i).2 (by positivity) (by linarith)
    have Fval : (F i j:ℝ)=|(a i:ℝ)*(b j:ℝ)-(a j:ℝ)*(b i:ℝ)| := by
      unfold F
      rw [Int.cast_natAbs]
      push_cast
      rfl
    rw [Fval]
    have Habs := abs_sub_le ((a i:ℝ)*(b j:ℝ)) 0 ((a j:ℝ)*(b i:ℝ))
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity : 0≤(a i:ℝ)*(b j:ℝ)),
      abs_of_nonneg (by positivity : 0≤(a j:ℝ)*(b i:ℝ))] at Habs
    nlinarith
  have hFlog (i j : J) (hij : j∈s i) : Real.log (F i j:ℝ)≤H := by
    have HT := Real.log_le_log (show (0:ℝ)<F i j by exact_mod_cast hFp i j hij) (hFmax i j)
    unfold H
    rwa [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at HT
  have hInner (i : J) : Real.log (∏ j ∈ s i,(F i j:ℝ))≤(k:ℝ)*H := by
    rw [Real.log_prod _ _ (fun j hj => by exact_mod_cast (hFp i j hj).ne')]
    have hC : (s i).card≤k := by
      unfold s k
      exact (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq Finset.card_univ
    calc
      _ ≤ ∑ j∈s i,H := Finset.sum_le_sum (hFlog i)
      _ = ((s i).card:ℝ)*H := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hH
  have hPosA : (0:ℝ)<∏ i,(a i:ℝ) := Finset.prod_pos (fun i _ => by exact_mod_cast ha i)
  have hPosF (i : J) : (0:ℝ)<∏ j∈s i,(F i j:ℝ) :=
    Finset.prod_pos (fun j hj=>by exact_mod_cast hFp i j hj)
  have hPosAll : (0:ℝ)<∏ i,∏ j∈s i,(F i j:ℝ) := Finset.prod_pos (fun i _=>hPosF i)
  unfold prattAffineDiscriminant
  change Real.log (((∏ i,a i)*(∏ i,∏ j∈s i,F i j):ℕ):ℝ)≤_
  push_cast
  rw [Real.log_mul hPosA.ne' hPosAll.ne',
    Real.log_prod _ _ (fun i _=>by exact_mod_cast (ha i).ne'),
    Real.log_prod _ _ (fun i _=>(hPosF i).ne')]
  have H₁ := Finset.sum_le_sum (fun (i : J) (_ : i∈Finset.univ) =>
    Real.log_le_log (show (0:ℝ)<a i by exact_mod_cast ha i) (hCoeff i).1)
  have H₂ := Finset.sum_le_sum (fun (i : J) (_ : i∈Finset.univ) => hInner i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H₁ H₂
  change _≤(k:ℝ)*Real.log W+(k:ℝ)^2*H
  have HB : (k:ℝ)*((k:ℝ)*H)=(k:ℝ)^2*H := by ring
  rw [←HB]
  exact add_le_add H₁ H₂

#print axioms pratt_affine_discriminant_log_le
end
end Pratt
