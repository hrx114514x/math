import Suite.PrattResumeTiltedWords
import Suite.PrattResumeAttachGroupActual
import Suite.PrattResumeTinyRetainedStrong

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def prattEarlyPart (b : ℝ) (h : ℕ→ℕ) (q : ℕ) (W : Finset (List ℕ)) : Finset (List ℕ) :=
  W.filter (fun w=>prattTinyBefore b q w ∨ prattTinyAfterEarly b q (h q) w)

theorem pratt_early_part_sum_eq (b τ : ℝ) (h : ℕ→ℕ) (q : ℕ) (W : Finset (List ℕ)) :
    (∑ w∈prattEarlyPart b h q W,prattTinyWeight τ q w) =
    (∑ w∈W.filter (prattTinyBefore b q),prattTinyWeight τ q w)+
    (∑ w∈(W.filter fun w=>¬prattTinyBefore b q w).filter (prattTinyAfterEarly b q (h q)),prattTinyWeight τ q w) := by
  classical
  let U := prattEarlyPart b h q W
  rw [←Finset.sum_filter_add_sum_filter_not U (prattTinyBefore b q) (prattTinyWeight τ q)]
  have E₁ : U.filter (prattTinyBefore b q) = W.filter (prattTinyBefore b q) := by
    ext w
    unfold U prattEarlyPart
    simp only [Finset.mem_filter]
    tauto
  have E₂ : U.filter (fun w=>¬prattTinyBefore b q w) =
      (W.filter fun w=>¬prattTinyBefore b q w).filter (prattTinyAfterEarly b q (h q)) := by
    ext w
    unfold U prattEarlyPart
    simp only [Finset.mem_filter]
    tauto
  rw [E₁,E₂]

theorem pratt_attach_group_sum_eq (q m : ℕ) (τ : ℝ) (W : Finset (List ℕ)) :
    ∑ w∈W.image (List.cons m),prattAttachTrueWeight q τ w =
      (1/(m:ℝ))*∑ w∈W,prattTinyWeight τ (m*q+1) w := by
  classical
  rw [Finset.sum_image (fun a _ b _ E=>(List.cons.inj E).2),Finset.mul_sum]
  rfl

/-- Literal finite block paths, with one large multiplier then tiny links.
    The two row assumptions use precisely the large-link and attachment
    weights of the source; the retained result is used within each fiber. -/
theorem pratt_actual_block_row (σ : ℕ) (b τ : ℝ) (hτ : 0≤τ) (hτ₂ : τ≤2)
    (h : ℕ→ℕ) (q : ℕ) (hq : 1<q) (M : Finset ℕ) (W : ℕ→Finset (List ℕ))
    (hM : ∀ m∈M,2≤m)
    (hR : ∀ m∈M,16≤Real.log ((m*q+1:ℕ):ℝ))
    (hW : ∀ m∈M,∀ w∈W m,m*q+1≤readPrimePath (m*q+1) w)
    (hB : ∀ m∈M,
      ∑ w∈W m,prattTinyWeight τ (m*q+1) w ≤
      (∑ w∈prattEarlyPart b h (m*q+1) (W m),prattTinyWeight τ (m*q+1) w) +
        2/Real.sqrt (Real.log ((m*q+1:ℕ):ℝ)))
    (hLarge : ∑ m∈M,prattLogWeight σ (m*q+1)/prattLogWeight σ q≤1/64)
    (hAttach : ∑ m∈M, (1/(m:ℝ))*(∑ w∈((prattEarlyPart b h (m*q+1) (W m)).erase []),
       prattTinyWeight τ (m*q+1) w)≤1/32) :
    ∑ m∈M,∑ w∈W m,prattTiltedWord σ τ q (m::w)≤1/2 := by
  let L (m : ℕ) := prattLogWeight σ (m*q+1)/prattLogWeight σ q
  let A (m : ℕ) := ∑ w∈((prattEarlyPart b h (m*q+1) (W m)).erase []),
       prattTinyWeight τ (m*q+1) w
  have hRow (m : ℕ) (hm : m∈M) :
      (∑ w∈W m,prattTiltedWord σ τ q (m::w)) ≤ τ*((3/2)*L m+(1/(m:ℝ))*A m) := by
    let r := m*q+1
    have hr : 1<r := by unfold r; have H := Nat.mul_pos (show 0<m from (by decide : 0<2).trans_le (hM m hm)) (show 0<q by omega); omega
    have hL : 0≤L m := div_nonneg (pratt_log_weight_pos σ r hr).le (pratt_log_weight_pos σ q hq).le
    have hA : 0≤A m := Finset.sum_nonneg (fun w hw=>by unfold prattTinyWeight; positivity)
    have hE : (∑ w∈prattEarlyPart b h r (W m),prattTinyWeight τ r w)≤1+A m := by
      by_cases HE : ([]:List ℕ)∈prattEarlyPart b h r (W m)
      · rw [←Finset.sum_erase_add _ _ HE]
        change A m+prattTinyWeight τ r []≤1+A m
        have hR' : (r:ℝ)≠0 := by exact_mod_cast (show r≠0 by omega)
        simp [prattTinyWeight,readPrimePath,hR',add_comm]
      · rw [←Finset.erase_eq_of_not_mem HE]
        exact le_add_of_nonneg_left zero_le_one
    have hS : 4≤Real.sqrt (Real.log (r:ℝ)) :=
      (Real.le_sqrt (by norm_num) (by linarith [hR m hm])).mpr (by norm_num; exact hR m hm)
    have hS' : 2/Real.sqrt (Real.log (r:ℝ))≤1/2 :=
      (div_le_iff₀ (by linarith only [hS])).mpr (by linarith only [hS])
    have HB : (∑ w∈W m,prattTinyWeight τ r w)≤(3/2)+A m := by
      have H := hB m hm
      change _≤(∑ w∈prattEarlyPart b h r (W m),prattTinyWeight τ r w)+2/Real.sqrt (Real.log (r:ℝ)) at H
      linarith only [H,hE,hS']
    calc
      _ ≤ ∑ w∈W m,(τ*L m)*prattTinyWeight τ r w := by
        apply Finset.sum_le_sum
        intro w hw
        have HH := pratt_tilted_word_mul σ τ q [m] w (show 1<readPrimePath q [m] from hr)
        change prattTiltedWord σ τ q (m::w)=_ at HH
        rw [HH]
        have E : prattTiltedWord σ τ q [m]=τ*L m := by
          unfold prattTiltedWord L
          simp only [List.length_singleton,pow_one,readPrimePath,mul_div_assoc]
        rw [E]
        exact mul_le_mul_of_nonneg_left (pratt_tilted_word_le_tiny σ τ r w hτ hr (hW m hm w hw)) (by positivity)
      _ = (τ*L m)*(∑ w∈W m,prattTinyWeight τ r w) := (Finset.mul_sum _ _ _).symm
      _ ≤ (τ*L m)*((3/2)+A m) := mul_le_mul_of_nonneg_left HB (by positivity)
      _ = τ*((3/2)*L m+L m*A m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_right (pratt_tilted_one_le_harmonic σ q m hq (hM m hm)) hA) _) hτ
  calc
    _ ≤ ∑ m∈M,τ*((3/2)*L m+(1/(m:ℝ))*A m) := Finset.sum_le_sum (fun m hm=>hRow m hm)
    _ = τ*((3/2)*(∑ m∈M,L m)+∑ m∈M,(1/(m:ℝ))*A m) := by
      rw [Finset.mul_sum]
      simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ τ*((3/2)*(1/64)+1/32) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hLarge (by norm_num)) hAttach) hτ
    _ ≤ _ := by linarith only [hτ₂]

#print axioms pratt_actual_block_row
#print axioms pratt_early_part_sum_eq
end
end Pratt
