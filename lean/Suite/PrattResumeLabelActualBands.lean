import Suite.PrattResumeLabelHughesInterface
import Suite.PrattResumeLabelMarkedArithmetic

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1700000

theorem pratt_label_band_mem (C κ U : ℝ) (i p : ℕ) :
    p∈prattLabelBand C κ U i ↔ p.Prime ∧
      Real.exp (prattLabelBandStart C κ U i)<(p:ℝ) ∧
      (p:ℝ)≤Real.exp (C*prattLabelBandStart C κ U i) := by
  unfold prattLabelBand
  dsimp only
  rw [Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (Real.exp_pos _).le]
  tauto

theorem pratt_label_band_separated (C κ U : ℝ) (hC : 2≤C) (hU : 0<U) :
    ∀ i j : ℕ,i≠j→Disjoint (prattLabelBand C κ U i) (prattLabelBand C κ U j) := by
  have hKey (i j : ℕ) (hij : i<j) :
      C*prattLabelBandStart C κ U i<prattLabelBandStart C κ U j := by
    have hB : 1≤8*C := by linarith
    have hP := pow_le_pow_right₀ hB (show i+1≤j by omega)
    have hU' : 0<U^κ := by positivity
    have HH := mul_le_mul_of_nonneg_right hP hU'.le
    have hW : 0<C*((8*C)^i*U^κ) := by positivity
    unfold prattLabelBandStart
    rw [pow_succ] at HH
    linarith only [show ((8*C)^i*(8*C))*U^κ=8*(C*((8*C)^i*U^κ)) by ring,HH,hW]
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro p h₁ h₂
  obtain ⟨_,hL₁,hU₁⟩:=(pratt_label_band_mem C κ U i p).mp h₁
  obtain ⟨_,hL₂,hU₂⟩:=(pratt_label_band_mem C κ U j p).mp h₂
  rcases lt_or_gt_of_ne hij with H|H
  · exact (not_lt_of_ge hU₁) (lt_trans (Real.exp_lt_exp.mpr (hKey i j H)) hL₂)
  · exact (not_lt_of_ge hU₂) (lt_trans (Real.exp_lt_exp.mpr (hKey j i H)) hL₁)

theorem pratt_label_band_products_inj {ι : Type*} [Fintype ι]
    (B : ι→Finset ℕ) (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j)) :
    Function.Injective (fun w : (∀ i : ι,{p // p∈B i})=>∏ i,(w i).val) := by
  classical
  intro f g H
  change (∏ j,(f j).val)=(∏ j,(g j).val) at H
  funext i
  apply Subtype.ext
  by_contra Hneq
  have hp : (f i).val.Prime := hP i _ (f i).property
  have HC : ((f i).val).Coprime (∏ j,(g j).val) := by
    apply Nat.Coprime.prod_right
    intro j _
    apply (Nat.coprime_primes hp (hP j _ (g j).property)).mpr
    intro E
    by_cases h : i=j
    · subst j
      exact Hneq E
    · exact (Finset.disjoint_left.mp (hB i j h)) (f i).property (by rw [E]; exact (g j).property)
  have hd : (f i).val∣(∏ j,(g j).val) := by
    rw [←H]
    exact Finset.dvd_prod_of_mem (fun j=>(f j).val) (Finset.mem_univ i)
  have H1 : (f i).val=1 := by
    have H2 := Nat.gcd_eq_left hd
    have H3 := HC.gcd_eq_one
    omega
  exact hp.ne_one H1

theorem pratt_label_actual_products_inj (C κ U : ℝ) (hC : 2≤C) (hU : 0<U) (T : Finset ℕ) :
    Function.Injective (fun w : (∀ i : {i // i∈T},{p // p∈prattLabelBand C κ U i.val})=>∏ i,(w i).val) := by
  apply pratt_label_band_products_inj
  · exact fun i p hp => (pratt_label_band_mem C κ U i.val p).mp hp |>.1
  · intro i j h
    exact pratt_label_band_separated C κ U hC hU _ _ (fun E=>h (Subtype.ext E))

#print axioms pratt_label_actual_products_inj
end
end Pratt
