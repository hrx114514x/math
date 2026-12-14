import Suite.PrattResumeLabelMarkSplitAssembly
import Suite.PrattResumeLabelMarkedLawSource
import Suite.PrattResumeLabelPairWindow

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000

def prattLabelPrimeIndicator (p : ℕ) : ℝ := if p.Prime then 1 else 0

theorem pratt_label_prime_plain_affine (X : ℕ) (W : ℕ→ℝ) :
    prattLabelDyadicPrimePlainSum X W=prattLabelDyadicAffineSum X W prattLabelPrimeIndicator := by
  rw [pratt_label_dyadic_affine_sum_divisors]
  unfold prattLabelDyadicPrimePlainSum prattLabelPrimeShiftSupport prattLabelDyadicShiftSupport
  rw [←Finset.filter_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h hh
  unfold prattLabelPrimeIndicator
  by_cases hP : (h+1).Prime <;> simp [hP]

def prattLabelLargeMultiplierCut (X : ℕ) : ℕ :=
  ⌊2*Real.exp (Real.sqrt (Real.log (X:ℝ)))⌋₊

theorem pratt_label_actual_large_multiplier (X q b : ℕ) (hq : q.Prime)
    (hql : q∉prattLabelSourceCutoff X) (hb : 0<b) (hHi : q*b+1≤2*X) :
    b≤prattLabelLargeMultiplierCut X := by
  let V := Real.sqrt (Real.log (X:ℝ))
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hb0 : (0:ℝ)<b := by exact_mod_cast hb
  have hqt : (X:ℝ)*Real.exp (-V)<(q:ℝ) := by
    by_contra h
    exact hql (Finset.mem_Icc.mpr ⟨hq.pos,Nat.le_floor (le_of_not_gt h)⟩)
  have hqb : (q:ℝ)*(b:ℝ)≤2*(X:ℝ) := by exact_mod_cast (show q*b≤2*X by omega)
  have hXp : 0<(X:ℝ) := by
    have H := Nat.mul_pos hq.pos hb
    exact_mod_cast (show 0<X by omega)
  have H := (mul_lt_mul_of_pos_right hqt hb0).trans_le hqb
  have H₂ : Real.exp (-V)*(b:ℝ)<2 := (mul_lt_mul_left hXp).mp (by linarith only [H])
  have H₃ := mul_lt_mul_of_pos_left H₂ (Real.exp_pos V)
  rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at H₃
  apply Nat.le_floor
  change (b:ℝ)≤2*Real.exp V
  linarith only [H₃]

theorem pratt_label_large_children_multiplier_sum (X : ℕ) (hX : 0<X)
    (hM : prattLabelLargeMultiplierCut X≤2*X) (f : ℕ→ℝ) (hf : ∀ q,q.Prime → |f q|≤Real.log (q:ℝ)) :
    |∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,
      ∑ q∈((p-1).divisors.filter (fun q=>q∉prattLabelSourceCutoff X ∧ q.Prime)),f q|≤
      Real.log ((2*X:ℕ):ℝ)*
        ∑ b∈Finset.Icc 1 (prattLabelLargeMultiplierCut X),((prattLabelAffinePairWindow X b).card:ℝ) := by
  let W (q : ℕ) : ℝ := if q∉prattLabelSourceCutoff X ∧ q.Prime then |f q| else 0
  let I := Finset.Icc 1 (2*X)
  let M := Finset.Icc 1 (prattLabelLargeMultiplierCut X)
  let L := Real.log ((2*X:ℕ):ℝ)
  have hL : 0≤L := Real.log_nonneg (by exact_mod_cast (show 1≤2*X by omega))
  have hVal (p : ℕ) : |∑ q∈((p-1).divisors.filter (fun q=>q∉prattLabelSourceCutoff X ∧ q.Prime)),f q|≤
      ∑ q∈(p-1).divisors,W q :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_filter _ _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun p _=>hVal p)).trans ?_)
  rw [←pratt_label_dyadic_prime_plain_original X hX W,pratt_label_prime_plain_affine]
  unfold prattLabelDyadicAffineSum
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  let V (b q : ℕ) := if X<q*b+1 ∧ q*b+1≤2*X then W q*prattLabelPrimeIndicator (q*b+1) else 0
  change (∑ b∈I,∑ q∈I,V b q)≤L*∑ b∈M,((prattLabelAffinePairWindow X b).card:ℝ)
  have HE : (∑ b∈I,∑ q∈I,V b q) = ∑ b∈M,∑ q∈I,V b q := by
    have hsub : M⊆I := by
      intro b hb
      obtain ⟨h₁,h₂⟩:=Finset.mem_Icc.mp hb
      exact Finset.mem_Icc.mpr ⟨h₁,h₂.trans hM⟩
    symm
    apply Finset.sum_subset hsub
    intro b hI hM'
    apply Finset.sum_eq_zero
    intro q hq
    unfold V W
    by_cases H : X<q*b+1 ∧ q*b+1≤2*X
    · rw [if_pos H]
      by_cases h : q∉prattLabelSourceCutoff X ∧ q.Prime
      · exfalso
        exact hM' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,
          pratt_label_actual_large_multiplier X q b h.2 h.1 (Finset.mem_Icc.mp hI).1 H.2⟩)
      · rw [if_neg h,zero_mul]
    · rw [if_neg H]
  rw [HE,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  let F := prattLabelAffinePairWindow X b
  have Hf (q : ℕ) (hq : q∈I) : V b q≤(if q∈F then L else 0) := by
    unfold V W prattLabelPrimeIndicator
    by_cases H : X<q*b+1 ∧ q*b+1≤2*X
    · by_cases hp : q∉prattLabelSourceCutoff X ∧ q.Prime
      · by_cases hP : (q*b+1).Prime
        · have HH : q∈F := Finset.mem_filter.mpr ⟨hq,hp.2,by simpa [Nat.mul_comm q b] using hP,
            by simpa [Nat.mul_comm q b] using H⟩
          rw [if_pos H,if_pos hp,if_pos hP,mul_one,if_pos HH]
          exact (hf q hp.2).trans (Real.log_le_log (by exact_mod_cast hp.2.pos)
            (by exact_mod_cast (Finset.mem_Icc.mp hq).2))
        · rw [if_pos H,if_pos hp,if_neg hP,mul_zero]
          split <;> first | exact hL | exact le_rfl
      · rw [if_pos H,if_neg hp,zero_mul]
        split <;> first | exact hL | exact le_rfl
    · rw [if_neg H]
      split <;> first | exact hL | exact le_rfl
  refine (Finset.sum_le_sum Hf).trans_eq ?_
  rw [←Finset.sum_filter]
  have EQ : I.filter (fun q=>q∈F)=F := by
    ext q
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,h⟩⟩
  rw [EQ]
  simp [mul_comm,F]

#print axioms pratt_label_large_children_multiplier_sum
end
end Pratt
