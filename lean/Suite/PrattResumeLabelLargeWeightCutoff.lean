import Suite.PrattV14LabelCost
import Suite.PrattTruncation

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000

def prattLabelTruncatedCost (g : ℕ→ℝ) : ℕ→ℕ→ℝ
  | 0,p => g p
  | j+1,p => g p + ∑ q∈children p,prattLabelTruncatedCost g j q

theorem prattLabelTruncatedCost_nonneg (g : ℕ→ℝ) (h : ∀ q,0≤g q) (j p : ℕ) :
    0≤prattLabelTruncatedCost g j p := by
  induction j generalizing p with
  | zero => exact h p
  | succ j ih => exact add_nonneg (h p) (Finset.sum_nonneg (fun q _=>ih q))

theorem prattLabelTruncatedCost_bound (g : ℕ→ℝ) (Z : ℝ) (hZ : 0<Z)
    (h : ∀ q, q.Prime → Z*g q≤Real.log q) (j p : ℕ) (hp : p.Prime) :
    Z*prattLabelTruncatedCost g j p ≤ (j+1:ℕ)*Real.log p := by
  induction j generalizing p with
  | zero => simpa [prattLabelTruncatedCost] using h p hp
  | succ j ih =>
    simp only [prattLabelTruncatedCost,mul_add,Finset.mul_sum]
    calc
      _ ≤ Real.log p + ∑ q∈children p,(j+1:ℕ)*Real.log q :=
         add_le_add (h p hp) (Finset.sum_le_sum (fun q hq=>ih q (child_prime hq)))
      _ ≤ Real.log p + (j+1:ℕ)*Real.log p := by
         rw [←Finset.mul_sum]
         exact add_le_add_left (mul_le_mul_of_nonneg_left (children_log_sum_le hp) (by positivity)) _
      _ = _ := by push_cast; ring

theorem prattLabelCost_zero_below (f : ℕ→ℝ) (Y p : ℕ) (hp : p<Y)
    (hf : ∀ q<Y,f q=0) : labelCost f p=0 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h₂ : p≤2
    · rw [labelCost,if_pos h₂,hf p hp]
    · rw [labelCost_step f (lt_of_not_ge h₂),hf p hp,zero_add]
      exact Finset.sum_eq_zero (fun q hq=>ih q (child_lt hq) ((child_lt hq).trans hp))

/-- Exact deterministic sparse large-label estimate from the actual cutoff
height. No probabilistic or cofactor premise occurs here. -/
theorem pratt_label_large_weight_actual_cutoff (f : ℕ→ℝ) (Y : ℕ) (Z : ℝ)
    (hZ : 0<Z) (hf : ∀ q<Y,f q=0)
    (hF : ∀ q, q.Prime → |f q|≤1)
    (hY : ∀ q, Y≤q → q.Prime → Z≤Real.log q)
    (j p : ℕ) (hp : p.Prime) (hcut : cutoffHeight Y p≤j) :
    |labelCost f p|≤(j+1:ℕ)*Real.log p/Z := by
  let g : ℕ→ℝ := fun q=>if Y≤q then 1 else 0
  have hg (q : ℕ) : 0≤g q := by dsimp [g]; split <;> norm_num
  have hF' (q : ℕ) (hq : q.Prime) : |f q|≤g q := by
    unfold g
    split
    · exact hF q hq
    · rename_i H; rw [hf _ (lt_of_not_ge H),abs_zero]
  have hb (q : ℕ) (hq : q.Prime) : Z*g q≤Real.log q := by
    unfold g
    split
    · rename_i H; simp only [mul_one]; exact hY q H hq
    · simp only [mul_zero]; exact Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
  have H : |labelCost f p|≤prattLabelTruncatedCost g j p := by
    induction j generalizing p with
    | zero =>
      by_cases hp₂ : p≤2
      · rw [labelCost,if_pos hp₂]; exact hF' p hp
      · rw [labelCost_step f (lt_of_not_ge hp₂)]
        have E : (∑ q∈children p,labelCost f q)=0 := Finset.sum_eq_zero (fun q hq=>by
          by_cases H : Y≤q
          · have HH := cutoffHeight_le_of_child (Y:=Y) (lt_of_not_ge hp₂) hq H; omega
          · exact prattLabelCost_zero_below f Y q (lt_of_not_ge H) hf)
        rw [E,add_zero]; exact hF' p hp
    | succ j ih =>
      by_cases hp₂ : p≤2
      · rw [labelCost,if_pos hp₂,prattLabelTruncatedCost]
        exact (hF' p hp).trans (le_add_of_nonneg_right (Finset.sum_nonneg
          (fun q _=>prattLabelTruncatedCost_nonneg g hg j q)))
      · rw [labelCost_step f (lt_of_not_ge hp₂),prattLabelTruncatedCost]
        refine (abs_add_le _ _).trans (add_le_add (hF' p hp)
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun q hq=>?_))))
        by_cases hqY : Y≤q
        · have HE := cutoffHeight_le_of_child (Y:=Y) (lt_of_not_ge hp₂) hq hqY
          exact ih q (child_prime hq) (by omega)
        · rw [prattLabelCost_zero_below f Y q (lt_of_not_ge hqY) hf,abs_zero]
          exact prattLabelTruncatedCost_nonneg g hg j q
  exact H.trans ((le_div_iff₀ hZ).mpr (by
    rw [mul_comm]; exact prattLabelTruncatedCost_bound g Z hZ hb j p hp))

#print axioms pratt_label_large_weight_actual_cutoff
end
end Pratt
