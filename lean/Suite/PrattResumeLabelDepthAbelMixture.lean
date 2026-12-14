import Suite.PrattResumeLabelDepthMarkedAbelGeneric
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000

def prattLabelRangePrimeCount (n : ℕ) : ℝ := ((Finset.range n).filter Nat.Prime).card

def prattLabelRangePrimeAverage (F : ℕ→ℝ) (n : ℕ) : ℝ :=
  (∑ q∈(Finset.range n).filter Nat.Prime,F q)/prattLabelRangePrimeCount n

theorem pratt_label_range_average_count (F : ℕ→ℝ) (n : ℕ) :
    prattLabelRangePrimeCount n*prattLabelRangePrimeAverage F n=
      ∑ q∈(Finset.range n).filter Nat.Prime,F q := by
  let S := (Finset.range n).filter Nat.Prime
  by_cases hs : S.Nonempty
  · have h : 0<prattLabelRangePrimeCount n := by
      change (0:ℝ)<S.card
      exact_mod_cast hs.card_pos
    unfold prattLabelRangePrimeAverage
    rw [mul_div_cancel₀ _ h.ne']
  · change (S.card:ℝ)*((∑ q∈S,F q)/(S.card:ℝ))=∑ q∈S,F q
    simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- Signed Abel mixture of genuine prime-prefix averages, with only one
negative boundary atom and nonnegative interior coefficients. -/
theorem pratt_label_marked_prefix_mixture_exact (F : ℕ→ℝ) {m n : ℕ} (hmn : m<n) :
    (∑ q∈(Finset.Ico m n).filter Nat.Prime,prattLabelMarkedLogWeight q*F q)=
      (prattLabelMarkedLogWeight (n-1)*prattLabelRangePrimeCount n)*
          prattLabelRangePrimeAverage F n -
      (prattLabelMarkedLogWeight m*prattLabelRangePrimeCount m)*
          prattLabelRangePrimeAverage F m +
      ∑ j∈Finset.Ico m (n-1),
        ((prattLabelMarkedLogWeight j-prattLabelMarkedLogWeight (j+1))*prattLabelRangePrimeCount (j+1))*
            prattLabelRangePrimeAverage F (j+1) := by
  have H := pratt_label_marked_abel_interval (fun q=>if q.Prime then F q else 0)
    prattLabelMarkedLogWeight hmn
  simp_rw [mul_ite,mul_zero,←Finset.sum_filter] at H
  simp only [mul_assoc,pratt_label_range_average_count]
  exact H

theorem pratt_label_marked_prefix_mixture_coeff_nonneg (n j : ℕ) :
    0≤prattLabelMarkedLogWeight (n-1)*prattLabelRangePrimeCount n ∧
    0≤(prattLabelMarkedLogWeight j-prattLabelMarkedLogWeight (j+1))*prattLabelRangePrimeCount (j+1) := by
  exact ⟨mul_nonneg (pratt_label_marked_log_weight_pos _).le (by unfold prattLabelRangePrimeCount; positivity),
    mul_nonneg (sub_nonneg.mpr (pratt_label_marked_log_weight_antitone (Nat.le_succ _)))
      (by unfold prattLabelRangePrimeCount; positivity)⟩

theorem pratt_label_marked_prefix_mixture_positive_part
    (F : ℕ→ℝ) {m n : ℕ} (hm : 3≤m) (hmn : m<n) (L U : ℝ)
    (hF : ∀ j : ℕ,m≤j→j≤n→L≤prattLabelRangePrimeAverage F j ∧ prattLabelRangePrimeAverage F j≤U) :
    let Z := ∑ q∈(Finset.Ico m n).filter Nat.Prime,prattLabelMarkedLogWeight q
    let E := prattLabelMarkedLogWeight m*prattLabelRangePrimeCount m
    let Y := ∑ q∈(Finset.Ico m n).filter Nat.Prime,prattLabelMarkedLogWeight q*F q
    (Z+E)*L≤Y+E*prattLabelRangePrimeAverage F m ∧
      Y+E*prattLabelRangePrimeAverage F m≤(Z+E)*U := by
  dsimp only
  let a := prattLabelMarkedLogWeight (n-1)*prattLabelRangePrimeCount n
  let c (j : ℕ) := (prattLabelMarkedLogWeight j-prattLabelMarkedLogWeight (j+1))*prattLabelRangePrimeCount (j+1)
  have ha : 0≤a := (pratt_label_marked_prefix_mixture_coeff_nonneg n 0).1
  have hc (j : ℕ) : 0≤c j := (pratt_label_marked_prefix_mixture_coeff_nonneg n j).2
  have hCount (j : ℕ) (hj : 3≤j) : 0<prattLabelRangePrimeCount j := by
    unfold prattLabelRangePrimeCount
    exact_mod_cast (Finset.card_pos.mpr ⟨2,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),Nat.prime_two⟩⟩ :
        0<((Finset.range j).filter Nat.Prime).card)
  have hOne (j : ℕ) (hj : 3≤j) : prattLabelRangePrimeAverage (fun _=>1) j=1 := by
    unfold prattLabelRangePrimeAverage
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact div_self (hCount j hj).ne'
  have hZ := pratt_label_marked_prefix_mixture_exact (fun _=>1) hmn
  rw [hOne m hm,hOne n (by omega)] at hZ
  simp only [mul_one] at hZ
  have he : (∑ j∈Finset.Ico m (n-1),c j*prattLabelRangePrimeAverage (fun _=>1) (j+1))=
      ∑ j∈Finset.Ico m (n-1),c j := by
    apply Finset.sum_congr rfl
    intro j hj
    have := (Finset.mem_Ico.mp hj).1
    rw [hOne _ (by omega),mul_one]
  change _=a-prattLabelMarkedLogWeight m*prattLabelRangePrimeCount m+
    ∑ j∈Finset.Ico m (n-1),c j*prattLabelRangePrimeAverage (fun _=>1) (j+1) at hZ
  rw [he] at hZ
  have hY := pratt_label_marked_prefix_mixture_exact F hmn
  change _=a*prattLabelRangePrimeAverage F n-
    (prattLabelMarkedLogWeight m*prattLabelRangePrimeCount m)*prattLabelRangePrimeAverage F m+
      ∑ j∈Finset.Ico m (n-1),c j*prattLabelRangePrimeAverage F (j+1) at hY
  have hS : (∑ j∈Finset.Ico m (n-1),c j)*L≤
    (∑ j∈Finset.Ico m (n-1),c j*prattLabelRangePrimeAverage F (j+1)) ∧
      (∑ j∈Finset.Ico m (n-1),c j*prattLabelRangePrimeAverage F (j+1))≤
      (∑ j∈Finset.Ico m (n-1),c j)*U := by
    rw [Finset.sum_mul,Finset.sum_mul]
    constructor <;> apply Finset.sum_le_sum <;> intro j hj
    · have h := Finset.mem_Ico.mp hj
      exact mul_le_mul_of_nonneg_left (hF (j+1) (by omega) (by omega)).1 (hc j)
    · have h := Finset.mem_Ico.mp hj
      exact mul_le_mul_of_nonneg_left (hF (j+1) (by omega) (by omega)).2 (hc j)
  rw [hZ,hY]
  constructor
  · calc
      _ = a*L+(∑ j∈Finset.Ico m (n-1),c j)*L := by ring
      _ ≤ a*prattLabelRangePrimeAverage F n+
        ∑ j∈Finset.Ico m (n-1),c j*prattLabelRangePrimeAverage F (j+1) :=
        add_le_add (mul_le_mul_of_nonneg_left (hF n hmn.le le_rfl).1 ha) hS.1
      _ = _ := by ring
  · calc
      _ = a*prattLabelRangePrimeAverage F n+
        ∑ j∈Finset.Ico m (n-1),c j*prattLabelRangePrimeAverage F (j+1) := by ring
      _ ≤ a*U+(∑ j∈Finset.Ico m (n-1),c j)*U :=
        add_le_add (mul_le_mul_of_nonneg_left (hF n hmn.le le_rfl).2 ha) hS.2
      _ = _ := by ring


/-- The exact boundary error from the unique negative atom in the Abel
mixture is no more than twice its mass times the common test bound. -/
theorem pratt_label_marked_prefix_mixture_abs
    (F : ℕ→ℝ) {m n : ℕ} (hm : 3≤m) (hmn : m<n) (D : ℝ) (hD : 0≤D)
    (hF : ∀ j : ℕ,m≤j→j≤n→|prattLabelRangePrimeAverage F j|≤D) :
    |∑ q∈(Finset.Ico m n).filter Nat.Prime,prattLabelMarkedLogWeight q*F q|≤
      D*((∑ q∈(Finset.Ico m n).filter Nat.Prime,prattLabelMarkedLogWeight q)+
        2*prattLabelMarkedLogWeight m*prattLabelRangePrimeCount m) := by
  let Z := ∑ q∈(Finset.Ico m n).filter Nat.Prime,prattLabelMarkedLogWeight q
  let E := prattLabelMarkedLogWeight m*prattLabelRangePrimeCount m
  let Y := ∑ q∈(Finset.Ico m n).filter Nat.Prime,prattLabelMarkedLogWeight q*F q
  have hZ : 0≤Z := Finset.sum_nonneg (fun q _=>(pratt_label_marked_log_weight_pos q).le)
  have hE : 0≤E := mul_nonneg (pratt_label_marked_log_weight_pos m).le (by unfold prattLabelRangePrimeCount; positivity)
  have hY := pratt_label_marked_prefix_mixture_positive_part F hm hmn (-D) D
    (fun j hj hj'=>(abs_le.mp (hF j hj hj')))
  change (Z+E)*(-D)≤Y+E*prattLabelRangePrimeAverage F m ∧
    Y+E*prattLabelRangePrimeAverage F m≤(Z+E)*D at hY
  have h1 : |Y+E*prattLabelRangePrimeAverage F m|≤(Z+E)*D :=
    abs_le.mpr ⟨by linarith only [hY.1],hY.2⟩
  have h2 : |E*prattLabelRangePrimeAverage F m|≤E*D := by
    rw [abs_mul,abs_of_nonneg hE]
    exact mul_le_mul_of_nonneg_left (hF m le_rfl hmn.le) hE
  have h := (abs_sub _ _).trans (add_le_add h1 h2)
  rw [add_sub_cancel_right] at h
  exact h.trans_eq (by unfold E; ring)

#print axioms pratt_label_marked_prefix_mixture_exact
#print axioms pratt_label_marked_prefix_mixture_positive_part
end
end Pratt
