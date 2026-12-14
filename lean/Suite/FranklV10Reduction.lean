import Suite.FranklV10Compact
import Suite.FranklV10Cutoffs
import Suite.FranklV10Plateau

namespace FranklV10Reduction
open Finset Real FranklPivotPrice FranklStrictPerturbation FranklScalarNoLocalMax
  FranklV10Minimal FranklV10Compact FranklV10Branches FranklV10Cutoffs
open scoped Classical
noncomputable section

theorem charge_binary_independent (m l k c : ℝ) (hc : c=0 ∨ c=1) :
    charge m k c=charge l k c := by
  rcases hc with rfl | rfl <;> simp [charge]

theorem binary_early_tight {n k : ℕ} {x c : ℕ → ℝ}
    (ho : MinimalOptimizer n x c) (hk : k<n-1) (ht : budget x c k=1)
    (hbin : ∀ j<n-1, c j=0 ∨ c j=1)
    (ih : ∀ m<n, ∀ y d, Feasible m y d → objective m y d ≤ 0) :
    objective n x c ≤ 0 := by
  have hf := ho.1
  obtain ⟨hx,ha,hc,hb⟩ := hf
  have hl : k+1<n := by omega
  have hs : Feasible (k+1) x c :=
    ⟨(fun j hj => hx j (hj.trans hl)),ha,
      (fun j hj => hc j (by omega)),(fun j hj => hb j (hj.trans hl))⟩
  have hh := ih _ hl x c hs
  have hz := no_positive_coeff_after_tight ho hk ht (ih _ (by omega))
  let r := n-(k+1)
  have hr : n=k+1+r := by dsimp [r]; omega
  have hr' : n-1=k+r := by dsimp [r]; omega
  let μ := (∑ j ∈ range (k+1), log (x j))/((k:ℝ)+1)
  have hμ : log (x k) ≤ μ := by
    apply (le_div_iff₀ (by positivity : 0<(k:ℝ)+1)).mpr
    calc
      _ = ∑ _ ∈ range (k+1), log (x k) := by simp [nsmul_eq_mul,mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        have h := mem_range.mp hj
        exact log_le_log (hx _ (by omega)) (ha (by omega))
  have htail : (∑ j ∈ range r, log (x (k+1+j))) ≤ (r:ℝ)*μ := by
    calc
      _ ≤ ∑ _ ∈ range r, μ := by
        apply sum_le_sum
        intro j hj
        have h := mem_range.mp hj
        exact (log_le_log (hx _ (by omega)) (ha (by omega))).trans hμ
      _ = _ := by simp [nsmul_eq_mul]
  have hL : (∑ j ∈ range n, log (x j))/(n:ℝ) ≤ μ := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0<n by omega))).mpr
    conv_lhs => rw [hr,sum_range_add]
    have he : (∑ j ∈ range (k+1), log (x j)) = μ*((k:ℝ)+1) := by
      dsimp [μ]; field_simp
    rw [he]
    have hsum : (n:ℝ)=(k:ℝ)+1+(r:ℝ) := by exact_mod_cast hr
    nlinarith [congrArg (fun t : ℝ => t*μ) hsum]
  have hC : (∑ j ∈ range (n-1), charge n ((j:ℝ)+1) (c j)) =
      ∑ j ∈ range k, charge (↑(k+1:ℕ)) ((j:ℝ)+1) (c j) := by
    conv_lhs => rw [hr',sum_range_add]
    have h0 : (∑ i ∈ range r, charge n (((k+i:ℕ):ℝ)+1) (c (k+i)))=0 := by
      apply sum_eq_zero; intro i hi
      have h := mem_range.mp hi
      rw [hz _ (by omega) (by omega)]
      simp [charge]
    rw [h0,add_zero]
    apply sum_congr rfl; intro j hj
    have h := mem_range.mp hj
    exact charge_binary_independent _ _ _ _ (hbin _ (by omega))
  unfold objective at hh ⊢
  simp only [add_tsub_cancel_right,Nat.cast_add,Nat.cast_one] at hh
  rw [hC]
  exact (add_le_add_right hL _).trans (by simpa [μ] using hh)

/-- Reduced instances in the paper: all earlier prefixes slack and
all coefficients binary except the possible last 1/n. -/
def Reduced (n : ℕ) (x c : ℕ → ℝ) : Prop :=
  budget x c (n-1)=1 ∧
  (∀ j<n-1, budget x c j<1) ∧
  (∀ j<n-1, c j=0 ∨ c j=1 ∨ (j=n-2 ∧ c j=1/(n:ℝ))) ∧
  0 < c 0 ∧ ∀ j, j+1<n-1 → c (j+1)=0 → x (j+1)=x j

/-- Complete reduction of the arbitrary normalized scalar inequality to
its ≤3-row cases and to the two reduced, gap-extraction cases. -/
theorem scalar_of_reduced
    (hsmall : ∀ n<4, ∀ x c, Feasible n x c → objective n x c ≤ 0)
    (hred : ∀ n, 4≤n → ∀ x c, Feasible n x c → Reduced n x c → objective n x c ≤ 0) :
    ∀ n, ∀ x c, Feasible n x c → objective n x c ≤ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x c hf
    by_cases h4 : n<4
    · exact hsmall _ h4 _ _ hf
    have h4' : 4≤n := by omega
    obtain ⟨y,d,ho⟩ := minimal_optimizer_exists n (by omega)
    have hmax : objective n x c ≤ objective n y d := by
      by_contra! h
      exact (ne_of_lt h) (ho.2 _ _ hf h.le).1.symm
    apply hmax.trans
    have hC (j : ℕ) (hj : j<n-1) :=
      optimizer_coefficients h4' hj ho ih
    by_cases hEarly : ∃ j<n-1, budget y d j=1
    · obtain ⟨j,hj,ht⟩ := hEarly
      have hZ := no_positive_coeff_after_tight ho hj ht (ih _ (by omega))
      have hB (i : ℕ) (hi : i<n-1) : d i=0 ∨ d i=1 := by
        rcases hC i hi with h | h | ⟨hh,_⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inl (hZ i (by omega) hi)
      exact binary_early_tight ho hj ht hB ih
    · have hs (j : ℕ) (hj : j<n-1) : budget y d j<1 :=
        lt_of_le_of_ne (ho.1.2.2.2 j (by omega)) (fun h => hEarly ⟨j,hj,h⟩)
      obtain ⟨j,hj,ht⟩ := exists_tight (by omega) ho
      have he : j=n-1 := by by_contra hh; exact hEarly ⟨j,by omega,ht⟩
      rw [he] at ht
      refine hred _ h4' _ _ ho.1 ⟨ht,hs,hC,FranklV10Plateau.first_coeff_pos ho (by omega)
        (hs 0 (by omega)),?_⟩
      intro i hi hzero
      exact FranklV10Plateau.zero_coeff_plateau ho (by omega) hzero (hs _ hi)
end
end FranklV10Reduction
#print axioms FranklV10Reduction.binary_early_tight
#print axioms FranklV10Reduction.scalar_of_reduced
