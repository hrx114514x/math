import Suite.PrattV14FourierIntervalError

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

def intervalFourier (r s N : ℕ) [NeZero r] (a : ZMod r) : ℂ :=
  ∑ i∈Finset.range N,ZMod.stdAddChar (a*((s+i:ℕ):ZMod r))

theorem nonzero_intervalFourier_le_modulus (r s N : ℕ) [NeZero r] (a : ZMod r) (ha : a≠0) :
    ‖intervalFourier r s N a‖ ≤ r := by
  simpa [intervalFourier,ha] using character_perm_interval_endpoint_error r N s (Equiv.refl _) a

/-- Complete-period cancellation bounds the actual contribution of all
    nonzero (in particular primitive) small modes by B R². -/
theorem smallFourierModes_total_bound {I : Type*} [Fintype I]
    (r : I→ℕ) [∀ i,NeZero (r i)] (T : (i : I)→Finset (ZMod (r i)))
    (coeff : I→ℂ) (phase : (i : I)→ZMod (r i)→ℂ) (s N R : ℕ) (B : ℝ)
    (hB : 0≤B) (hr : ∀ i,r i≤R) (hI : Fintype.card I≤R)
    (hT : ∀ i,∀ a∈T i,a≠0)
    (hc : ∀ i,‖coeff i‖≤B/(r i:ℝ))
    (hp : ∀ i a,‖phase i a‖≤1) :
    ‖∑ i,coeff i*(∑ a∈T i,intervalFourier (r i) s N a * phase i a)‖≤B*(R:ℝ)^2 := by
  classical
  have H (i : I) :
      ‖coeff i*(∑ a∈T i,intervalFourier (r i) s N a * phase i a)‖≤B*(r i:ℝ) := by
    have hR : 0<(r i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (r i))
    have hInner : ‖∑ a∈T i,intervalFourier (r i) s N a * phase i a‖≤(r i:ℝ)^2 := by
      calc
        _ ≤ ∑ a∈T i,‖intervalFourier (r i) s N a*phase i a‖ := norm_sum_le _ _
        _ ≤ ∑ _a∈T i,(r i:ℝ) := by
          apply Finset.sum_le_sum
          intro a ha
          rw [norm_mul]
          simpa using mul_le_mul (nonzero_intervalFourier_le_modulus (r i) s N a (hT i a ha)) (hp i a)
            (norm_nonneg _) hR.le
        _ = ((T i).card:ℝ)*(r i:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ _ := by
          rw [pow_two]
          have hCard : (T i).card≤r i := (Finset.card_le_univ _).trans_eq (ZMod.card _)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hR.le
    rw [norm_mul]
    calc
      _ ≤ (B/(r i:ℝ))*(r i:ℝ)^2 :=
        mul_le_mul (hc i) hInner (norm_nonneg _) (div_nonneg hB hR.le)
      _ = _ := by field_simp [hR.ne']; ring
  calc
    _ ≤ ∑ i,‖coeff i*(∑ a∈T i,intervalFourier (r i) s N a * phase i a)‖ := norm_sum_le _ _
    _ ≤ ∑ i,B*(r i:ℝ) := Finset.sum_le_sum (fun i _=>H i)
    _ ≤ ∑ _i : I,B*(R:ℝ) := Finset.sum_le_sum
      (fun i _=>mul_le_mul_of_nonneg_left (by exact_mod_cast hr i) hB)
    _ = (Fintype.card I:ℝ)*(B*(R:ℝ)) := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    _ ≤ (R:ℝ)*(B*(R:ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)
    _ = _ := by ring

theorem finite_even_moment_Markov {α : Type*} (S : Finset α) (F : α→ℂ)
    (T : ℝ) (hT : 0≤T) (k : ℕ) :
    (((S.filter (fun a=>T<‖F a‖)).card:ℕ):ℝ)*T^(2*k) ≤
      ∑ a∈S, ‖F a‖^(2*k) := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  calc
    _ ≤ ∑ a∈S.filter (fun a=>T<‖F a‖), ‖F a‖^(2*k) :=
      Finset.sum_le_sum (fun a ha=>pow_le_pow_left₀ hT (Finset.mem_filter.mp ha).2.le _)
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a _ _=>by positivity)

#print axioms smallFourierModes_total_bound
#print axioms finite_even_moment_Markov
end
end Pratt
