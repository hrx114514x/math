import Suite.PrattV40QuantitativeFourierAssembly
import Suite.PrattV40QuantitativeCompoundLargeSieve
import Suite.PrattV40QuantitativeSingleLargeSieve

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

/-- Fixed-product part of the exact two-time Fourier energy computation.
The hypothesis `hLS` is the additive large-sieve inequality for each
suffix offset, applied to its scalar weights after shifting each phase
by a unimodular factor. -/
theorem fixed_product_fourier_bound_general {α : Type*} (A : Finset α)
    (M N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (f : ℕ → ℕ → ℝ) (g : ℕ → α → ℂ) (R K J : ℝ)
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hKM : K ≤ J * (M : ℝ))
    (hf : ∀ d < N, ∀ c < M, 0 ≤ f d c ∧ f d c ≤ R / ((M : ℝ)*N))
    (hLS : ∀ d < N, (∑ a ∈ A, ‖g d a‖^2) ≤
      K * (∑ c ∈ Finset.range M, f d c^2)) :
    (∑ a ∈ A, ‖∑ d ∈ Finset.range N, g d a‖^2) ≤
      J * R * ∑ d ∈ Finset.range N, ∑ c ∈ Finset.range M, f d c := by
  let C := Finset.range M
  let D := Finset.range N
  let Q := R / ((M : ℝ)*N)
  let S := ∑ d ∈ D, ∑ c ∈ C, f d c
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hS : 0 ≤ S := Finset.sum_nonneg (fun d hd =>
    Finset.sum_nonneg (fun c hc => (hf d (Finset.mem_range.mp hd) c (Finset.mem_range.mp hc)).1))
  have hf2 (d : ℕ) (hd : d ∈ D) (c : ℕ) (hc : c ∈ C) : f d c^2 ≤ Q * f d c := by
    obtain ⟨hn, hh⟩ := hf d (Finset.mem_range.mp hd) c (Finset.mem_range.mp hc)
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hh hn
  have hfactor : (N : ℝ) * K * Q ≤ J * R := by
    calc
      _ ≤ ((N : ℝ) * (J * M)) * Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKM (by positivity)) hQ
      _ = _ := by
        dsimp [Q]
        have hn : (0 : ℝ) < N := by exact_mod_cast hN
        have hm : (0 : ℝ) < M := by exact_mod_cast hM
        field_simp <;> ring
  calc
    _ ≤ ∑ a ∈ A, (N : ℝ) * ∑ d ∈ D, ‖g d a‖ ^ 2 :=
      Finset.sum_le_sum (fun a _ => by simpa [D] using finite_fourier_cauchy D (fun d => g d a))
    _ = (N : ℝ) * ∑ d ∈ D, ∑ a ∈ A, ‖g d a‖ ^ 2 := by
      rw [Finset.mul_sum]
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (N : ℝ) * ∑ d ∈ D, K * ∑ c ∈ C, f d c ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun d hd => hLS d (Finset.mem_range.mp hd))) (by positivity)
    _ ≤ (N : ℝ) * ∑ d ∈ D, K * ∑ c ∈ C, Q * f d c :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun d hd =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (hf2 d hd)) hK)) (by positivity)
    _ = ((N : ℝ) * K * Q) * S := by simp only [S, ← Finset.mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hfactor hS


/-- Literal fixed-product Fourier part for the original two observed
times, with the elementary large sieve as a theorem, not a premise. -/
theorem actual_two_time_fixed_product_fourier (F : Finset CompoundFrequencyIndex)
    (L M N : ℕ) (hL : 0 < L) (hM : 0 < M) (hN : 0 < N)
    (hscale : 2*(L:ℝ)^6 ≤ M) (hF : ∀ i ∈ F, i.Good L)
    (f : ℕ → ℕ → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hf : ∀ d < N, ∀ c < M, 0 ≤ f d c ∧ f d c ≤ R / ((M : ℝ)*N)) :
    (∑ i ∈ F, ‖∑ d ∈ Finset.range N, ∑ c ∈ Finset.range M,
      (f d c : ℂ) * circlePhase (((i.a:ℝ)/i.p)*c + ((i.b:ℝ)/i.q)*((c:ℝ)+M*d))‖^2) ≤
      4*R * ∑ d ∈ Finset.range N, ∑ c ∈ Finset.range M, f d c := by
  let g := fun d (i : CompoundFrequencyIndex) => ∑ c ∈ Finset.range M,
    (f d c : ℂ) * circlePhase (((i.a:ℝ)/i.p)*c + ((i.b:ℝ)/i.q)*((c:ℝ)+M*d))
  apply fixed_product_fourier_bound_general F M N hM hN f g R (4*(M:ℝ)) 4 hR (by positivity) le_rfl hf
  intro d hd
  have h := compound_frequency_large_sieve F L M hL hscale hF (fun c => (f d c : ℂ))
  have he (i : CompoundFrequencyIndex) (hi : i ∈ F) :
      ‖g d i‖ = ‖∑ c ∈ Finset.range M, (f d c : ℂ) * circlePhase i.angle^c‖ := by
    obtain ⟨hp,hq,_,_,_,_,_,_,_⟩ := hF i hi
    have hc : g d i =
        (∑ c ∈ Finset.range M, (f d c : ℂ) * circlePhase i.angle^c) *
          circlePhase (((i.b:ℝ)/i.q)*M*d) := by
      unfold g
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      rw [two_time_circlePhase_factor, CompoundFrequencyIndex.angle_expansion i hp.pos hq.pos]
      ring
    rw [hc, norm_mul, show ‖circlePhase (((i.b:ℝ)/i.q)*M*d)‖ = 1 from unitPhase_norm _, mul_one]
  calc
    _ = ∑ i ∈ F, ‖∑ c ∈ Finset.range M, (f d c : ℂ) * circlePhase i.angle^c‖^2 :=
      Finset.sum_congr rfl (fun i hi => by rw [he i hi])
    _ ≤ _ := h.trans_eq (by
      congr 1
      apply Finset.sum_congr rfl
      intro c hc
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])

theorem actual_single_time_fixed_product_fourier (F : Finset SingleFrequencyIndex)
    (L M : ℕ) (hL : 0 < L) (hM : 0 < M)
    (hscale : 2*(L:ℝ)^6 ≤ M) (hF : ∀ i ∈ F, i.Good L)
    (f : ℕ → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hf : ∀ c < M, 0 ≤ f c ∧ f c ≤ R / M) :
    (∑ i ∈ F, ‖∑ c ∈ Finset.range M, (f c : ℂ) * circlePhase i.angle^c‖^2) ≤
      2*R * ∑ c ∈ Finset.range M, f c := by
  have h := single_frequency_large_sieve F L M hL hscale hF (fun c => (f c : ℂ))
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  refine h.trans ?_
  calc
    _ ≤ 2*(M:ℝ)*(∑ c ∈ Finset.range M, (R/M)*f c) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨ha,hb⟩ := hf c (Finset.mem_range.mp hc)
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hb ha
    _ = _ := by rw [← Finset.mul_sum]; field_simp <;> ring

/-- Summing actual two-time phase families across product parts loses
only the number of parts; their total probability is charged once. -/
theorem actual_two_time_all_products_fourier {β : Type*}
    (U : Finset β) (F : Finset CompoundFrequencyIndex) (L : ℕ) (hL : 0 < L)
    (hF : ∀ i ∈ F, i.Good L) (M N : β → ℕ) (f : β → ℕ → ℕ → ℝ)
    (R : ℝ) (hR : 0 ≤ R)
    (hMN : ∀ v ∈ U, 0 < M v ∧ 0 < N v ∧ 2*(L:ℝ)^6 ≤ M v)
    (hf : ∀ v ∈ U, ∀ d < N v, ∀ c < M v, 0 ≤ f v d c ∧
      f v d c ≤ R / ((M v : ℝ)*(N v : ℝ)))
    (htot : (∑ v ∈ U, ∑ d ∈ Finset.range (N v), ∑ c ∈ Finset.range (M v), f v d c) ≤ 1) :
    (∑ i ∈ F, ‖∑ v ∈ U, ∑ d ∈ Finset.range (N v), ∑ c ∈ Finset.range (M v),
      (f v d c : ℂ) * circlePhase (((i.a:ℝ)/i.p)*c + ((i.b:ℝ)/i.q)*((c:ℝ)+M v*d))‖^2) ≤
      4*R*(U.card:ℝ) := by
  let G := fun v (i : CompoundFrequencyIndex) => ∑ d ∈ Finset.range (N v), ∑ c ∈ Finset.range (M v),
    (f v d c : ℂ) * circlePhase (((i.a:ℝ)/i.p)*c + ((i.b:ℝ)/i.q)*((c:ℝ)+M v*d))
  let m := fun v => ∑ d ∈ Finset.range (N v), ∑ c ∈ Finset.range (M v), f v d c
  have h := assemble_product_fourier_bound F U G m (2*R) (by
    intro v hv
    obtain ⟨hM,hN,hscale⟩ := hMN v hv
    have hh := actual_two_time_fixed_product_fourier F L (M v) (N v) hL hM hN hscale hF (f v) R hR (hf v hv)
    have he : 2 * (2 * R) = 4 * R := by ring
    rw [he]
    exact hh)
  exact h.trans ((mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq (by ring))

#print axioms actual_single_time_fixed_product_fourier
#print axioms actual_two_time_all_products_fourier

#print axioms actual_two_time_fixed_product_fourier
end
end QuantitativePratt
