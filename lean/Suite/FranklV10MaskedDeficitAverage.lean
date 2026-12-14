import Suite.FranklV10MaskedDeficit

namespace FranklV10MaskedDeficitAverage
open Finset FranklV10MaskedDeficit
noncomputable section
variable {I W : Type*} [DecidableEq I]

/-- Expected excess mass charged per site, with an arbitrary finite law
of coupled masks and exact expectation of the set function. -/
theorem expected_deficit_bound (Ω : Finset W) (p : W→ℝ) (D : Finset I→ℝ) (h : I→ℝ)
    (M V : W→Finset I) (A : Finset I) (hp : ∀ ω∈Ω,0≤p ω)
    (hA : ∀ ω∈Ω,M ω\V ω⊆A)
    (hD : Monotone D) (hinc : ∀ i S, i∉S → D (insert i S)-D S≤h i) :
    (∑ ω∈Ω,p ω*D (M ω))≤(∑ ω∈Ω,p ω*D (V ω))+
      ∑ i∈A,h i*(∑ ω∈Ω,if i∈M ω\V ω then p ω else 0) := by
  have hh := sum_le_sum (fun ω hω =>
    mul_le_mul_of_nonneg_left (mask_deficit_bound D h (M ω) (V ω) hD hinc) (hp ω hω))
  simp_rw [mul_add] at hh
  rw [sum_add_distrib] at hh
  have hrewrite (ω : W) (hω : ω∈Ω) :
      p ω*(∑ i∈M ω\V ω,h i) = ∑ i∈A,h i*(if i∈M ω\V ω then p ω else 0) := by
    have hfilter : A.filter (fun i => i∈M ω\V ω)=M ω\V ω := by
      ext i
      rw [mem_filter]
      exact ⟨And.right,fun hi => ⟨hA ω hω hi,hi⟩⟩
    calc
      _ = ∑ i∈A.filter (fun i => i∈M ω\V ω),p ω*h i := by rw [hfilter,mul_sum]
      _ = _ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro i hiA
        by_cases hi : i∈M ω\V ω <;> simp [hi,mul_comm]
  have he := sum_congr rfl hrewrite
  rw [he,sum_comm] at hh
  simp only [← mul_sum] at hh
  exact hh

end
end FranklV10MaskedDeficitAverage
#print axioms FranklV10MaskedDeficitAverage.expected_deficit_bound
