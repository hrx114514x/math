import Suite.FranklV10MaskedDeficitAverage

namespace FranklV10MaskedRandomOrder
open Finset
noncomputable section
variable {W : Type*}

/-- Exact algebraic random-order averaging and one-sided deficit charge.
Supports arbitrary finite order laws and cell-dependent corrections;
the probabilistic deficit lower bound is a separately checkable hypothesis. -/
theorem positive_part_after_random_order
    (Ω : Finset W) (p G Δ A B : W→ℝ) {H c expectedDeficit C : ℝ}
    (hp : ∀ ω∈Ω,0≤p ω) (hP : ∑ ω∈Ω,p ω=1) (hc : 0≤c)
    (hlocal : ∀ ω∈Ω,G ω+c*max (Δ ω-A ω-B ω) 0≤H)
    (hdef : expectedDeficit-C≤∑ ω∈Ω,p ω*Δ ω) :
    (∑ ω∈Ω,p ω*G ω)+c*max
      (expectedDeficit-(∑ ω∈Ω,p ω*A ω)-(∑ ω∈Ω,p ω*B ω)-C) 0≤H := by
  let L := fun ω => Δ ω-A ω-B ω
  let R := ∑ ω∈Ω,p ω*max (L ω) 0
  have hL : (∑ ω∈Ω,p ω*L ω) ≤ R :=
    sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left (le_max_left _ _) (hp ω hω))
  have hR : 0≤R := sum_nonneg (fun ω hω => mul_nonneg (hp ω hω) (le_max_right _ _))
  have h₁ : expectedDeficit-(∑ ω∈Ω,p ω*A ω)-(∑ ω∈Ω,p ω*B ω)-C≤R := by
    unfold L at hL
    simp_rw [mul_sub,sum_sub_distrib] at hL
    linarith only [hL,hdef]
  have hmax := max_le h₁ hR
  have hh := sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left (hlocal ω hω) (hp ω hω))
  have he (ω : W) : p ω*(G ω+c*max (Δ ω-A ω-B ω) 0) =
    p ω*G ω+c*(p ω*max (L ω) 0) := by unfold L; ring
  simp_rw [he] at hh
  rw [sum_add_distrib,← mul_sum,← sum_mul,hP,one_mul] at hh
  change (∑ ω∈Ω,p ω*G ω)+c*R≤H at hh
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hmax hc) _).trans hh

end
end FranklV10MaskedRandomOrder
#print axioms FranklV10MaskedRandomOrder.positive_part_after_random_order
