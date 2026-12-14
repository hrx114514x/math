import Suite.FranklV10ShiftFrequencyConclusion

namespace FranklV10ShiftFrequencyWitness
open Finset FranklV10ShiftFrequencyConclusion FranklV10ShiftRegularization
open FranklV10ShiftRows FranklV10ShiftSmoothedLaw FranklV10ShiftSmoothRates
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

theorem actual_uniform_frequency (F : Finset (Word I)) (i : I) :
    rate (uniformOn F) (fun x => x i) = ((F.filter (fun x => x i=true)).card:ℝ)/F.card := by
  unfold rate uniformOn
  have he (x : Word I) :
      (if x i=true then if x∈F then 1/(F.card:ℝ) else 0 else 0) =
      if x∈F.filter (fun x => x i=true) then 1/(F.card:ℝ) else 0 := by
    by_cases hx : x∈F <;> by_cases hi : x i=true <;> simp [hx,hi]
  simp_rw [he]
  rw [←sum_filter,show univ.filter (fun x => x∈F.filter (fun x => x i=true)) =
    F.filter (fun x => x i=true) by ext x; simp]
  simp [div_eq_mul_inv]

/-- Actual element witness, no abstract supremum left. The unresolved equal-frequency
estimate is still an explicit input, not a theorem of this module. -/
theorem shifted_frequency_witness (F : Finset (Word I))
    (hF : ∀ ⦃x y : Word I⦄,x∈F→y∈F→(fun i => x i || y i)∈F)
    (hpoint : ∃ x∈F,∃ i,x i=true)
    (hregular : ∀ (J : Type u) [Fintype J] [DecidableEq J],
      EqualFrequencyEstimate J 0.3888 FranklV10ShiftAssembly.g) :
    ∃ i : I, 0.388801100304≤((F.filter (fun x => x i=true)).card:ℝ)/F.card := by
  obtain ⟨x,hx,j,hj⟩ := hpoint
  have hNj := Finset.card_pos.mpr ⟨x,hx⟩
  by_cases hN : 1<F.card
  · let score := fun i : I => rate (uniformOn F) (fun x => x i)
    obtain ⟨i,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset I) score ⟨j,mem_univ _⟩
    have hjp : 0<score j := by
      unfold score
      rw [actual_uniform_frequency]
      have hh : 0<(F.filter (fun x => x j=true)).card := Finset.card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hj⟩⟩
      exact div_pos (by exact_mod_cast hh) (by exact_mod_cast hNj)
    have him := hjp.trans_le (hmax _ (mem_univ j))
    have hi := shift_exact_frequency_conclusion F (score i) hF hN him
      (fun y => hmax y (mem_univ y)) hregular
    exact ⟨i,(show 0.388801100304≤score i from hi).trans_eq (actual_uniform_frequency F i)⟩
  · have h1 : F.card=1 := by omega
    obtain ⟨y,hy⟩ := Finset.card_eq_one.mp h1
    have he : F={x} := by
      have hx' : x=y := mem_singleton.mp (hy ▸ hx)
      simpa [hx'] using hy
    exact ⟨j,by rw [he,Finset.filter_singleton]; simp [hj]; norm_num⟩

end
end FranklV10ShiftFrequencyWitness
#print axioms FranklV10ShiftFrequencyWitness.shifted_frequency_witness
