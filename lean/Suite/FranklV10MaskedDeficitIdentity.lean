import Suite.FranklV10MaskedDeficit

namespace FranklV10MaskedDeficitIdentity
open Finset
noncomputable section
variable {I W : Type*} [DecidableEq I]

/-- The actual deficit function used in the note. -/
def deficit (h : I→ℝ) (entropy : Finset I→ℝ) (S : Finset I) :=
  (∑ i∈S,h i)-entropy S

theorem weighted_deficit_identity
    (Ω : Finset W) (A : Finset I) (p : W→ℝ) (M : W→Finset I)
    (h fullCond : I→ℝ) (entropy : Finset I→ℝ) (hA : ∀ ω∈Ω,M ω⊆A) :
    let s := fun i => ∑ ω∈Ω,if i∈M ω then p ω else 0
    (∑ ω∈Ω,p ω*entropy (M ω))-(∑ i∈A,s i*fullCond i) =
      (∑ i∈A,s i*(h i-fullCond i))-(∑ ω∈Ω,p ω*deficit h entropy (M ω)) := by
  dsimp only
  have hm (ω : W) (hω : ω∈Ω) :
      p ω*(∑ i∈M ω,h i) = ∑ i∈A,h i*(if i∈M ω then p ω else 0) := by
    have hfilter : A.filter (fun i => i∈M ω)=M ω := by
      ext i
      rw [mem_filter]
      exact ⟨And.right,fun hi => ⟨hA ω hω hi,hi⟩⟩
    calc
      _ = ∑ i∈A.filter (fun i => i∈M ω),p ω*h i := by rw [hfilter,mul_sum]
      _ = _ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro i hiA
        by_cases hi : i∈M ω <;> simp [hi,mul_comm]
  have he := sum_congr rfl hm
  rw [sum_comm] at he
  simp only [← mul_sum] at he
  simp only [deficit,mul_sub,sum_sub_distrib]
  have hcomm (i : I) : (∑ ω∈Ω,if i∈M ω then p ω else 0)*h i =
      h i*(∑ ω∈Ω,if i∈M ω then p ω else 0) := mul_comm _ _
  simp_rw [hcomm]
  linarith only [he]

end
end FranklV10MaskedDeficitIdentity
#print axioms FranklV10MaskedDeficitIdentity.weighted_deficit_identity
