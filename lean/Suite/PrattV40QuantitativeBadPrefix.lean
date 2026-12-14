import Suite.PrattV40QuantitativeBadEvent
import Mathlib.Data.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Exp

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

/-- The real low-state/target-vector union step: the actual terminal
low state and target vector can be arbitrarily dependent. -/
theorem low_state_bad_prefix_union {Ω E V : Type*} (W : Finset Ω)
    (L : Finset E) (B : E → Finset V) (e : Ω → E) (v : Ω → V) (ρ : Ω → ℝ)
    (K C : ℝ) (hC : 0 ≤ C) (hρ : ∀ x ∈ W, 0 ≤ ρ x)
    (hB : ∀ l ∈ L, ((B l).card : ℝ) ≤ K)
    (hEvent : ∀ l ∈ L, ∀ u ∈ B l,
      (∑ x ∈ W, if e x = l ∧ v x = u then ρ x else 0) ≤ C) :
    (∑ x ∈ W, if e x ∈ L ∧ v x ∈ B (e x) then ρ x else 0) ≤ (L.card : ℝ)*K*C := by
  classical
  let J := L.sigma (fun l => B l)
  let T := fun j : Σ _ : E, V => W.filter (fun x => e x = j.1 ∧ v x = j.2)
  have hEq : W.filter (fun x => e x ∈ L ∧ v x ∈ B (e x)) = J.biUnion T := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxw,hxl,hxb⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_biUnion.mpr ⟨⟨e x,v x⟩,Finset.mem_sigma.mpr ⟨hxl,hxb⟩,
        Finset.mem_filter.mpr ⟨hxw,rfl,rfl⟩⟩
    · intro hx
      obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hjl,hjb⟩ := Finset.mem_sigma.mp hj
      obtain ⟨hxw,hxe,hxv⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxw, hxe.symm ▸ hjl, by rwa [hxe,hxv]⟩
  rw [← Finset.sum_filter,hEq]
  have hρ' : ∀ x ∈ J.biUnion T, 0 ≤ ρ x := by
    intro x hx
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
    exact hρ x (Finset.mem_filter.mp hj).1
  have hcount : (J.card : ℝ) ≤ (L.card : ℝ)*K := by
    rw [Finset.card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ _l ∈ L, K := Finset.sum_le_sum hB
      _ = _ := by simp
  calc
    _ ≤ ∑ j ∈ J, ∑ x ∈ T j, ρ x := finite_mass_union_bound J T ρ hρ'
    _ ≤ ∑ _j ∈ J, C := by
      apply Finset.sum_le_sum
      intro j hj
      have hh := Finset.mem_sigma.mp hj
      simpa only [T,Finset.sum_filter] using hEvent j.1 hh.1 j.2 hh.2
    _ = (J.card : ℝ)*C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount hC

/-- Original badcost arithmetic: entropy loss of a bad target set
outweighs the two profile costs and the low-state enumeration cost. -/
theorem prefix_badcost_exponent (P R B K U n eta sigma tau : ℝ)
    (hP : 0 < P) (hR : 0 ≤ R) (hB : 0 ≤ B) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hR' : R ≤ Real.exp (2*eta*n)) (hB' : B ≤ Real.exp (2*eta*n))
    (hK' : K ≤ P * Real.exp (-tau*n)) (hU' : U ≤ Real.exp (sigma*n)) :
    U*K*(2*R*B/P) ≤ 2*Real.exp ((4*eta+sigma-tau)*n) := by
  have ha : 2*R*B/P ≤ 2*Real.exp (2*eta*n)*Real.exp (2*eta*n)/P := by
    apply div_le_div_of_nonneg_right _ hP.le
    gcongr
  calc
    _ ≤ (Real.exp (sigma*n) * (P * Real.exp (-tau*n))) *
        (2*Real.exp (2*eta*n)*Real.exp (2*eta*n)/P) :=
      mul_le_mul (mul_le_mul hU' hK' hK (by positivity)) ha (by positivity) (by positivity)
    _ = _ := by
      have he : Real.exp ((4*eta+sigma-tau)*n) = Real.exp (sigma*n) *
          Real.exp (-tau*n)*Real.exp (2*eta*n)*Real.exp (2*eta*n) := by
        rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
        congr 1
        ring
      rw [he]
      field_simp <;> ring

#print axioms low_state_bad_prefix_union
#print axioms prefix_badcost_exponent
end
end QuantitativePratt
