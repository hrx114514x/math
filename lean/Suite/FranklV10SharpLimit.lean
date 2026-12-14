import Suite.FranklV10OnePointSharp
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace FranklV10SharpLimit
open Finset Real Filter FranklV10OnePointSharp FranklV10ExpectedJoin
open scoped Classical Topology
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem unionWords_card_cases (x : J→Kind) :
    (unionWords x).card=1 ∨ (unionWords x).card=2 := by
  have hN : (unionWords x).Nonempty := by
    unfold unionWords
    apply Nonempty.image
    apply Fintype.piFinset_nonempty.mpr
    intro j
    cases he:x j <;> simp [examples,he]
  have hsub : unionWords x ⊆ ({∅,{()}} : Finset (Finset Unit)) := by
    intro w hw
    simp only [mem_insert,mem_singleton]
    by_cases he : ()∈w
    · right; ext a; cases a; simp [he]
    · left; ext a; cases a; simp [he]
  have hL := card_pos.mpr hN
  have hU := card_le_card hsub
  have hC : (({∅,{()}} : Finset (Finset Unit))).card=2 := by decide
  rw [hC] at hU
  omega

def avgJoin (p a : ℝ) (J : Type*) [Fintype J] [DecidableEq J] : ℝ :=
  ∑ x : J→Kind,productMass (sharpMass p a) x*log (unionWords x).card

def avgOne (p a : ℝ) : ℝ := ∑ k,sharpMass p a k*log (examples k).card

theorem log_unionWords (x : J→Kind) :
    log ((unionWords x).card:ℝ) = if (unionWords x).card=2 then log 2 else 0 := by
  rcases unionWords_card_cases x with h|h <;> simp [h]

theorem avgJoin_eq (p a : ℝ) :
    avgJoin p a J = ((1-p+a/2)^(Fintype.card J)-(1-p-a/2)^(Fintype.card J))*log 2 := by
  unfold avgJoin
  simp_rw [log_unionWords,mul_ite,mul_zero]
  rw [← sum_filter,← sum_mul,two_words_sharp_mass]

theorem avgOne_eq (p a : ℝ) : avgOne p a=a*log 2 := by
  unfold avgOne
  have h : (univ : Finset Kind)={Kind.empty,Kind.full,Kind.flexible} := by ext k; cases k <;> decide
  rw [h]
  have hPair : (({∅,{()}} : Finset (Finset Unit))).card=2 := by decide
  simp [sharpMass,examples,hPair]

theorem sharp_actual_ratio (p : ℝ) :
    Tendsto (fun a : ℝ => avgJoin p a J/avgOne p a) (𝓝[>]0)
      (𝓝 ((Fintype.card J:ℝ)*(1-p)^(Fintype.card J-1))) := by
  let h := FranklSharpAndScope.sharp_poly_deriv (Fintype.card J) p
  have ht := h.tendsto_slope_zero_right
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0)] with a ha
  have ha' : 0<a := ha
  rw [avgJoin_eq,avgOne_eq]
  simp only [zero_add,zero_div,add_zero,sub_zero,sub_self,smul_eq_mul]
  have hL : log (2:ℝ) ≠0 := (log_pos (by norm_num)).ne'
  field_simp [ha'.ne',hL] <;> ring

theorem sharp_laws_eventually_valid {p : ℝ} (hp : 0<p) (hp' : p<1) :
    ∀ᶠ a : ℝ in 𝓝[>]0,
      (∀ k,0≤sharpMass p a k) ∧ (∑ k,sharpMass p a k=1) := by
  have h₁ : ∀ᶠ a : ℝ in 𝓝[>]0,a<2*p := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  have h₂ : ∀ᶠ a : ℝ in 𝓝[>]0,a<2*(1-p) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  have h₀ : ∀ᶠ a : ℝ in 𝓝[>]0,0<a := self_mem_nhdsWithin
  filter_upwards [h₁,h₂,h₀] with a ha₁ ha₂ ha
  exact sharpMass_law ha.le (by linarith) (by linarith)

end
end FranklV10SharpLimit
#print axioms FranklV10SharpLimit.sharp_actual_ratio
#print axioms FranklV10SharpLimit.sharp_laws_eventually_valid
