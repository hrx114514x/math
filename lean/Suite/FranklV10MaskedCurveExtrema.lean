import Suite.FranklV10MaskedCurveOptimizer

namespace FranklV10MaskedCurveExtrema
open Set Finset FranklV10MaskedCurveOptimizer
noncomputable section

def fullWord (n : ℕ) : Binary n := fun _ => true
def emptyWord (n : ℕ) : Binary n := fun _ => false

theorem empty_ne_full {n : ℕ} (hn : 0<n) : emptyWord n≠fullWord n := by
  intro h
  have hh := congrFun h (⟨0,hn⟩ : Fin n)
  simp [emptyWord,fullWord] at hh

/-- Mixing the empty and full words supplies every regular marginal
rate, including the degenerate zero-coordinate case. -/
theorem curveDomain_nonempty {n : ℕ} (G : Finset (Binary n))
    (hE : emptyWord n∈G) (hF : fullWord n∈G) {s : ℝ} (hs : 0≤s) (hs' : s≤1) :
    (curveDomain G s).Nonempty := by
  classical
  by_cases hn : 0<n
  · let p : Binary n→ℝ := fun w =>
      (if w=fullWord n then s else 0)+(if w=emptyWord n then 1-s else 0)
    refine ⟨p,?_,?_,?_,?_⟩
    · intro w
      by_cases h₁ : w=fullWord n
      · subst w
        simp [p,(empty_ne_full hn).symm,hs,hs']
      · by_cases h₂ : w=emptyWord n
        · simp [p,h₂,empty_ne_full hn,sub_nonneg.mpr hs',sub_le_self _ hs]
        · simp [p,h₁,h₂]
    · simp [p,sum_add_distrib]
    · intro i
      rw [sum_filter]
      have he (w : Binary n) : (if w i=true then p w else 0)=(if w=fullWord n then s else 0) := by
        by_cases h₁ : w=fullWord n
        · subst w
          simp [p,fullWord,(empty_ne_full hn).symm]
        · by_cases h₂ : w=emptyWord n
          · subst w
            simp [p,emptyWord,empty_ne_full hn]
          · simp [p,h₁,h₂]
      simp_rw [he]
      simp
    · intro w hw
      have h₁ : w≠fullWord n := by intro he; exact hw (he ▸ hF)
      have h₂ : w≠emptyWord n := by intro he; exact hw (he ▸ hE)
      simp [p,h₁,h₂]
  · have hn₀ : n=0 := Nat.eq_zero_of_not_pos hn
    subst n
    let p : Binary 0→ℝ := fun w => if w=emptyWord 0 then 1 else 0
    refine ⟨p,?_,?_,?_,?_⟩
    · intro w
      by_cases h : w=emptyWord 0 <;> simp [p,h]
    · have he (w : Binary 0) : w=emptyWord 0 := Subsingleton.elim _ _
      have hp (w : Binary 0) : p w=1 := by simp [p,he w]
      simp_rw [hp]
      simp
    · intro i
      exact Fin.elim0 i
    · intro w hw
      have hh : w≠emptyWord 0 := by intro he; exact hw (he ▸ hE)
      simp [p,hh]

end
end FranklV10MaskedCurveExtrema
#print axioms FranklV10MaskedCurveExtrema.curveDomain_nonempty
