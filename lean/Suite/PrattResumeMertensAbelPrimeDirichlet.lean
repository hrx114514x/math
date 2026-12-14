import Suite.PrattResumeMertensAbelResidual
import Mathlib.Analysis.PSeries

namespace Pratt
open Filter Set MeasureTheory
open scoped Topology BigOperators Classical
noncomputable section

def prattMertensAbelPrimeTerm (s : ℝ) (p : ℕ) : ℝ :=
  if p.Prime then ((p:ℝ)^(-(1+s))) else 0

/-- The smoothed actual finite prefix is exactly the prime Dirichlet
series. Interchanging the integral and series is justified by the
positive absolutely summable p-series for every s>0. -/
theorem pratt_mertens_abel_prime_dirichlet (s : ℝ) (hs : 0<s)
    (hExp : IntegrableOn (fun u : ℝ=>Real.exp (-u)) (Ioi 0))
    (hTail : ∀ t : ℝ, (∫ u : ℝ in Ioi t,Real.exp (-u))=Real.exp (-t)) :
    (∫ u : ℝ in Ioi 0, Real.exp (-u)*prattMertensPrimeReciprocal (u/s)) =
      ∑' p : ℕ,prattMertensAbelPrimeTerm s p := by
  let G (p : ℕ) (u : ℝ) : ℝ :=
    if p.Prime then (Ici (s*Real.log (p:ℝ))).indicator (fun t=>Real.exp (-t)/(p:ℝ)) u else 0
  have hIn (p : ℕ) : IntegrableOn (G p) (Ioi 0) := by
    by_cases P : p.Prime
    · simp only [G,if_pos P]
      exact (hExp.div_const _).indicator measurableSet_Ici
    · simp [G,P]
  have g0 (p : ℕ) (u : ℝ) : 0≤G p u := by
    by_cases h : p.Prime
    · dsimp [G]
      rw [if_pos h]
      by_cases hu : u∈Ici (s*Real.log (p:ℝ))
      · rw [Set.indicator_of_mem hu]
        positivity
      · rw [Set.indicator_of_not_mem hu]
    · simp [G,h]
  have hInt (p : ℕ) : (∫ u : ℝ in Ioi 0,G p u)=prattMertensAbelPrimeTerm s p := by
    by_cases P : p.Prime
    · have p0 : (0:ℝ)<p := by exact_mod_cast P.pos
      have p1 : (1:ℝ)<p := by exact_mod_cast P.one_lt
      have L0 := mul_pos hs (Real.log_pos p1)
      have SI : Ioi (0:ℝ)∩Ici (s*Real.log (p:ℝ))=Ici (s*Real.log (p:ℝ)) :=
        Set.inter_eq_right.mpr (fun _ h=>L0.trans_le h)
      have iv : ((p:ℝ)⁻¹)=Real.exp (-Real.log (p:ℝ)) := by rw [Real.exp_neg,Real.exp_log p0]
      simp only [G,prattMertensAbelPrimeTerm,if_pos P]
      rw [setIntegral_indicator measurableSet_Ici,SI,integral_Ici_eq_integral_Ioi,
        integral_div,hTail,Real.rpow_def_of_pos p0,div_eq_mul_inv,
        iv,←Real.exp_add]
      congr 1
      ring
    · simp [G,prattMertensAbelPrimeTerm,P]
  have hS : Summable (prattMertensAbelPrimeTerm s) := by
    apply Summable.of_nonneg_of_le _ _
      (Real.summable_nat_rpow_inv.mpr (by linarith : 1<1+s))
    · intro p
      by_cases P : p.Prime <;> simp [prattMertensAbelPrimeTerm,P,Real.rpow_nonneg]
    · intro p
      rw [←Real.rpow_neg (Nat.cast_nonneg p)]
      by_cases P : p.Prime <;> simp [prattMertensAbelPrimeTerm,P,Real.rpow_nonneg]
  have hW : Summable (fun p=>∫ u : ℝ in Ioi 0,‖G p u‖) := by
    have E : (fun p=>∫ u : ℝ in Ioi 0,‖G p u‖)=prattMertensAbelPrimeTerm s := by
      funext p
      have norm_eq (u : ℝ) : ‖G p u‖=G p u := by rw [Real.norm_eq_abs,abs_of_nonneg (g0 p u)]
      simp_rw [norm_eq]
      exact hInt p
    rw [E]
    exact hS
  calc
    _ = ∫ u : ℝ in Ioi 0,∑' p : ℕ,G p u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      let P := (Finset.Icc 1 ⌊Real.exp (u/s)⌋₊).filter Nat.Prime
      have I (p : ℕ) : p∈P ↔ p.Prime ∧ s*Real.log (p:ℝ)≤u := by
        constructor
        · intro hp
          obtain ⟨hI,hP⟩ := Finset.mem_filter.mp hp
          have B := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hI).2
          have L := Real.log_le_log (by exact_mod_cast hP.pos) B
          rw [Real.log_exp] at L
          exact ⟨hP,by simpa only [mul_comm] using (le_div_iff₀ hs).mp L⟩
        · intro h
          obtain ⟨hp,hL⟩:=h
          have B : Real.log (p:ℝ)≤u/s := (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hL)
          have E := Real.exp_le_exp.mpr B
          rw [Real.exp_log (by exact_mod_cast hp.pos : (0:ℝ)<p)] at E
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,
            (Nat.le_floor_iff (Real.exp_pos _).le).mpr E⟩,hp⟩
      change Real.exp (-u)*prattMertensPrimeReciprocal (u/s)=∑' p : ℕ,G p u
      rw [tsum_eq_sum (s:=P) (f:=fun p : ℕ=>G p u)]
      · unfold prattMertensPrimeReciprocal
        change Real.exp (-u)*(∑ p∈P,1/(p:ℝ))=∑ p∈P,G p u
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p h
        obtain ⟨hP,hL⟩ := (I p).mp h
        rw [show G p u=Real.exp (-u)/(p:ℝ) by
          dsimp only [G]
          rw [if_pos hP,Set.indicator_of_mem (show u∈Ici (s*Real.log (p:ℝ)) from hL)]]
        simp only [div_eq_mul_inv,one_mul]
      · intro p hp
        by_cases pp : p.Prime
        · have H : u∉Ici (s*Real.log (p:ℝ)) := fun h=>hp ((I p).mpr ⟨pp,h⟩)
          dsimp only [G]
          rw [if_pos pp,Set.indicator_of_not_mem H]
        · simp [G,pp]
    _ = ∑' p : ℕ,∫ u : ℝ in Ioi 0,G p u :=
      (integral_tsum_of_summable_integral_norm hIn hW).symm
    _ = _ := tsum_congr hInt

#print axioms pratt_mertens_abel_prime_dirichlet
end
end Pratt
