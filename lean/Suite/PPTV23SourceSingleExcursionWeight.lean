import Suite.PPTV23SourceSingleExcursion

namespace LeanSuite.PPTSlot
noncomputable section
variable {n leaves : ℕ}
local notation "W" => sourceWalkVertex n leaves

theorem source_single_excursion_continuous_lower (δ μ ν c : ℝ)
    (hd : 0≤δ) (hm : 0≤μ) (hn : 0≤ν) (hc : 0<c) (hL : 0<leaves)
    (hu : ∀ i : W,sourceExitRate (sourceWalkRate δ μ ν) i≤c)
    (s l : ℕ) (i j : Fin (n+1)) (dist : i.val+l=j.val) :
    let q : W→W→ℝ := sourceWalkRate δ μ ν
    Real.exp (-c)*(μ^2*(c-μ)^s*δ^l/((s+2+l).factorial:ℝ)) ≤
      resetContinuousMass q sourceWalkIsReset c 1 (.inl i) (.inl j) := by
  dsimp only
  let q : W→W→ℝ := sourceWalkRate δ μ ν
  let a := cleanUniformizedRate q sourceWalkIsReset c
  let b := resetUniformizedRate q sourceWalkIsReset c
  have qp (i j : W) : 0≤q i j := sourceWalkRate_nonneg δ μ ν hd hm hn i j
  have sm := resetContinuousMass_summable q sourceWalkIsReset c 1 hc (by norm_num) qp hu (.inl i) (.inl j)
  have xx (k : ℕ) : 0≤poissonWeight (c*1) k * resetPathMass a b k (.inl i) (.inl j) :=
    mul_nonneg (poissonWeight_nonneg _ (by simpa using hc.le) _)
      (uniformized_pathMass_split_bounds q sourceWalkIsReset c hc qp hu k (.inl i) (.inl j)).2.1
  have yy := sm.le_tsum (s+2+l) (fun k _ => xx k)
  have ll := source_single_excursion_mass_lower δ μ ν c hd hm hn hc hL hu s l i j dist
  dsimp only at ll
  calc
    _ = poissonWeight (c*1) (s+2+l)*((μ/c)^2*(1-μ/c)^s*(δ/c)^l) := by
      unfold poissonWeight
      simp only [mul_one]
      rw [show 1-μ/c=(c-μ)/c by field_simp]
      simp only [div_pow,pow_add]
      field_simp
      ring
    _ ≤ poissonWeight (c*1) (s+2+l)*resetPathMass a b (s+2+l) (.inl i) (.inl j) :=
      mul_le_mul_of_nonneg_left ll (poissonWeight_nonneg _ (by simpa using hc.le) _)
    _ ≤ _ := yy

#print axioms source_single_excursion_continuous_lower
end
end LeanSuite.PPTSlot
