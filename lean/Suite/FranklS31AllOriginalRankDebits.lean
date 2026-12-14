import Suite.FranklS31RowOneRankDebit

namespace FranklS31AllOriginalRankDebits
open Real Set FranklV10MaskedConstants FranklV10MaskedCurvature FranklV10Coupling
open FranklS31Directed FranklS31RowOneRankDebit
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 14000

structure Probe where
  κ : ℚ
  v : ℚ
  lowerRank : ℚ
  error : ℚ
  upperDebit : ℚ

def originalSeven : Fin 7→Probe := ![
  ⟨0.1329314,0.05956,0.004019,0.00001,0.00830⟩,
  ⟨0.1687919,0.07646,0.0065695,0.00002,0.01348⟩,
  ⟨0.1930121,0.08803,0.0086627,0.00002,0.01771⟩,
  ⟨0.2227384,0.10236,0.0116418,0.00002,0.02372⟩,
  ⟨0.2596373,0.12031,0.0159715,0.00002,0.03245⟩,
  ⟨0.2774133,0.12899,0.0183023,0.00001,0.03715⟩,
  ⟨0.2900789,0.13519,0.0200616,0.00002,0.04072⟩]

def rankProbe (v : ℚ) : Expr :=
  .add (.sub (.div (.sub (entropyQ (uQ v)) (entropyQ (uQ 0))) (e rQ))
    (.sub (entropyQ (yQ v)) (entropyQ (yQ 0)))) (.mul kQ (e v))
def slopeProbe (v : ℚ) : Expr := .add (.sub (slopeQ (uQ v)) (slopeQ (yQ v))) kQ

theorem rankProbe_exact (v : ℚ) (ρ : ℕ→ℝ) : (rankProbe v).real ρ=aR (v:ℝ) := by
  change (rankProbe v).real ρ=((bitEntropy (uR v)-bitEntropy (uR 0))/rR-
    (bitEntropy (yR v)-bitEntropy (yR 0))+kR*v)
  norm_num [rankProbe,entropyQ,slopeQ,kQ,e,Expr.real,yQ,uQ,sQ,θQ,rQ,
    bitEntropy,entropyTerm,entropySlope,yR,uR,sR,θR,rR,kR,Rat.cast_ofScientific,
    Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div]
  <;> ring

theorem slopeProbe_exact (v : ℚ) (ρ : ℕ→ℝ) : (slopeProbe v).real ρ=lR (v:ℝ) := by
  change (slopeProbe v).real ρ=entropySlope (uR v)-entropySlope (yR v)+kR
  norm_num [slopeProbe,slopeQ,kQ,e,Expr.real,yQ,uQ,sQ,θQ,rQ,
    entropySlope,yR,uR,sR,θR,rR,kR,Rat.cast_ofScientific,
    Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div]
  <;> ring

theorem seven_row_exact_checks (i : Fin 7) :
    let P := originalSeven i
    let A := (rankProbe P.v).interval inputBox
    let L := (slopeProbe P.v).interval inputBox
    A.1=true ∧ L.1=true ∧ P.lowerRank≤A.2.lo ∧
      P.κ-P.error≤L.2.lo ∧ L.2.hi≤P.κ+P.error ∧
      0≤P.v ∧ P.v≤sQ*(1-sQ) ∧ 0≤P.error ∧
      (2.12392:ℚ)*(P.κ*P.v-P.lowerRank+P.error*0.24)≤P.upperDebit := by
  revert i
  decide +kernel

theorem arbitrary_rank_supporting_line {v x : ℝ}
    (hv : v∈Icc (0:ℝ) base) (hx : x∈Icc (0:ℝ) base) :
    aR x+lR x*(v-x)≤aR v := by
  have hD : HasDerivAt aR (lR x) x := FranklV22YZLateRankConjugate.adjustedRank_deriv hx
  rcases lt_trichotomy x v with h | h | h
  · have t := adjusted_rank_is_convex.le_slope_of_hasDerivAt hx hv h hD
    rw [slope_def_field] at t
    have D := (le_div_iff₀ (sub_pos.mpr h)).mp t
    linarith only [D]
  · simp [h]
  · have t := adjusted_rank_is_convex.slope_le_of_hasDerivAt hv hx h hD
    rw [slope_def_field] at t
    have D := (div_le_iff₀ (sub_pos.mpr h)).mp t
    linarith only [D]

/-- Actual row-wise uniform rank-debit upper, for all seven true
S31 slopes. Takes no root location, optimization oracle, or debit bound
as input. The candidate tangent is validated at exact rational values. -/
theorem actual_seven_row_S31_rank_debit_uniform (i : Fin 7) {v : ℝ}
    (hv : v∈Icc (0:ℝ) base) :
    2.12392*((originalSeven i).κ*v-aR v)≤(originalSeven i).upperDebit := by
  let P := originalSeven i
  obtain ⟨A,L,hA,hlo,hhi,hv0,hv1,he,hnum⟩ := seven_row_exact_checks i
  change 2.12392*((P.κ:ℝ)*v-aR v)≤(P.upperDebit:ℝ)
  have inp (j : ℕ) : (inputBox j).Holds ((fun _ : ℕ=>(0:ℝ)) j) :=
    by simpa [inputBox] using holds_point (0:ℚ)
  have ar := interval_sound (rankProbe P.v) _ inputBox inp A
  have lr := interval_sound (slopeProbe P.v) _ inputBox inp L
  rw [rankProbe_exact] at ar
  rw [slopeProbe_exact] at lr
  have alp : (P.lowerRank:ℝ)≤aR (P.v:ℝ) := (Rat.cast_le.mpr hA).trans ar.1
  have qlo : (((P.κ-P.error : ℚ):ℝ))≤((slopeProbe P.v).interval inputBox).2.lo :=
    Rat.cast_le.mpr hlo
  have qhi : (((slopeProbe P.v).interval inputBox).2.hi:ℝ)≤(((P.κ+P.error : ℚ):ℝ)) :=
    Rat.cast_le.mpr hhi
  rw [Rat.cast_sub] at qlo
  rw [Rat.cast_add] at qhi
  have slo : (P.κ:ℝ)-(P.error:ℝ)≤lR (P.v:ℝ) := by
    exact qlo.trans lr.1
  have shi : lR (P.v:ℝ)≤(P.κ:ℝ)+(P.error:ℝ) := by
    exact lr.2.trans qhi
  have hx0 : (0:ℝ)≤(P.v:ℝ) := by exact_mod_cast hv0
  have hx1 : (P.v:ℝ)≤base := by
    have h : (P.v:ℝ)≤((sQ*(1-sQ):ℚ):ℝ) := Rat.cast_le.mpr hv1
    simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_ofScientific,sQ,sR,base] using h
  have line := arbitrary_rank_supporting_line hv ⟨hx0,hx1⟩
  have bmax : base≤0.24 := by norm_num [base,sR]
  have hAB : |(P.κ:ℝ)-lR (P.v:ℝ)|≤(P.error:ℝ) :=
    abs_le.mpr ⟨by linarith only [shi],by linarith only [slo]⟩
  have hDist : |v-(P.v:ℝ)|≤0.24 :=
    abs_le.mpr ⟨by linarith only [hv.1,hx1,bmax],by linarith only [hv.2,hx0,bmax]⟩
  have hMul : ((P.κ:ℝ)-lR (P.v:ℝ))*(v-(P.v:ℝ))≤(P.error:ℝ)*0.24 := by
    have herr : (0:ℝ)≤(P.error:ℝ) := by exact_mod_cast he
    calc
      _ ≤ |((P.κ:ℝ)-lR (P.v:ℝ))*(v-(P.v:ℝ))| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ _ := mul_le_mul hAB hDist (abs_nonneg _) herr
  have combined : (P.κ:ℝ)*v-aR v≤(P.κ:ℝ)*(P.v:ℝ)-(P.lowerRank:ℝ)+(P.error:ℝ)*0.24 := by
    have e : (P.κ:ℝ)*v-(aR (P.v:ℝ)+lR (P.v:ℝ)*(v-(P.v:ℝ)))=
        (P.κ:ℝ)*(P.v:ℝ)-aR (P.v:ℝ)+((P.κ:ℝ)-lR (P.v:ℝ))*(v-(P.v:ℝ)) := by ring
    calc
      _ ≤ (P.κ:ℝ)*v-(aR (P.v:ℝ)+lR (P.v:ℝ)*(v-(P.v:ℝ))) := sub_le_sub_left line _
      _ = _ := e
      _ ≤ _ := by linarith only [alp,hMul]
  have numeric_real :
      (((2.12392:ℚ)*(P.κ*P.v-P.lowerRank+P.error*0.24):ℚ):ℝ)≤(P.upperDebit:ℝ) :=
    Rat.cast_le.mpr hnum
  refine (mul_le_mul_of_nonneg_left combined (show (0:ℝ)≤2.12392 by norm_num)).trans ?_
  norm_num [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_ofScientific] at numeric_real ⊢
  exact numeric_real

end
end FranklS31AllOriginalRankDebits

#print axioms FranklS31AllOriginalRankDebits.actual_seven_row_S31_rank_debit_uniform

