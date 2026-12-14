import Suite.FranklV22YZS7BaselineAll
import Suite.FranklV22YZS7GenericMixedWeighted
import Suite.FranklV22YZS7OfficialGeom
import Suite.FranklV22YZS7RayReduction
import Suite.FranklV22YZS7HighMass
import Suite.FranklV22YZLargeMeanSourcePayment
namespace FranklV22YZS7Complete
open Real Set Finset Filter FranklV22YZS7Ledger FranklV22YZS7NormalizedCells
open FranklV22YZS7Ray80 (t anchor_pos)
open FranklV22YZS7OfficialGeom FranklV22YZS7LedgerSound FranklV22YZS7MixedTailLedger
open FranklV22YZS7BaselineAll FranklV22YZS7GenericMixed FranklV22YZS7RayReduction
open FranklV22YZS7Net FranklV22YZS7Projection FranklV22YZExteriorGram FranklV22ShiftEntropySeries
open FranklV22YZS12GateOptimizer FranklV22YZS12GateUpper FranklV22YZActualSecondPlane
open FranklV22YZAdaptiveSecondTier FranklV22YZActualExteriorDebit FranklV22ShiftEntropyConcave
open scoped BigOperators
def official_mixed_compact_replay : Bool :=
  officialMixed.all (fun (j,ps)=>ps.all (fun p=>lowerTile j p && upperTile j p))

private theorem true_cross_nonneg (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) : 0≤D x y := by
  rcases eq_or_lt_of_le hx.1 with H|H
  · rw [←H]; simp [D,h]
  rcases eq_or_lt_of_le hy.1 with K|K
  · rw [←K]; simp [D,h]
  have L : Filter.Tendsto (fun N => x*y*F x y N) Filter.atTop (nhds (D x y)) := by
    convert (gram_limit H hx.2 K hy.2).const_mul (x*y) using 1
    unfold D
    field_simp [H.ne',K.ne']
    ring
  apply ge_of_tendsto L
  apply Filter.Eventually.of_forall
  intro n
  unfold F
  apply mul_nonneg (mul_nonneg hx.1 hy.1)
  exact sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (coef_nonneg i)
    (sub_nonneg.2 (pow_le_one₀ hx.1 hx.2))) (sub_nonneg.2 (pow_le_one₀ hy.1 hy.2)))

theorem actual_original_s7_from_exact_mixed_replay {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (hReplay : official_mixed_compact_replay=true) (w x : I→ℝ) (tr : I→C)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) (hm : 0.61135≤WAvg w x)
    (he : WAvg w (fun i=>h (x i))≤0.295) :
    debit w x≤0.21576*actualWeightedOptimizer w x tr := by
  let a := aAbove w x 0.993
  have P0 := actualOptimizer_nonneg w x tr hw hW hx
  by_cases H : 0.4≤a
  · exact (FranklV22YZS7HighMass.actual_s7_high_tail_mass_debit w x tr hw hW hx H).trans
      (mul_le_mul_of_nonneg_right (by norm_num [FranklV22YZS7HighMass.om]) P0)
  have ht : (t:ℝ)∈Icc (0:ℝ) 1 := by norm_num [t]
  apply original_debit_from_ray_supports w x hw hx (t:ℝ) _ ht anchor_pos P0
    (fun i=>true_cross_nonneg _ _ (hx i) ht)
  intro j hj
  have Om : (FranklV22YZS7Ray80.om:ℝ)=0.21576*(1-1/(80^2:ℝ)) := by
    norm_num [FranklV22YZS7Ray80.om]
  have B : (∑ i,w i*score j (x i))≤
      sqrt (FranklV22YZS7Ray80.om:ℝ)*sqrt (actualWeightedOptimizer w x tr) := by
    by_cases J : 30≤j
    · have Jm : j∈officialBaseline := by
        rw [exact_official_plane_ledger.1]
        apply List.mem_map.mpr
        exact ⟨j-30,List.mem_range.mpr (by omega),by omega⟩
      exact actual_all_baseline_weighted j Jm w x tr hw hW hx
    · have Jm : j∈officialMixed.map Prod.fst := by
        rw [exact_official_plane_ledger.2.1]
        exact List.mem_range.mpr (by omega)
      obtain ⟨⟨k,rows⟩,Q,EQ⟩ := List.mem_map.mp Jm
      change k=j at EQ
      subst k
      have G : tilePartition 0 rows=true :=
        List.all_eq_true.mp exact_official_plane_ledger.2.2.2 _ Q
      have A : 0≤a := by
        unfold a aAbove WAvg
        apply sum_nonneg
        intro i _
        apply mul_nonneg (hw i)
        by_cases HB : 0.993≤x i <;> simp [HB,(hx i).1]
      obtain ⟨p, hp, C, hleft, hright⟩ := choose_actual_tile 0 rows G a (by push_cast; exact A) (by
        have HH := lt_of_not_ge H
        norm_num at HH ⊢
        exact HH)
      have hhReplay := hReplay
      unfold official_mixed_compact_replay at hhReplay
      have V := List.all_eq_true.mp hhReplay _ Q
      have VR := List.all_eq_true.mp V _ hp
      rw [Bool.and_eq_true] at VR
      obtain ⟨L,R⟩ := VR
      have V' := List.all_eq_true.mp exact_all_tail_prices _ Q
      have VR' := List.all_eq_true.mp V' _ hp
      rw [Bool.and_eq_true] at VR'
      have TR := VR'.2
      have V'' := List.all_eq_true.mp exact_all_simple_low_prices _ Q
      have TL := List.all_eq_true.mp V'' _ hp
      have D : 0≤sqrtU (1-p.left) ∧ 1-p.left≤(sqrtU (1-p.left))^2 :=
        of_decide_eq_true <| List.all_eq_true.mp (List.all_eq_true.mp exact_all_left_denominators _ Q) _ hp
      have Z (y : ℕ×ℚ) (hy : y∈p.weights) (y0 : y.1≠0) :
          (officialParams[y.1-1]!:ℝ)∈Icc (0:ℝ) 1 := by
        have M := (tileCheck_parts p C).2.1
        have W := (of_decide_eq_true (List.all_eq_true.mp M y hy)).1
        exact parameter_indexed y.1 W y0
      have mU : WAvg w x≤1 := by
        have H := sum_le_sum (fun i (_ : i∈(univ : Finset I)) => mul_le_mul_of_nonneg_left (hx i).2 (hw i))
        simpa [WAvg,hW] using H
      exact actual_generic_mixed_weighted j p C L R TL TR D Z w x tr hw hW hx ⟨hm,mU⟩ he ⟨hleft,hright⟩
  let z : ℚ := (j:ℚ)/80
  have Q : (FranklV22YZS7NormalizedCells.d₁ z:ℝ)=FranklV22YZS7Net.d₁ (z:ℝ) ∧
      (FranklV22YZS7NormalizedCells.d₂ z:ℝ)=FranklV22YZS7Net.d₂ (z:ℝ) := by
    unfold FranklV22YZS7NormalizedCells.d₁ FranklV22YZS7NormalizedCells.d₂
      FranklV22YZS7Net.d₁ FranklV22YZS7Net.d₂
    push_cast
    exact ⟨rfl,rfl⟩
  unfold score at B
  change (∑ i,w i*((FranklV22YZS7NormalizedCells.d₁ z:ℝ)*anchorProjection (x i) (t:ℝ)+
    (FranklV22YZS7NormalizedCells.d₂ z:ℝ)*orthogonalResidual (x i) (t:ℝ)))≤_ at B
  rw [Q.1,Q.2] at B
  unfold z at B
  rw [Om] at B
  push_cast at B
  exact B
#print axioms actual_original_s7_from_exact_mixed_replay
end FranklV22YZS7Complete
