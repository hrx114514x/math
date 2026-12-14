import Suite.FranklV22YZExteriorS5ActualOrientationIntegrated

namespace FranklV22YZExteriorS5ActualOrientationMix
open Finset Real Set FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorS5OriginalEntropyCurvature
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

theorem actual_pair_variance_budget_nonneg {n : ℕ}
    (p : A×A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) :
    0≤actualPairVarianceBudget (n:=n) p receipt hist d gate := by
  classical
  unfold actualPairVarianceBudget
  apply sum_nonneg
  intro h _
  have W := (originalReturnedLaw_normalized (n:=n) p p0 p1 receipt d).1
  let mass := ∑ r,gateHistoryWeight p receipt hist d (fun _=>true) r h
  let on := ∑ r,gateHistoryWeight p receipt hist d gate r h
  let u := 1-on/mass
  change 0≤mass*entropyWeight u
  have M0 : 0≤mass := by unfold mass; rw [actual_joint_gate_history_mass]; exact event_nonneg _ W _
  have N0 : 0≤on := by unfold on; rw [actual_joint_gate_history_mass]; exact event_nonneg _ W _
  have NM : on≤mass := by
    unfold on mass
    rw [actual_joint_gate_history_mass,actual_joint_gate_history_mass]
    exact event_mono _ W _ _ (fun z H=>⟨rfl,H.2⟩)
  rcases eq_or_lt_of_le M0 with Z | Z
  · simp [←Z]
  · have U0 : 0≤u := sub_nonneg.mpr ((div_le_iff₀ Z).2 (by simpa using NM))
    have U1 : u≤1 := sub_le_self _ (div_nonneg N0 M0)
    apply mul_nonneg M0
    unfold entropyWeight
    split
    · norm_num
    · exact mul_nonneg U0 (sub_nonneg.mpr U1)

private theorem orientation_distance_sets_disjoint {n : ℕ} (b : Fin n) :
    Disjoint (orientationPairs b 1) (orientationPairs b 2) := by
  rw [Finset.disjoint_left]
  intro z H K
  have L := (mem_filter.mp H).2.2
  have M := (mem_filter.mp K).2.2
  omega

/-- Exact original S5 coefficients for two returns integrated against
the retained physical entropy curvature; written with ρ on the right so
zero variance cells never require division. -/
theorem actual_two_return_S5_retained_dispersion
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (Symm : ∀ z,receipt z.swap=receipt z)
    (T : ∀ z,gate (receipt z)= !(om z.1 && om z.2))
    (d0 : R×(Fin 2→A×A)) (b : Fin 2) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let m := oneReturnEvent p (fun a=>om a=true)
    let B := siteGeomMean p receipt hist d gate om
    let V := (1-m)^2+2*B
    let ρ := actualPairVarianceBudget (n:=2) w receipt hist d gate
    0<B → 2*(B^2/V)^2 ≤ ρ*originalCurvatureGap w receipt hist d gate om d0 b := by
  dsimp only
  intro Pos
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let ρ := actualPairVarianceBudget (n:=2) w receipt hist d gate
  let D := actualPairDispersion (n:=2) w receipt hist d gate om
  have W0 : ∀ z,0≤w z := fun z=>mul_nonneg (p0 _) (p0 _)
  have W1 : ∑ z,w z=1 := FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1
  have C := actual_orientation_gap_ge_weighted_pairs w W0 W1 receipt hist d gate om T d0 b
  dsimp only at C
  have G :
      ((univ : Finset ((Fin 2→Fin 2)×(Fin 2→Fin 2))).filter fun o=>o.1 b=o.2 b ∧ o.1≠o.2) =
        orientationPairs b 1 := by
    ext z
    simpa using actual_two_equal_slot_offdiag b z
  rw [G] at C
  have E := actual_two_return_orientation_ordered_sum p p0 p1 receipt hist d gate om Symm T b Pos
  apply E.trans
  change (ρ/2)*(∑ o∈orientationPairs b 1,D o.1 o.2) ≤ _
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left C (actual_pair_variance_budget_nonneg w W0 W1 receipt hist d gate)

theorem actual_three_return_S5_retained_dispersion
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (Symm : ∀ z,receipt z.swap=receipt z)
    (T : ∀ z,gate (receipt z)= !(om z.1 && om z.2))
    (d0 : R×(Fin 3→A×A)) (b : Fin 3) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let m := oneReturnEvent p (fun a=>om a=true)
    let B := siteGeomMean p receipt hist d gate om
    let V := (1-m)^2+2*B
    let ρ := actualPairVarianceBudget (n:=3) w receipt hist d gate
    0<B → 8*(B^3/V^2)^2+4*(B^3/((1-m^2)*V))^2 ≤ ρ*originalCurvatureGap w receipt hist d gate om d0 b := by
  dsimp only
  intro Pos
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let ρ := actualPairVarianceBudget (n:=3) w receipt hist d gate
  let D := actualPairDispersion (n:=3) w receipt hist d gate om
  have W0 : ∀ z,0≤w z := fun z=>mul_nonneg (p0 _) (p0 _)
  have W1 : ∑ z,w z=1 := FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1
  have C := actual_orientation_gap_ge_weighted_pairs w W0 W1 receipt hist d gate om T d0 b
  dsimp only at C
  have G :
      ((univ : Finset ((Fin 3→Fin 2)×(Fin 3→Fin 2))).filter fun o=>o.1 b=o.2 b ∧ o.1≠o.2) =
        orientationPairs b 1 ∪ orientationPairs b 2 := by
    ext z
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    exact actual_three_equal_slot_offdiag b z
  rw [G,Finset.sum_union (orientation_distance_sets_disjoint b)] at C
  have E := actual_three_return_orientation_ordered_sum p p0 p1 receipt hist d gate om Symm T b Pos
  apply E.trans
  change (ρ/2)*((∑ o∈orientationPairs b 1,D o.1 o.2)+(∑ o∈orientationPairs b 2,D o.1 o.2)) ≤ _
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left C (actual_pair_variance_budget_nonneg w W0 W1 receipt hist d gate)

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_two_return_S5_retained_dispersion
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_three_return_S5_retained_dispersion
