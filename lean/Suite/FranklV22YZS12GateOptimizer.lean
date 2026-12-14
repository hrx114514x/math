import Suite.FranklV22YZSecondPhysicalDual
namespace FranklV22YZS12GateOptimizer
open Real Set Finset FranklV22YZActualSecondPlane FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
open scoped BigOperators
abbrev Choice := Option {q : ℝ // q∈Set.Icc (1/2:ℝ) (1/sqrt 2)}
noncomputable def displacement (t : ℝ) (x : ℝ) :=
  let theta := (1/2-t^2)/(1-t)^2
  min (sqrt theta*(1-t)/t*x) (sqrt theta*(1-x))
noncomputable def gateFeature (dt : Choice) (x : ℝ) :=
  match dt with
  | none => g x
  | some t => sqrt (h (x^2+(displacement t.1 x)^2))

theorem displacement_bounds (t x : ℝ) (ht : t∈Set.Icc (1/2:ℝ) (1/sqrt 2)) (hx : x∈Icc (0:ℝ) 1) :
    0≤displacement t x ∧ displacement t x≤1-x := by
  have r0 : 0<sqrt (2:ℝ) := sqrt_pos.2 (by norm_num)
  have r2 := sq_sqrt (by norm_num : (0:ℝ)≤2)
  have r1 : 1<sqrt (2:ℝ) := by
    by_contra! H
    have T := pow_le_pow_left₀ r0.le H 2
    norm_num at T
  have t0 : 0<t := lt_of_lt_of_le (by norm_num) ht.1
  have t1 : t<1 := ht.2.trans_lt ((div_lt_iff₀ r0).2 (by linarith only [r1]))
  let θ := (1/2-t^2)/(1-t)^2
  have den : 0<(1-t)^2 := sq_pos_of_pos (sub_pos.mpr t1)
  have θ1 : θ≤1 := by
    apply (div_le_iff₀ den).2
    nlinarith only [sq_nonneg (t-1/2)]
  have L : sqrt θ≤1 := (sqrt_le_iff.mpr ⟨by norm_num,by simpa only [one_pow] using θ1⟩)
  unfold displacement
  change 0≤min (sqrt θ*(1-t)/t*x) (sqrt θ*(1-x)) ∧ min (sqrt θ*(1-t)/t*x) (sqrt θ*(1-x))≤1-x
  exact ⟨le_min (mul_nonneg (div_nonneg (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr t1.le)) t0.le) hx.1)
      (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr hx.2)),
    (min_le_right _ _).trans (mul_le_of_le_one_left (sub_nonneg.mpr hx.2) L)⟩

theorem gateFeature_square_cap (d : Choice) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    (gateFeature d x)^2≤1 := by
  have X : x^2∈Icc (0:ℝ) 1 := by rw [pow_two]; exact ⟨mul_nonneg hx.1 hx.1,mul_le_one₀ hx.2 hx.1 hx.2⟩
  have cap (z : ℝ) (hz : z∈Icc (0:ℝ) 1) : (sqrt (h z))^2≤1 := by
    rw [FranklV22ShiftLateScalar.h_eq_bin,sq_sqrt (binEntropy_nonneg hz.1 hz.2)]
    have T := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    exact binEntropy_le_log_two.trans (by linarith only [T])
  cases d with
  | none => exact cap _ X
  | some t =>
    have V := displacement_bounds t.1 x t.2 hx
    have W := pow_le_pow_left₀ V.1 V.2 2
    exact cap _ ⟨by positivity, by nlinarith only [W,mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]⟩

variable {I : Type*} [Fintype I]
noncomputable def thresholdScore (w x f : I→ℝ) (u : ℝ) :=
    (∑ i∈univ.filter (fun i=>u≤x i),w i*f i)^2+
    (∑ i∈univ.filter (fun i=>x i<u),w i*f i)^2/(1-∑ i∈univ.filter (fun i=>u≤x i),w i*x i)
noncomputable def sourceMenu (w x : I→ℝ) : Set ℝ :=
  Set.range (fun k : Choice × {u : ℝ // u∈Set.Icc 0 1} =>
    thresholdScore w x (fun i=>gateFeature k.1 (x i)) k.2.1)
noncomputable def sourceOptimizer (w x : I→ℝ) : ℝ := sSup (sourceMenu w x)

theorem sourceMenu_bdd (w x : I→ℝ) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) : BddAbove (sourceMenu w x) := by
  refine ⟨1,?_⟩
  rintro z ⟨⟨d,u⟩,rfl⟩
  have H := FranklV22YZGateEnergy.threshold_gate_le_two_entropy w x
    (fun i=>gateFeature d (x i)) (fun _=>1/2) u hw hW (fun i=>(hx i).2)
    (fun i=>by simpa using gateFeature_square_cap d (x i) (hx i))
  change thresholdScore w x _ _ ≤ 2*(∑ i,w i*(1/2)) at H
  rw [←sum_mul,hW] at H
  norm_num at H
  exact H

theorem optimizer_independent_source_threshold (w x : I→ℝ) (u : ℝ)
    (hu : u∈Icc (0:ℝ) 1) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    (gAbove w x u)^2+(gBelow w x u)^2/(1-aAbove w x u)≤sourceOptimizer w x := by
  have B := le_csSup (sourceMenu_bdd w x hw hW hx)
    (show thresholdScore w x (fun i=>gateFeature none (x i)) u∈sourceMenu w x from ⟨(none,⟨u,hu⟩),rfl⟩)
  unfold thresholdScore at B
  simp only [gateFeature] at B
  have E₁ : (∑ i∈univ.filter (fun i=>u≤x i),w i*g (x i))=gAbove w x u := by
    unfold gAbove WAvg
    rw [sum_filter]
    simp_rw [mul_ite,mul_zero]
  have E₂ : (∑ i∈univ.filter (fun i=>x i<u),w i*g (x i))=gBelow w x u := by
    unfold gBelow WAvg
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases U : u≤x i
    · simp [U,not_lt.mpr U]
    · simp [U,lt_of_not_ge U]
  have E₃ : (∑ i∈univ.filter (fun i=>u≤x i),w i*x i)=aAbove w x u := by
    unfold aAbove WAvg
    rw [sum_filter]
    simp_rw [mul_ite,mul_zero]
  rw [E₁,E₂,E₃] at B
  exact B
#print axioms optimizer_independent_source_threshold

theorem optimizer_independent_all_thresholds (w x : I→ℝ) (u : ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    (gAbove w x u)^2+(gBelow w x u)^2/(1-aAbove w x u)≤sourceOptimizer w x := by
  by_cases X : u<0
  · have H₁ (i : I) : u≤x i := X.le.trans (hx i).1
    have H₀ (i : I) : 0≤x i := (hx i).1
    have T := optimizer_independent_source_threshold w x 0 ⟨by norm_num,by norm_num⟩ hw hW hx
    simpa only [gAbove,gBelow,aAbove,WAvg,H₀,H₁,if_true] using T
  · by_cases Y : u≤1
    · exact optimizer_independent_source_threshold w x u ⟨le_of_not_gt X,Y⟩ hw hW hx
    · have H₁ (i : I) : ¬ u≤x i := by linarith only [lt_of_not_ge Y,(hx i).2]
      have Q : gAbove w x u=0 := by simp [gAbove,WAvg,H₁]
      have R : aAbove w x u=0 := by simp [aAbove,WAvg,H₁]
      have S : gBelow w x u=gBelow w x 1 := by
        unfold gBelow WAvg
        apply sum_congr rfl
        intro i _
        by_cases T : 1≤x i
        · have F := le_antisymm (hx i).2 T
          simp [F,H₁ i,g,h]
        · simp [T,H₁ i]
      rw [Q,R,S]
      simp only [zero_pow (by decide : (2:ℕ)≠0),sub_zero,div_one,zero_add]
      have T := optimizer_independent_source_threshold w x 1 ⟨by norm_num,by norm_num⟩ hw hW hx
      have A := hold_gate_denominator w x 1 hw hW hx
      have A0 : 0≤aAbove w x 1 := by
        unfold aAbove WAvg
        apply sum_nonneg
        intro i _
        apply mul_nonneg (hw i)
        dsimp only
        split_ifs <;> simp [(hx i).1]
      have P : (gBelow w x 1)^2 ≤ (gBelow w x 1)^2/(1-aAbove w x 1) := by
        rcases eq_or_lt_of_le A.1 with H|H
        · simp [A.2 H]
        · exact (le_div_iff₀ (sub_pos.mpr H)).2
            (mul_le_of_le_one_right (sq_nonneg _) (by linarith only [A0]))
      exact P.trans ((le_add_of_nonneg_left (sq_nonneg (gAbove w x 1))).trans T)
#print axioms optimizer_independent_all_thresholds
end FranklV22YZS12GateOptimizer
