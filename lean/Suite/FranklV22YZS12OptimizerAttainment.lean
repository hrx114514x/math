import Suite.FranklV22ShiftActualMinorant
import Suite.FranklV22YZS12GateOptimizer
namespace FranklV22YZS12GateOptimizer
open Set Finset Real

theorem source_threshold_finite_sites {I : Type*} [Fintype I] (w x f : I→ℝ) (u : ℝ)
    (hu : u∈Icc (0:ℝ) 1) :
    ∃ v : ℝ, ((∃ i,v=x i) ∨ v=1) ∧
      (∀ i,u≤x i ↔ v≤x i) ∧ thresholdScore w x f u=thresholdScore w x f v := by
  classical
  let C : Finset ℝ := (univ.filter fun i=>u≤x i).image x
  obtain ⟨v,hv,hcell⟩ : ∃ v : ℝ, ((∃ i,v=x i) ∨ v=1) ∧ ∀ i,u≤x i ↔ v≤x i := by
    by_cases hn : C.Nonempty
    · let v := C.min' hn
      have hv : v∈C := C.min'_mem _
      obtain ⟨j,hj,hjv⟩ := mem_image.mp hv
      have hJ := (mem_filter.mp hj).2
      refine ⟨x j,Or.inl ⟨j,rfl⟩,fun i=>⟨?_,fun h=>hJ.trans h⟩⟩
      intro h
      rw [hjv]
      exact C.min'_le _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,h⟩,rfl⟩)
    · refine ⟨1,Or.inr rfl,fun i=>⟨?_,?_⟩⟩
      · intro h
        exact (hn ⟨_,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,h⟩,rfl⟩⟩).elim
      · exact fun h =>hu.2.trans h
  refine ⟨v,hv,hcell,?_⟩
  have A : univ.filter (fun i=>u≤x i)=univ.filter (fun i=>v≤x i) := by
    ext i
    simp [hcell i]
  have H (i : I) : x i<u ↔ x i<v := by simpa only [not_le] using not_congr (hcell i)
  have B : univ.filter (fun i=>x i<u)=univ.filter (fun i=>x i<v) := by
    ext i
    simp [H i]
  unfold thresholdScore
  rw [A,B]
#print axioms source_threshold_finite_sites

open Real Set Finset FranklV22ShiftEntropyConcave FranklV22ShiftActualMinorant FranklV22ShiftKernelJensen
noncomputable def actualCalibFeature (t x : ℝ) : ℝ := sqrt (h (x^2+(displacement t x)^2))

private theorem calib_lt_one (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) (1/sqrt 2)) : t<1 := by
  have r0 : 0<sqrt (2:ℝ) := sqrt_pos.2 (by norm_num)
  have r1 : 1<sqrt (2:ℝ) := by
    by_contra! H
    have T := pow_le_pow_left₀ r0.le H 2
    norm_num at T
  exact ht.2.trans_lt ((div_lt_iff₀ r0).2 (by linarith only [r1]))

private theorem calib_cont (x : ℝ) : ContinuousOn (fun t=>actualCalibFeature t x) (Set.Icc (1/2:ℝ) (1/sqrt 2)) := by
  let S := Set.Icc (1/2:ℝ) (1/sqrt 2)
  have hEq : kfun 0=h := by funext q; simp [kfun]
  have hCont : Continuous h := by simpa only [hEq] using FranklV22ShiftKernelTail.K_continuous 0
  have θC : ContinuousOn (fun t:ℝ=>(1/2-t^2)/(1-t)^2) S := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    exact pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt (calib_lt_one _ ht)))
  have rC : ContinuousOn (fun t:ℝ=>sqrt ((1/2-t^2)/(1-t)^2)) S := continuous_sqrt.comp_continuousOn θC
  have P : ContinuousOn (fun t:ℝ=>sqrt ((1/2-t^2)/(1-t)^2)*(1-t)/t*x) S := by
    apply ContinuousOn.mul _ (by fun_prop)
    apply ContinuousOn.div (rC.mul (by fun_prop)) (by fun_prop)
    intro t (ht : t∈Set.Icc (1/2:ℝ) (1/sqrt 2))
    exact (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) ht.1).ne'
  have Q : ContinuousOn (fun t:ℝ=>sqrt ((1/2-t^2)/(1-t)^2)*(1-x)) S :=
    rC.mul (by fun_prop)
  have V : ContinuousOn (fun t:ℝ=>displacement t x) S := by
    unfold displacement
    exact continuous_min.comp_continuousOn (P.prodMk Q)
  exact continuous_sqrt.comp_continuousOn (hCont.comp_continuousOn
    ((continuousOn_const (c:=x^2)).add (V.pow 2)))

theorem thresholdScore_continuous_calib {I : Type*} [Fintype I] (w x : I→ℝ) (u : ℝ) :
    ContinuousOn (fun t=>thresholdScore w x (fun i=>actualCalibFeature t (x i)) u)
      (Set.Icc (1/2:ℝ) (1/sqrt 2)) := by
  unfold thresholdScore
  refine ContinuousOn.add ((continuousOn_finset_sum _ ?_).pow 2)
    (((continuousOn_finset_sum _ ?_).pow 2).div_const _)
  all_goals
    intro i _
    exact continuousOn_const.mul (calib_cont (x i))
#print axioms thresholdScore_continuous_calib

theorem sourceMenu_compact {I : Type*} [Fintype I] (w x : I→ℝ)
    (hx : ∀ i,x i∈Set.Icc (0:ℝ) 1) : IsCompact (sourceMenu w x) := by
  classical
  let U : Finset ℝ := insert 1 (univ.image x)
  let A (u : ℝ) := {thresholdScore w x (fun i=>gateFeature none (x i)) u} ∪
    (fun t=>thresholdScore w x (fun i=>actualCalibFeature t (x i)) u) '' Set.Icc (1/2:ℝ) (1/sqrt 2)
  have E : sourceMenu w x=⋃ u : {u : ℝ // u∈U}, A u.1 := by
    ext z
    constructor
    · rintro ⟨⟨d,u⟩,rfl⟩
      obtain ⟨v,hv,_,Q⟩ := source_threshold_finite_sites w x (fun i=>gateFeature d (x i)) u.1 u.2
      have T : v∈U := by
        rcases hv with ⟨i,rfl⟩|rfl
        · exact mem_insert_of_mem (mem_image_of_mem x (mem_univ i))
        · exact mem_insert_self _ _
      change thresholdScore w x (fun i=>gateFeature d (x i)) u.1 ∈ _
      rw [Q]
      apply mem_iUnion.mpr
      refine ⟨⟨v,T⟩,?_⟩
      cases d with
      | none => exact Or.inl rfl
      | some t => exact Or.inr ⟨t.1,t.2,rfl⟩
    · intro H
      obtain ⟨u,hu⟩ := mem_iUnion.mp H
      have uk : u.1∈Set.Icc (0:ℝ) 1 := by
        rcases mem_insert.mp u.2 with H|H
        · rw [H]
          norm_num
        · obtain ⟨i,_,Q⟩ := mem_image.mp H
          exact Q ▸ hx i
      rcases hu with H|⟨t,ht,rfl⟩
      · exact ⟨(none,⟨u.1,uk⟩),H.symm⟩
      · exact ⟨(some ⟨t,ht⟩,⟨u.1,uk⟩),rfl⟩
  rw [E]
  exact isCompact_iUnion (fun u=>isCompact_singleton.union
    (isCompact_Icc.image_of_continuousOn (thresholdScore_continuous_calib w x u.1)))

theorem sourceOptimizer_attains {I : Type*} [Fintype I] (w x : I→ℝ)
    (hx : ∀ i,x i∈Set.Icc (0:ℝ) 1) :
    ∃ d : Choice,∃ u∈Set.Icc (0:ℝ) 1,
      sourceOptimizer w x=thresholdScore w x (fun i=>gateFeature d (x i)) u := by
  have non : (sourceMenu w x).Nonempty := ⟨_,⟨(none,⟨0,by norm_num⟩),rfl⟩⟩
  obtain ⟨⟨d,u⟩,E⟩ := (sourceMenu_compact w x hx).sSup_mem non
  exact ⟨d,u.1,u.2,E.symm⟩
#print axioms sourceOptimizer_attains
end FranklV22YZS12GateOptimizer
