import Suite.PPTV23SourceLeafOffDiagonal

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {n leaves : ℕ}
local notation "W" => sourceWalkVertex n leaves
local notation "I" => Fin (n+1)

theorem poisson_thinned_HasSum (c h : ℝ) :
    HasSum (fun s : ℕ => poissonWeight c s * h^s) (Real.exp (c*(h-1))) := by
  have e := (NormedSpace.expSeries_div_summable ℝ (c*h)).hasSum.mul_left (Real.exp (-c))
  rw [←real_exp_series,← Real.exp_add] at e
  convert e using 1
  · funext s
    unfold poissonWeight
    rw [mul_pow]
    ring
  · congr 1
    ring

theorem source_leaf_self_scalar_ratio (K : ℕ) (δ μ ν c b : ℝ)
    (hd : 0≤δ) (hm : 0≤μ) (hn : Real.log (b+1)<ν) (b0 : 0≤b) (hc : 0<c)
    (hu : ∀ i : W,sourceExitRate (sourceWalkRate δ μ ν) i≤c)
    (i : I×Fin leaves) :
    let q : W→W→ℝ := sourceWalkRate δ μ ν
    b*unmarkedContinuousMass (sourceUnmarkedRate K q c) c 1 (.inr i) (.inr i) <
      resetContinuousMass q sourceWalkIsReset c 1 (.inr i) (.inr i) := by
  dsimp only
  let v : W := .inr i
  let q : W→W→ℝ := sourceWalkRate δ μ ν
  let a := cleanUniformizedRate q sourceWalkIsReset c
  let r := resetUniformizedRate q sourceWalkIsReset c
  let ini := 1-(μ+ν)/c
  let tot := 1-μ/c
  have vn : 0≤ν := (Real.log_nonneg (by linarith)).trans hn.le
  have qp := sourceWalkRate_nonneg (n:=n) (leaves:=leaves) δ μ ν hd hm vn
  have ap (i j : W) : 0≤a i j := by
    unfold a cleanUniformizedRate
    apply add_nonneg <;> split <;> first | exact le_rfl | exact div_nonneg (qp i j) hc.le |
      exact sub_nonneg.mpr ((div_le_one hc).mpr (hu i))
  have rp (i j : W) : 0≤r i j := by unfold r resetUniformizedRate; split <;> first | exact le_rfl | exact div_nonneg (qp i j) hc.le
  have aii : a v v=ini := by simp [a,v,q,ini,sourceWalkRate,sourceWalkIsReset,cleanUniformizedRate,sourceWalk_leaf_exit]
  have rii : r v v=ν/c := by simp [r,v,q,sourceWalkRate,sourceWalkIsReset,resetUniformizedRate]
  have aplus : a v v+r v v=tot := by rw [aii,rii]; dsimp [ini,tot]; rw [add_div]; ring
  have tin : 0≤tot := aplus ▸ add_nonneg (ap v v) (rp v v)
  have az (u : W) (h : u≠v) : a u v=0 := by
    cases u with
    | inl u => simp [a,v,cleanUniformizedRate,sourceWalkIsReset]
    | inr u =>
      have e : u≠i := fun e => h (congrArg Sum.inr e)
      simp [a,v,cleanUniformizedRate,sourceWalkIsReset,e]
  have az' (u : W) : sourceUnmarkedRate K q c u v=a u v := by
    cases u <;> rfl
  have pm (S : W→W→ℝ) (r' : ∀ u,S u v=a u v) (s : ℕ) : pathMass S s v v=ini^s := by
    induction s with
    | zero => simp [pathMass]
    | succ s ih =>
      rw [pathMass,Finset.sum_eq_single v,r' v,aii,ih,pow_succ']
      · intro u _ ne
        simp [r' u,az u ne]
      · simp
  have rb (s : ℕ) : tot^s-ini^s≤resetPathMass a r s v v := by
    induction s with
    | zero => simp [resetPathMass]
    | succ s ih =>
      have bound := Finset.single_le_sum
        (f := fun z => (a z v+r z v)*resetPathMass a r s v z+r z v*pathMass a s v z)
        (fun z _ => add_nonneg
          (mul_nonneg (add_nonneg (ap z v) (rp z v)) (resetPathMass_nonneg a r ap rp s v z).2)
          (mul_nonneg (rp z v) (resetPathMass_nonneg a r ap rp s v z).1)) (Finset.mem_univ v)
      dsimp only at bound
      rw [pm a (fun _ => rfl) s,aplus,rii] at bound
      rw [resetPathMass]
      apply le_trans _ bound
      have w := mul_le_mul_of_nonneg_left ih tin
      rw [pow_succ',pow_succ']
      have et : tot=ini+ν/c := by dsimp [tot,ini]; rw [add_div]; ring
      calc
        _ = tot*(tot^s-ini^s)+(ν/c)*ini^s := by rw [et]; ring
        _ ≤ _ := add_le_add_right w _
  have F := poisson_thinned_HasSum c ini
  have E := poisson_thinned_HasSum c tot
  have ea : c*(ini-1)=-(μ+ν) := by dsimp [ini]; field_simp
  have eb : c*(tot-1)=-μ := by dsimp [tot]; field_simp; ring
  rw [ea] at F
  rw [eb] at E
  have S : unmarkedContinuousMass (sourceUnmarkedRate K q c) c 1 v v=Real.exp (-(μ+ν)) := by
    unfold unmarkedContinuousMass
    simp_rw [pm _ az',mul_one]
    exact F.tsum_eq
  have T : Real.exp (-μ)-Real.exp (-(μ+ν))≤resetContinuousMass q sourceWalkIsReset c 1 v v := by
    have H := E.sub F
    rw [←H.tsum_eq]
    apply H.summable.tsum_le_tsum _ (resetContinuousMass_summable q sourceWalkIsReset c 1 hc (by norm_num) qp hu v v)
    intro s
    simp only [Pi.sub_apply,mul_one,←mul_sub]
    exact mul_le_mul_of_nonneg_left (rb s) (poissonWeight_nonneg _ hc.le _)
  have exp : b+1<Real.exp ν := by
    rw [←Real.exp_log (show 0<b+1 by linarith)]
    exact Real.exp_lt_exp.mpr hn
  have e : Real.exp ν*Real.exp (-(μ+ν))=Real.exp (-μ) := by rw [←Real.exp_add]; congr 1; ring
  have bb := mul_lt_mul_of_pos_right exp (Real.exp_pos (-(μ+ν)))
  rw [e] at bb
  change b*unmarkedContinuousMass (sourceUnmarkedRate K q c) c 1 v v < _
  rw [S]
  linarith

#print axioms source_leaf_self_scalar_ratio
end
end LeanSuite.PPTSlot
