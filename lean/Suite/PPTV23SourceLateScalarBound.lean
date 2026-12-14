import Suite.PPTV23UniformPathTime
import Suite.PPTV23UniformCoefficientRemainder
import Suite.PPTV23SourceLeadingGenerating
import Suite.PPTV23UniformizationFactors

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {n leaves : ℕ}
local notation "W" => sourceWalkVertex n leaves
local notation "I" => Fin (n+1)
local notation "B₀" => (sourceSiteReturnKernel (n:=n) (leaves:=leaves))
local notation "B₁" => (sourceRarePathKernel (n:=n) (leaves:=leaves))

theorem sourceRare_no_large (i j : W) (h : sourceWalkSiteNat i+1<sourceWalkSiteNat j) :
    B₁ i j=0 := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change i.val+1<j.val at h
      have a : ¬sourcePathAdjacent i j := by rintro (z|z) <;> omega
      have e : i≠j := fun eq => by subst j; omega
      simp [sourceRarePathKernel,a,e]
    | inr j => rfl
  | inr i =>
    cases j with
    | inl j => rfl
    | inr j =>
      have e : i≠j := fun eq => by subst j; omega
      simp [sourceRarePathKernel,e]

theorem source_late_scalar_bound (δ μ ν c t : ℝ)
    (d0 : 0≤δ) (d1 : δ≤1) (hm : 0≤μ) (hn : 0≤ν) (hc : 0<c) (ht : 0≤t)
    (hl : 0<leaves) (nn : 0<n) (eqC : c=2*δ+(leaves:ℝ)*μ) (cv : μ+ν≤c)
    (gap : (leaves:ℝ)*μ*t<(n:ℝ)) :
    let q : W→W→ℝ := sourceWalkRate δ μ ν
    let lam : ℝ := (leaves:ℝ)*μ
    let z : ℝ := t/(n:ℝ)
    totalContinuousMass q c t (.inl (0:I)) (.inl (Fin.last n)) ≤
      Real.exp (-(c*t)) *
        (δ^n*(t^n/(n.factorial:ℝ))*(1+lam*μ*z^2/(1-lam*z))^(n+1) +
          δ^(n+1)*Real.exp (t*(lam+2))) := by
  dsimp only
  let q : W→W→ℝ := sourceWalkRate δ μ ν
  let lam : ℝ := (leaves:ℝ)*μ
  let z : ℝ := t/(n:ℝ)
  let i : W := .inl (0:I)
  let j : W := .inl (Fin.last n)
  let C (p : ℕ) := pathCoefficient (B₀ μ) B₁ p n i j
  have np : 0<(n:ℝ) := by exact_mod_cast nn
  have B0 (x y : W) : 0≤B₀ μ x y := sourceSiteReturnKernel_nonneg μ hm hl x y
  have B1 (x y : W) : 0≤B₁ x y := sourceRarePathKernel_nonneg x y
  have row (x : W) : (∑ y,(B₀ μ x y+B₁ x y))≤lam+2 := by
    rw [Finset.sum_add_distrib,sourceSiteReturnKernel_rows,sourceRarePathKernel_rows]
  have q0 : ∀ u v,0≤q u v := sourceWalkRate_nonneg δ μ ν d0 hm hn
  have hu (u : W) : sourceExitRate q u≤c := by
    cases u with
    | inl u => exact (sourceWalk_main_exit_le δ μ ν d0 u).trans_eq eqC.symm
    | inr u => dsimp only [q]; rw [sourceWalk_leaf_exit]; exact cv
  have z0 : 0≤z := div_nonneg ht np.le
  have z1 : lam*z<1 := by
    change ((leaves:ℝ)*μ)*(t/(n:ℝ))<1
    rw [←mul_div_assoc]
    exact (div_lt_one np).2 gap
  obtain ⟨Fsm,Fbound⟩ := sourceLeadingGen_le μ z hm hl z0 z1 (Fin.last n)
  have dist : sourceWalkSiteNat i+n=sourceWalkSiteNat j := by simp [i,j,sourceWalkSiteNat,sourceWalkSite]
  have h0 (u v : W) (e : sourceWalkSiteNat u≠sourceWalkSiteNat v) : B₀ μ u v=0 :=
    sourceSiteReturnKernel_no_move μ u v (fun x => e (congrArg Fin.val x))
  have Ceq (s : ℕ) : z^s*C (n+s)=sourceLeadingGenTerm (leaves:=leaves) μ z (Fin.last n) s := by
    unfold sourceLeadingGenTerm C
    simp only [Fin.val_last,coefficientMatrix,Matrix.of_apply]
    rw [pathCoefficient_exact_leading_forward _ _ sourceWalkSiteNat h0 sourceRare_no_large _ _ _ _ dist]
  have C0 (p : ℕ) : 0≤C p := pathCoefficient_nonneg _ _ p n i j B0 B1
  let f (p : ℕ) := t^p/(p.factorial:ℝ)*C p
  have tilt s : f (s+n) ≤ (t^n/(n.factorial:ℝ))*sourceLeadingGenTerm (leaves:=leaves) μ z (Fin.last n) s := by
    unfold f
    rw [Nat.add_comm s n,←Ceq,pow_add]
    have fct : (n.factorial:ℝ)*(n:ℝ)^s≤((n+s).factorial:ℝ) := by exact_mod_cast factorial_tail_lower n s
    calc
      _ ≤ (t^n*t^s/((n.factorial:ℝ)*(n:ℝ)^s))*C (n+s) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) fct) (C0 _)
      _ = _ := by dsimp [z]; rw [div_pow]; ring
  have Ftail : Summable (fun s => f (s+n)) :=
    Summable.of_nonneg_of_le (fun s => mul_nonneg (by positivity) (C0 _)) tilt (Fsm.mul_left _)
  have fS : Summable f := (summable_nat_add_iff n).mp Ftail
  have fzero : (∑ p∈Finset.range n,f p)=0 := by
    apply Finset.sum_eq_zero
    intro p hh
    simp [f,C,pathCoefficient_zero_large _ _ p n i j (Finset.mem_range.mp hh)]
  have f_bound : (∑' p,f p)≤(t^n/(n.factorial:ℝ))*(1+lam*μ*z^2/(1-lam*z))^(n+1) := by
    rw [←fS.sum_add_tsum_nat_add n,fzero,zero_add]
    calc
      _ ≤ ∑' s,(t^n/(n.factorial:ℝ))*sourceLeadingGenTerm (leaves:=leaves) μ z (Fin.last n) s :=
        Ftail.tsum_le_tsum tilt (Fsm.mul_left _)
      _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left Fbound (by positivity)
  let E (p : ℕ) := (t*(lam+2))^p/(p.factorial:ℝ)
  have Es : Summable E := NormedSpace.expSeries_div_summable ℝ _
  have Et : (∑' p,E p)=Real.exp (t*(lam+2)) := (real_exp_series _).symm
  have pbound (p : ℕ) :
      poissonWeight (c*t) p*pathMass (totalUniformizedRate q c) p i j ≤
        Real.exp (-(c*t))*(δ^n*f p+δ^(n+1)*E p) := by
    rw [source_poisson_unnormalized_term δ μ ν c t hc eqC]
    have pq := pathCoefficient_remainder_bound (B₀ μ) B₁ sourceWalkSiteNat
      (fun x y h => h0 x y (ne_of_lt h)) sourceRare_no_large B0 B1
      (lam+2) (by positivity) row δ d0 d1 p n i j dist
    have a := mul_le_mul_of_nonneg_left pq (show 0≤t^p/(p.factorial:ℝ) by positivity)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    convert a using 1
    unfold f E C
    rw [mul_pow]
    ring
  unfold totalContinuousMass
  have left := totalContinuousMass_summable q c t hc ht q0 hu i j
  have right := ((fS.mul_left (δ^n)).add (Es.mul_left (δ^(n+1)))).mul_left (Real.exp (-(c*t)))
  calc
    _ ≤ ∑' p,Real.exp (-(c*t))*(δ^n*f p+δ^(n+1)*E p) := left.tsum_le_tsum pbound right
    _ = Real.exp (-(c*t))*(δ^n*(∑' p,f p)+δ^(n+1)*Real.exp (t*(lam+2))) := by
      rw [tsum_mul_left,(fS.mul_left _).tsum_add (Es.mul_left _),tsum_mul_left,tsum_mul_left,Et]
    _ ≤ _ := by
      have e := mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left f_bound (pow_nonneg d0 n)) (δ^(n+1)*Real.exp (t*(lam+2))))
        (Real.exp_nonneg (-(c*t)))
      convert e using 1
      dsimp [lam,z]
      ring

#print axioms source_late_scalar_bound
end
end LeanSuite.PPTSlot
