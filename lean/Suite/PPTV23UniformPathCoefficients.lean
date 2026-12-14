import Suite.PPTV23UniformCleanMain

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Number-weighted scalar walk coefficient with exactly k rare steps
among p uniformized transitions. -/
def pathCoefficient (B₀ B₁ : I→I→ℝ) : ℕ→ℕ→I→I→ℝ
  | 0,k,i,j => if k=0 ∧ i=j then 1 else 0
  | p+1,0,i,j => ∑ u,B₀ u j*pathCoefficient B₀ B₁ p 0 i u
  | p+1,k+1,i,j => (∑ u,B₀ u j*pathCoefficient B₀ B₁ p (k+1) i u)+
      ∑ u,B₁ u j*pathCoefficient B₀ B₁ p k i u

theorem pathCoefficient_zero_large (B₀ B₁ : I→I→ℝ) (p k : ℕ) (i j : I) (h : p<k) :
    pathCoefficient B₀ B₁ p k i j=0 := by
  induction p generalizing k j with
  | zero =>
    have q : k≠0 := by omega
    simp [pathCoefficient,q]
  | succ p ih =>
    cases k with
    | zero => omega
    | succ k =>
      have a : p<k := by omega
      have b : p<k+1 := by omega
      simp [pathCoefficient,ih k _ a,ih (k+1) _ b]

theorem pathCoefficient_nonneg (B₀ B₁ : I→I→ℝ) (p k : ℕ) (i j : I)
    (b₀ : ∀ i j,0≤B₀ i j) (b₁ : ∀ i j,0≤B₁ i j) : 0≤pathCoefficient B₀ B₁ p k i j := by
  induction p generalizing k j with
  | zero => unfold pathCoefficient; split <;> norm_num
  | succ p ih =>
    cases k with
    | zero => exact Finset.sum_nonneg (fun u _ => mul_nonneg (b₀ u j) (ih 0 u))
    | succ k =>
      exact add_nonneg
        (Finset.sum_nonneg (fun u _ => mul_nonneg (b₀ u j) (ih (k+1) u)))
        (Finset.sum_nonneg (fun u _ => mul_nonneg (b₁ u j) (ih k u)))

theorem pathCoefficient_large_distance_zero (B₀ B₁ : I→I→ℝ) (site : I→ℕ)
    (h₀ : ∀ i j,site i<site j → B₀ i j=0)
    (h₁ : ∀ i j,site i+1<site j → B₁ i j=0)
    (p k : ℕ) (i j : I) (dist : site i+k<site j) :
    pathCoefficient B₀ B₁ p k i j=0 := by
  induction p generalizing k j with
  | zero =>
    have ne : i≠j := fun e => by subst j; omega
    simp [pathCoefficient,ne]
  | succ p ih =>
    have stop (kk : ℕ) (h : site i+kk<site j) :
        (∑ u,B₀ u j*pathCoefficient B₀ B₁ p kk i u)=0 := by
      apply Finset.sum_eq_zero
      intro u _
      by_cases e : site u<site j
      · simp [h₀ u j e]
      · simp [ih kk u (by omega)]
    cases k with
    | zero => exact stop 0 dist
    | succ k =>
      rw [pathCoefficient,stop (k+1) dist,zero_add]
      apply Finset.sum_eq_zero
      intro u _
      by_cases e : site u+1<site j
      · simp [h₁ u j e]
      · simp [ih k u (by omega)]

theorem pathCoefficient_exact_sum (B₀ B₁ : I→I→ℝ) (δ : ℝ)
    (p : ℕ) (i j : I) :
    pathMass (fun i j => B₀ i j+δ*B₁ i j) p i j =
      ∑ k∈Finset.range (p+1),δ^k*pathCoefficient B₀ B₁ p k i j := by
  induction p generalizing j with
  | zero => by_cases h : i=j <;> simp [pathMass,pathCoefficient,h]
  | succ p ih =>
    let v (k : ℕ) := ∑ u,B₀ u j*pathCoefficient B₀ B₁ p k i u
    let r (k : ℕ) := ∑ u,B₁ u j*pathCoefficient B₀ B₁ p k i u
    have v_end : v (p+1)=0 := by
      simp [v,pathCoefficient_zero_large B₀ B₁ p (p+1) i _ (by omega)]
    have splitL : pathMass (fun i j => B₀ i j+δ*B₁ i j) (p+1) i j =
        ∑ k∈Finset.range (p+1),(δ^k*v k + δ^(k+1)*r k) := by
      rw [pathMass]
      simp_rw [ih,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      simp only [v,r,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      rw [pow_succ]
      ring
    rw [splitL,Finset.sum_add_distrib]
    have splitR : (∑ k∈Finset.range (p+1+1),δ^k*pathCoefficient B₀ B₁ (p+1) k i j)=
        (∑ k∈Finset.range (p+1+1),δ^k*v k)+∑ k∈Finset.range (p+1),δ^(k+1)*r k := by
      rw [Finset.sum_range_succ']
      conv_rhs => rw [Finset.sum_range_succ']
      change (∑ k∈Finset.range (p+1),δ^(k+1)*(v (k+1)+r k))+δ^0*v 0 =
        ((∑ k∈Finset.range (p+1),δ^(k+1)*v (k+1))+δ^0*v 0)+∑ k∈Finset.range (p+1),δ^(k+1)*r k
      simp only [mul_add,Finset.sum_add_distrib]
      abel
    have hve : (∑ k∈Finset.range (p+1+1),δ^k*v k) =
        ∑ k∈Finset.range (p+1),δ^k*v k := by
      rw [Finset.sum_range_succ,v_end,mul_zero,add_zero]
    rw [splitR,hve]


#print axioms pathCoefficient_large_distance_zero
#print axioms pathCoefficient_exact_sum
end
end LeanSuite.PPTSlot
