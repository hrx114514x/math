import Suite.FranklV22YZEarlyOrientationCoarse

namespace FranklV22YZEarlyOrientationActualPair
open Real Set FranklV22YZEarlyOrientationVariational FranklV22YZEarlyOrientationCoarse
open FranklV22YZEarlyCountCurvature (KL)
open scoped BigOperators
private theorem flatten_pair {I J : Type*} [Fintype I] [Fintype J]
    (w : I→ℝ) (v : J→ℝ) (cell : J→I→I→ℝ)
    (hprod : ∀ i k,∑ j,v j*cell j i k=w i*w k) (F : I→I→ℝ) :
    (∑ j,v j*(∑ k,∑ i,cell j i k*F i k)) =
      ∑ k,w k*(∑ i,w i*F i k) := by
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_mul,hprod]
  ring

private theorem capPair {a b : ℝ} (ha : a∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) :
    a*b∈Icc (0:ℝ) 1 ∧ 0≤(1-a)*(1-b) ∧ (1-a)*(1-b)≤1-a*b := by
  refine ⟨⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩,
    mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2),?_⟩
  nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr hb.2),mul_nonneg hb.1 (sub_nonneg.mpr ha.2)]

theorem actual_original_orientation_pair_variance
    {I J : Type*} [Fintype I] [Fintype J]
    (τ ρ d b m A M : ℝ) (w x : I→ℝ) (v : J→ℝ) (cell : J→I→I→ℝ)
    (hτ : τ∈Ioc (0:ℝ) (1/2)) (hb : b∈Ioc (0:ℝ) 1)
    (hd : 0≤d) (hm0 : 0<m) (hA : 0≤A) (hM : 0≤M)
    (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1) (hx : ∀ i,x i∈Icc 0 1)
    (hm : ∑ i,w i*x i=m) (hrho : ρ=(1-m)/(1+m))
    (hv : ∀ j,0≤v j) (hcell : ∀ j i k,0≤cell j i k)
    (hcell1 : ∀ j,∑ k,∑ i,cell j i k=1)
    (hprod : ∀ i k,∑ j,v j*cell j i k=w i*w k)
    (prem : 0<M-A*(2*quadraticCoef τ d b+linearCoef τ ρ d b+d*ρ/m)/2) :
    let p (i k : I) := x i*x k
    let b0 (i k : I) := (1-x i)*(1-x k)
    let s (i k : I) := b0 i k-ρ*(1-p i k)
    let ph (j : J) := ∑ k,∑ i,cell j i k*p i k
    let bh (j : J) := ∑ k,∑ i,cell j i k*b0 i k
    let th (j : J) := bh j/(1-ph j)
    let rem := M-A*(2*quadraticCoef τ d b+linearCoef τ ρ d b+d*ρ/m)/2
    let u2 := ∑ i,w i*(x i)^2
    A*(∑ k,w k*(∑ i,w i*orientationPolyPay τ ρ d b (p i k) (s i k)))-
      (((A*d)^2/(8*rem))*((u2-m^2)^2/m^2))
      ≤ A*(∑ j,v j*((1-ph j)*KL (th j) ρ))+
        M*(∑ j,v j*(∑ k,∑ i,cell j i k*KL (p i k) (ph j))) := by
  dsimp only
  let P (z : I×I) := x z.2*x z.1
  let B (z : I×I) := (1-x z.2)*(1-x z.1)
  let S (z : I×I) := B z-ρ*(1-P z)
  let W (j : J) (z : I×I) := cell j z.2 z.1
  let ph (j : J) := ∑ z,W j z*P z
  let bh (j : J) := ∑ z,W j z*B z
  let th (j : J) := bh j/(1-ph j)
  let sh (j : J) := (1-ph j)*(th j-ρ)
  let Z (z : I×I) := S z+(ρ/m)*P z
  let Zh (j : J) := sh j+(ρ/m)*ph j
  let Zd (j : J) (z : I×I) := Z z-Zh j
  let center := 1-ρ-m
  let rem := M-A*(2*quadraticCoef τ d b+linearCoef τ ρ d b+d*ρ/m)/2
  let c4 := (A*d)^2/(8*rem)
  let g := ∑ j,v j*∑ z,W j z*KL (P z) (ph j)
  have WI (j : J) : ∑ z,W j z=1 := by simpa [W,Fintype.sum_prod_type] using hcell1 j
  have W0 (j : J) (z : I×I) : 0≤W j z := hcell j z.2 z.1
  have PI (z : I×I) : P z∈Icc (0:ℝ) 1 := (capPair (hx z.2) (hx z.1)).1
  have BI (z : I×I) : 0≤B z ∧ B z≤1-P z := (capPair (hx z.2) (hx z.1)).2
  have phI (j : J) : ph j∈Icc (0:ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg fun z _=>mul_nonneg (W0 j z) (PI z).1
    · calc
        ph j ≤ ∑ z,W j z*1 :=
          Finset.sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (PI z).2 (W0 j z)
        _ = 1 := by simp [WI]
  have bhI (j : J) : 0≤bh j ∧ bh j≤1-ph j := by
    constructor
    · exact Finset.sum_nonneg fun z _=>mul_nonneg (W0 j z) (BI z).1
    · calc
        bh j ≤ ∑ z,W j z*(1-P z) :=
          Finset.sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (BI z).2 (W0 j z)
        _ = 1-ph j := by simp [mul_sub,Finset.sum_sub_distrib,WI,ph]
  have thI (j : J) : th j∈Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (bhI j).1 (sub_nonneg.mpr (phI j).2)
    · by_cases c : ph j=1
      · simp [th,c]
      · exact (div_le_iff₀ (sub_pos.mpr (lt_of_le_of_ne (phI j).2 c))).2 (by simpa using (bhI j).2)
  have meanS (j : J) : (∑ z,W j z*S z)=sh j := by
    have E : (1-ph j)*th j=bh j := by
      by_cases c : ph j=1
      · have H : bh j=0 := le_antisymm (by simpa [c] using (bhI j).2) (bhI j).1
        simp [c,H]
      · unfold th
        field_simp [sub_ne_zero.mpr (Ne.symm c)]
    have Srow (z : I×I) : W j z*S z=W j z*B z-ρ*(W j z-W j z*P z) := by unfold S; ring
    calc
      _ = ∑ z,(W j z*B z-ρ*(W j z-W j z*P z)) := Finset.sum_congr rfl (fun z _=>Srow z)
      _ = bh j-ρ*(1-ph j) := by
        simp only [Finset.sum_sub_distrib,← Finset.mul_sum,WI] <;> rfl
      _ = sh j := by unfold sh; linear_combination -E
  have meanZ (j : J) : (∑ z,W j z*Z z)=Zh j := by
    have R (z : I×I) : W j z*Z z=W j z*S z+(ρ/m)*(W j z*P z) := by unfold Z; ring
    simp only [R,Finset.sum_add_distrib,← Finset.mul_sum,meanS]
    rfl
  have gp : 2*(∑ j,v j*∑ z,W j z*(P z-ph j)^2)≤g := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have T := actual_cell_pinsker_with_endpoints P (W j) (ph j) (W0 j) (WI j) PI rfl (phI j)
    simpa [mul_left_comm] using mul_le_mul_of_nonneg_left T (hv j)
  have R := exact_orientation_coarse_variance_payment τ ρ d b m A M g v W
    (fun _ z=>P z) (fun _ z=>S z) ph th hτ hb hd hm0 hA hM hv W0 WI
    (fun _ z=>(PI z).2) phI thI (fun j=>rfl) meanS gp prem
  change A*(∑ j,v j*∑ z,W j z*orientationPolyPay τ ρ d b (P z) (S z))-
      c4*(∑ j,v j*∑ z,W j z*(Zd j z)^2)
       ≤ A*(∑ j,v j*((1-ph j)*KL (th j) ρ))+M*g at R
  have vz : (∑ j,v j*∑ z,W j z*(Zd j z)^2) ≤ ∑ j,v j*∑ z,W j z*(Z z-center)^2 :=
    Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left
      (conditional_center_variance (W j) Z (Zh j) center (WI j) (meanZ j)) (hv j)
  have E (i k : I) : Z (k,i)-center = (x i-m)*(x k-m)/m :=
    variance_adjusted_orientation_actual_pair m ρ (x i) (x k) hm0 hrho
  have vz' : (∑ j,v j*∑ z,W j z*(Z z-center)^2)=((∑ i,w i*(x i)^2)-m^2)^2/m^2 := by
    simp only [Fintype.sum_prod_type,W,E]
    rw [flatten_pair w v cell hprod]
    have Rw (i k : I) : w i*(((x i-m)*(x k-m))/m)^2=
        ((x k-m)^2/m^2)*(w i*(x i-m)^2) := by ring
    simp_rw [Rw,← Finset.mul_sum]
    have XV : (∑ i,w i*(x i-m)^2)=(∑ i,w i*(x i)^2)-m^2 := by
      have X (i : I) : w i*(x i-m)^2=w i*(x i)^2-2*m*(w i*x i)+m^2*w i := by ring
      simp_rw [X,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hm,hw1]
      ring
    rw [← XV]
    have Y (k : I) : w k*((x k-m)^2/m^2*(∑ i,w i*(x i-m)^2))=
        ((∑ i,w i*(x i-m)^2)/m^2)*(w k*(x k-m)^2) := by ring
    simp_rw [Y,← Finset.mul_sum]
    ring
  have remPos : 0<rem := prem
  have c0 : 0≤c4 := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) remPos.le)
  have L := sub_le_sub_left (mul_le_mul_of_nonneg_left (vz.trans_eq vz') c0)
    (A*(∑ j,v j*∑ z,W j z*orientationPolyPay τ ρ d b (P z) (S z)))
  have J := L.trans R
  simp only [Fintype.sum_prod_type,W,P,S,B] at J
  rw [flatten_pair w v cell hprod] at J
  simpa [ph,bh,th,W,P,B,g,c4,rem,Fintype.sum_prod_type] using J


end FranklV22YZEarlyOrientationActualPair
#print axioms FranklV22YZEarlyOrientationActualPair.actual_original_orientation_pair_variance
