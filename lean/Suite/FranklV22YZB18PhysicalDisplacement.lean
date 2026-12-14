import Suite.FranklV22YZLateB18CountInterface
import Suite.FranklV22YZB18SharpDisplacement

namespace FranklV22YZB18PhysicalDisplacement
open Real Set Finset
open FranklV22YZLateB18CountInterface
open FranklV22YZB18SharpDisplacement (coeff actual_S36_sharp_tangent)
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZLateS30RawPayments (supported_binary_KL_nonnegative bernSupport)
open FranklV22YZLateS30LiteralPrefix (commonLaw common_law_exact_factor)

variable {I : Type*} [Fintype I]

/-- S36 equation (2) needed only pointwise on supported fine forecast cells.
Its affine tangent cancels exactly at the true count-fibre mean. -/
private theorem actual_edge_displacement_paid_by_S36 (a x y gap : I→ℝ) (c : ℝ)
    (A : ∀ i,0≤a i) (N : ∑ i,a i=1)
    (X : ∀ i,x i∈Set.Icc (0:ℝ) 1) (Y : ∀ i,y i∈Set.Icc (0:ℝ) 1)
    (C : 0≤c) (D : ∀ i,0≤gap i)
    (S36 : ∀ i,0<a i →
      2*(Real.sqrt (avg a (fun j=>x j*y j)) +
        (x i*y i-avg a (fun j=>x j*y j))/(2*Real.sqrt (avg a (fun j=>x j*y j))) -
        Real.sqrt (x i*y i)) ≤ c*gap i) :
    let p := fun i=>x i*y i
    let t := fun i=>x i+y i-2*p i
    max 0 (edge (avg a p)-avg a t) ≤ c*avg a gap := by
  let p := fun i=>x i*y i
  let t := fun i=>x i+y i-2*p i
  let m := avg a p
  let u := Real.sqrt m
  change max 0 (edge m-avg a t) ≤ c*avg a gap
  have h := actual_conditional_edge_displacement a x y A X Y
  change max 0 (edge m-avg a t) ≤
    max 0 (2*(u-avg a (fun i=>Real.sqrt (p i)))) at h
  apply h.trans
  have havg_add (f g : I→ℝ) : avg a (fun i=>f i+g i)=avg a f+avg a g := by
    simp [avg,mul_add,Finset.sum_add_distrib]
  have hconst (d : ℝ) : avg a (fun _=>d)=d := by
    rw [avg,←Finset.sum_mul,N,one_mul]
  have h0 : avg a (fun i=>(p i-m)/(2*u))=0 := by
    simp_rw [div_eq_inv_mul]
    rw [avg_mul,avg_sub,hconst]
    change (2*u)⁻¹*(m-m)=0
    ring
  have Hsum : avg a (fun i=>2*(u+(p i-m)/(2*u)-Real.sqrt (p i))) ≤
      avg a (fun i=>c*gap i) := by
    apply Finset.sum_le_sum
    intro i _
    rcases (A i).eq_or_lt with H|H
    · simp [←H]
    · exact mul_le_mul_of_nonneg_left (S36 i H) (A i)
  rw [avg_mul,avg_sub,havg_add,hconst,h0,add_zero,avg_mul] at Hsum
  exact max_le (mul_nonneg C (Finset.sum_nonneg fun i _=>mul_nonneg (A i) (D i))) Hsum



theorem fixed_count_fibre_KL (a x y : I→ℝ) (A : ∀ i,0≤a i) (N : ∑ i,a i=1)
    (X : ∀ i,x i∈Icc (0:ℝ) 1) (Y : ∀ i,y i∈Icc (0:ℝ) 1) :
    let p := fun i=>x i*y i
    let t := fun i=>x i+y i-2*p i
    let b := avg a p
    (∀ i,0<a i→bernSupport (p i) b) ∧
      max 0 (edge b-avg a t) ≤ coeff b * avg a (fun i=>KL (p i) b) := by
  let p := fun i=>x i*y i
  let t := fun i=>x i+y i-2*p i
  let b := avg a p
  change (∀ i,0<a i→bernSupport (p i) b) ∧
      max 0 (edge b-avg a t) ≤ coeff b * avg a (fun i=>KL (p i) b)
  have Hp (i : I) : p i∈Icc (0:ℝ) 1 := ⟨mul_nonneg (X i).1 (Y i).1,
    (mul_le_mul_of_nonneg_left (Y i).2 (X i).1).trans (by simpa using (X i).2)⟩
  have B0 : 0≤b := Finset.sum_nonneg fun i _=>mul_nonneg (A i) (Hp i).1
  have B1 : b≤1 := by
    rw [←N]
    exact Finset.sum_le_sum fun i _=>by simpa only [mul_one] using mul_le_mul_of_nonneg_left (Hp i).2 (A i)
  have avgConst (z : ℝ) : avg a (fun _=>z)=z := by rw [avg,←Finset.sum_mul,N,one_mul]
  have comp : avg a (fun i=>1-p i)=1-b := by rw [avg_sub,avgConst]
  have atZero (E : b=0) (i : I) (Hi : 0<a i) : p i=0 := by
    have H := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _=>mul_nonneg (A j) (Hp j).1)).mp E i (Finset.mem_univ i)
    exact (mul_eq_zero.mp H).resolve_left Hi.ne'
  have atOne (E : b=1) (i : I) (Hi : 0<a i) : p i=1 := by
    have C : avg a (fun i=>1-p i)=0 := by rw [comp,E,sub_self]
    have H := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _=>mul_nonneg (A j) (sub_nonneg.mpr (Hp j).2))).mp C i (Finset.mem_univ i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left Hi.ne')).symm
  have Supp (i : I) (Hi : 0<a i) : bernSupport (p i) b := by
    constructor
    · intro P
      exact lt_of_le_of_ne B0 (fun E=>P.ne' (atZero E.symm i Hi))
    · intro P
      exact lt_of_le_of_ne B1 (fun E=>P.ne (atOne E i Hi))
  refine ⟨Supp,?_⟩
  rcases B0.eq_or_lt with Z|Z
  · have H := actual_conditional_edge_displacement a x y A X Y
    change max 0 (edge b-avg a t) ≤ max 0 (2*(√b-avg a (fun i=>√(p i)))) at H
    have F : avg a (fun i=>√(p i)) = √b := by
      rw [←avgConst (√b)]
      exact Finset.sum_congr rfl fun i _=>by
        rcases (A i).eq_or_lt with K|K
        · simp [←K]
        · change a i * √(p i) = a i * √b
          rw [atZero Z.symm i K,←Z]
    simpa [F,←Z,coeff] using H
  · rcases B1.eq_or_lt with O|O
    · have H := actual_conditional_edge_displacement a x y A X Y
      change max 0 (edge b-avg a t) ≤ max 0 (2*(√b-avg a (fun i=>√(p i)))) at H
      have F : avg a (fun i=>√(p i)) = √b := by
        rw [←avgConst (√b)]
        exact Finset.sum_congr rfl fun i _=>by
          rcases (A i).eq_or_lt with K|K
          · simp [←K]
          · change a i * √(p i) = a i * √b
            rw [atOne O i K,O]
      simpa [F,O,coeff] using H
    · apply actual_edge_displacement_paid_by_S36 a x y (fun i=>KL (p i) b) (coeff b) A N X Y
      · exact div_nonneg (sqrt_nonneg _) (neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr B1) (by linarith)))
      · exact fun i=>FranklV22YZEarlyOrientationVariational.KL_nonneg_exact ⟨Z,O⟩ (Hp i)
      · exact fun i _=>actual_S36_sharp_tangent ⟨Z,O⟩ (Hp i)

/-- Push the original finite pair of fine-history forecast arms onto the literal
coarser deterministic count receipt. The exact posterior, not an arbitrary mean,
is used as the Bernoulli reference. -/
theorem actual_count_receipt_displacement {J : Type*} [Fintype J]
    (law : I→ℝ) (receipt : I→J) (defaultPair : I) (j : J)
    (x y : I→ℝ) (A : ∀ i,0≤law i) (N : ∑ i,law i=1)
    (X : ∀ i,x i∈Icc (0:ℝ) 1) (Y : ∀ i,y i∈Icc (0:ℝ) 1) :
    let a := commonLaw law receipt defaultPair j
    let p := fun i=>x i*y i
    let t := fun i=>x i+y i-2*p i
    let b := avg a p
    (∀ i,0<a i→bernSupport (p i) b) ∧
      max 0 (edge b-avg a t) ≤ coeff b * avg a (fun i=>KL (p i) b) := by
  dsimp only
  obtain ⟨_,_,A₁,N₁,_,_⟩ := common_law_exact_factor law receipt defaultPair A N
  exact fixed_count_fibre_KL (commonLaw law receipt defaultPair j) x y (A₁ j) (N₁ j) X Y

end FranklV22YZB18PhysicalDisplacement
#print axioms FranklV22YZB18PhysicalDisplacement.actual_count_receipt_displacement
