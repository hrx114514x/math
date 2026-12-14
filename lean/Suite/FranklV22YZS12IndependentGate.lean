import Suite.FranklV22ShiftActualMinorant
import Suite.FranklV22YZSecondPhysicalDual
namespace FranklV22YZS12IndependentGate
open Real Finset Set FranklV22YZGateEnergy
open scoped BigOperators
variable {I : Type*} [Fintype I]

theorem threshold_entropy_from_actual_kernel (w x f e : I→ℝ) (K : I→I→ℝ) (t : ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (he : ∀ i,(f i)^2≤2*e i)
    (hK : ∀ i j, (if t≤x i then
        if t≤x j then f i*f j else x i*e j
      else if t≤x j then e i*x j else f i*f j)≤K i j) :
    (∑ i,w i*(if t≤x i then f i else 0))^2+
      (∑ i,w i*(if t≤x i then 0 else f i))^2/(1-∑ i,w i*(if t≤x i then x i else 0))
      ≤ ∑ i,∑ j,w i*w j*K i j := by
  classical
  let up (r : I→ℝ) (i : I) := if t≤x i then r i else 0
  let dn (r : I→ℝ) (i : I) := if t≤x i then 0 else r i
  let E (r : I→ℝ) := ∑ i,w i*r i
  have pair (p q : I→ℝ) : (∑ i,∑ j,w i*w j*(p i*q j))=E p*E q := by
    unfold E
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have KL (i j : I) : up f i*up f j+dn f i*dn f j+up x i*dn e j+dn e i*up x j≤K i j := by
    by_cases A : t≤x i <;> by_cases B : t≤x j <;> simpa [up,dn,A,B] using hK i j
  have LB : (E (up f))^2+(E (dn f))^2+2*E (up x)*E (dn e)≤∑ i,∑ j,w i*w j*K i j := by
    refine le_trans ?_ (sum_le_sum (fun i _=>sum_le_sum (fun j _=>
      mul_le_mul_of_nonneg_left (KL i j) (mul_nonneg (hw i) (hw j)))))
    simp_rw [mul_add,sum_add_distrib,pair]
    ring_nf
    exact le_rfl
  let m := E (dn fun _=>1)
  let a := E (up x)
  let q := E (dn f)
  let b := E (dn e)
  have a0 : 0≤a := sum_nonneg fun i _=>mul_nonneg (hw i) (by unfold up; split_ifs <;> simp [(hx i).1])
  have b0 : 0≤b := sum_nonneg fun i _=>mul_nonneg (hw i) (by
    have A := (sq_nonneg (f i)).trans (he i)
    unfold dn
    split_ifs <;> linarith)
  have m0 : 0≤m := sum_nonneg fun i _=>mul_nonneg (hw i) (by unfold dn; split_ifs <;> norm_num)
  have mass : m+a≤1 := by
    dsimp only [m,a,E]
    rw [←sum_add_distrib,←hW]
    apply sum_le_sum
    intro i _
    by_cases H : t≤x i
    · simpa [up,dn,H] using mul_le_of_le_one_right (hw i) (hx i).2
    · simp [up,dn,H,hW]
  let W (i : I) := w i*dn (fun _=>1) i
  have W0 (i : I) : 0≤W i := mul_nonneg (hw i) (by unfold dn; split_ifs <;> norm_num)
  have EE : (∑ i,W i*f i)=q := by
    unfold q E
    apply sum_congr rfl
    intro i _
    by_cases Hi : t≤x i <;> simp [W,dn,Hi]
  have FE : (∑ i,W i*(f i)^2)≤2*b := by
    unfold b E
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases Hi : t≤x i
    · simp [W,dn,Hi]
    · simpa [W,dn,Hi,mul_left_comm] using mul_le_mul_of_nonneg_left (he i) (hw i)
  have S := weighted_sq univ W f (fun i _=>W0 i)
  rw [EE] at S
  change q^2≤m*(∑ i,W i*(f i)^2) at S
  have SQ : q^2≤(1-a)*(2*b) :=
    (S.trans (mul_le_mul_of_nonneg_left FE m0)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [mass]) (by linarith only [b0]))
  have ND : 0≤1-a := by linarith only [mass,m0]
  change (E (up f))^2+q^2/(1-a)≤_
  refine le_trans ?_ LB
  rcases eq_or_lt_of_le ND with Z|Z
  · rw [←Z,div_zero]
    have C := mul_nonneg a0 b0
    linarith only [C,sq_nonneg q]
  · rw [add_assoc]
    apply add_le_add_left
    change q^2/(1-a)≤q^2+2*a*b
    apply (div_le_iff₀ Z).2
    nlinarith only [mul_le_mul_of_nonneg_left SQ a0]
#print axioms threshold_entropy_from_actual_kernel

open FranklV22YZActualSecondPlane FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
open FranklV22ShiftActualMinorant FranklV22ShiftKernelJensen FranklV22YZExteriorGram
open Filter Topology FranklV22ShiftEntropySeries

private theorem h_range_nonneg (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : 0≤h x := by
  rw [FranklV22ShiftLateScalar.h_eq_bin]
  exact binEntropy_nonneg hx.1 hx.2

private theorem h_product_cross (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    x*h y≤h (x*y) := by
  have A := (K_concave (0:ℝ)).2 hy (show (0:ℝ)∈Set.Icc 0 1 from ⟨by norm_num,by norm_num⟩)
    hx.1 (sub_nonneg.mpr hx.2) (show x+(1-x)=1 by ring)
  simpa [kfun,kzero,FranklV22ShiftEntropyConcave.h] using A

private theorem h_product_geometric (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    g x*g y≤h (x*y) := by
  have X : x*x∈Icc (0:ℝ) 1 := ⟨mul_nonneg hx.1 hx.1,mul_le_one₀ hx.2 hx.1 hx.2⟩
  have Y : y*y∈Icc (0:ℝ) 1 := ⟨mul_nonneg hy.1 hy.1,mul_le_one₀ hy.2 hy.1 hy.2⟩
  have A := lower_geometric (k:=0) hx.1 hy.1 hx.2 hy.2
    (by simpa [kfun] using h_range_nonneg _ X) (by simpa [kfun] using h_range_nonneg _ Y)
  simpa [kfun,g,pow_two] using A

private theorem h_square_cap (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : (g x)^2≤2*h x := by
  have X : x^2∈Icc (0:ℝ) 1 := by rw [pow_two]; exact ⟨mul_nonneg hx.1 hx.1,mul_le_one₀ hx.2 hx.1 hx.2⟩
  unfold g
  rw [sq_sqrt (h_range_nonneg _ X)]
  rcases eq_or_lt_of_le hx.1 with H|H
  · rw [←H]
    norm_num [h]
  have L : 0≤D x x := by
    have T : Tendsto (fun N=>x*x*FranklV22YZExteriorGram.F x x N) atTop (𝓝 (D x x)) := by
      convert (gram_limit H hx.2 H hx.2).const_mul (x*x) using 1
      unfold D
      field_simp [H.ne']
      ring
    apply ge_of_tendsto T
    apply Eventually.of_forall
    intro n
    apply mul_nonneg (mul_nonneg hx.1 hx.1)
    unfold FranklV22YZExteriorGram.F
    apply sum_nonneg
    intro i _
    simpa only [mul_assoc] using mul_nonneg (coef_nonneg i) (mul_self_nonneg (1-x^(i-1)))
  unfold D at L
  rw [pow_two]
  nlinarith only [L,mul_nonneg (sub_nonneg.mpr hx.2) (h_range_nonneg _ hx)]

theorem actual_independent_gate_threshold (w x : I→ℝ) (t : ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    (gAbove w x t)^2+(gBelow w x t)^2/(1-aAbove w x t)≤∑ i,∑ j,w i*w j*h (x i*x j) := by
  apply threshold_entropy_from_actual_kernel w x (fun i=>g (x i)) (fun i=>h (x i))
    (fun i j=>h (x i*x j)) t hw hW hx (fun i=>h_square_cap (x i) (hx i))
  intro i j
  by_cases X : t≤x i <;> by_cases Y : t≤x j
  · simpa [X,Y] using h_product_geometric (x i) (x j) (hx i) (hx j)
  · simpa [X,Y] using h_product_cross (x i) (x j) (hx i) (hx j)
  · simpa [X,Y,mul_comm] using h_product_cross (x j) (x i) (hx j) (hx i)
  · simpa [X,Y] using h_product_geometric (x i) (x j) (hx i) (hx j)
#print axioms actual_independent_gate_threshold
end FranklV22YZS12IndependentGate
