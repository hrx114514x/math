import Suite.FranklV22YZLateS30LiteralLocalizedResidual

namespace FranklV22YZLateB18CountInterface
open Finset Real
open FranklV22YZLateS30RawAccount (originalR)
open FranklV22YZLateS30LiteralResidual (Local)

noncomputable def edge (p : ℝ) : ℝ := 2 * Real.sqrt p - 2 * p

/-- The actual independent product cell, with the count-one omission orientation summed out. -/
theorem actual_fine_count_interval {x y : ℝ}
    (X : x ∈ Set.Icc (0:ℝ) 1) (Y : y ∈ Set.Icc (0:ℝ) 1) :
    edge (x*y) ≤ x+y-2*(x*y) ∧ x+y-2*(x*y) ≤ 1-x*y := by
  have h := Real.sq_sqrt (mul_nonneg X.1 Y.1)
  have H : 2 * Real.sqrt (x*y) ≤ x+y := by
    by_contra! Q
    nlinarith [sq_nonneg (x-y), mul_pos (sub_pos.mpr Q)
      (show 0 < 2*Real.sqrt (x*y)+(x+y) by linarith [X.1,Y.1])]
  constructor
  · unfold edge
    linarith only [H]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr X.2) (sub_nonneg.mpr Y.2)]

section Fiber
variable {I : Type*} [Fintype I]

noncomputable def avg (a f : I → ℝ) : ℝ := ∑ i,a i*f i

theorem avg_sub (a f g : I → ℝ) : avg a (fun i=>f i-g i)=avg a f-avg a g := by
  simp [avg,mul_sub,Finset.sum_sub_distrib]

theorem avg_mul (a f : I → ℝ) (c : ℝ) : avg a (fun i=>c*f i)=c*avg a f := by
  simp only [avg,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _=>by ring)

/-- B.10 Step 4, receipt-fibre version. No fine-edge lower bound is assumed for the
coarsened count; only its positive-part displacement is bounded. -/
theorem actual_conditional_edge_displacement (a x y : I → ℝ)
    (A : ∀ i,0≤a i) (X : ∀ i,x i∈Set.Icc (0:ℝ) 1)
    (Y : ∀ i,y i∈Set.Icc (0:ℝ) 1) :
    let p := fun i=>x i*y i
    let t := fun i=>x i+y i-2*p i
    max 0 (edge (avg a p)-avg a t) ≤
      max 0 (2*(Real.sqrt (avg a p)-avg a (fun i=>Real.sqrt (p i)))) := by
  dsimp
  let p := fun i=>x i*y i
  let t := fun i=>x i+y i-2*p i
  have H : avg a (fun i=>edge (p i)) ≤ avg a t :=
    Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (actual_fine_count_interval (X i) (Y i)).1 (A i)
  have E : avg a (fun i=>edge (p i)) = 2*avg a (fun i=>Real.sqrt (p i))-2*avg a p := by
    unfold edge
    rw [avg_sub,avg_mul,avg_mul]
  change max 0 (edge (avg a p)-avg a t) ≤
    max 0 (2*(Real.sqrt (avg a p)-avg a (fun i=>Real.sqrt (p i))))
  exact max_le_max_left 0 (by unfold edge; linarith only [H,E])

/-- The exact finite specialization of the count remainder in (B.47). Per receipt,
the supporting-envelope loss need only be paid by 0.565 times the local KL gap;
the envelope itself need only satisfy its same-law Jensen comparison. -/
theorem original_count_remainder_from_fibre_support
    (a W phi finePhi localGap localO : I→ℝ) (M Da : ℝ)
    (A : ∀ i,0≤a i) (G : ∀ i,0≤localGap i)
    (Budget : 8.14+0.565≤M)
    (Support : ∀ i, -(0.565:ℝ)*localGap i + (2*Da)*localO i ≤ W i-phi i)
    (Jensen : avg a finePhi ≤ avg a phi) :
    8.14*avg a localGap + 2*Da*avg a localO ≤
      M*avg a localGap + (avg a W-avg a finePhi) := by
  have h : avg a (fun i=>-(0.565:ℝ)*localGap i+(2*Da)*localO i) ≤
    avg a (fun i=>W i-phi i) :=
      Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (Support i) (A i)
  have he : ∀ f g : I→ℝ,avg a (fun i=>f i+g i)=avg a f+avg a g := by
    intro f g
    simp [avg,mul_add,Finset.sum_add_distrib]
  rw [he,avg_mul,avg_mul,avg_sub] at h
  have hg : 0≤avg a localGap := Finset.sum_nonneg fun i _=>mul_nonneg (A i) (G i)
  have HB : (8.14+0.565)*avg a localGap≤M*avg a localGap :=
    mul_le_mul_of_nonneg_right Budget hg
  linarith only [h,Jensen,HB]

/-- A concrete sufficient condition strictly weaker than assuming B.37 itself:
only the B.47 identity and the combined count remainder are required,
besides the common support, scalar sign, and distinct physical charges. -/
theorem first_range_pair_positive_from_count (d : Local)
    (scalar common allReceiving rank M g countRemainder Da O : ℝ)
    (S : 0 < scalar) (C : 0 ≤ common) (R : 0 ≤ allReceiving) (K : 0 ≤ rank)
    (E : 0 ≤ d.early) (G : 0 ≤ g) (D : 0 ≤ Da) (V : 0 ≤ O)
    (exactB47 : d.shifted = scalar+common+allReceiving+rank+M*g+countRemainder)
    (countBound : 8.14*g+2*Da*O ≤ M*g+countRemainder) :
    0 < d.shifted + d.early/originalR := by
  have hR : 0 < originalR := by norm_num [originalR, FranklV22YZEarlyRawTransfer.sourceθ, FranklV22YZEarlyRawTransfer.sourceS]
  have hE := div_nonneg E hR.le
  have hD : 0 ≤ 2*Da*O := mul_nonneg (mul_nonneg (by norm_num) D) V
  have hG : 0 ≤ (8.14:ℝ)*g := mul_nonneg (by norm_num) G
  linarith only [S,C,R,K,hE,hD,hG,exactB47,countBound]

end Fiber
end FranklV22YZLateB18CountInterface
#print axioms FranklV22YZLateB18CountInterface.actual_conditional_edge_displacement
#print axioms FranklV22YZLateB18CountInterface.first_range_pair_positive_from_count
#print axioms FranklV22YZLateB18CountInterface.original_count_remainder_from_fibre_support
