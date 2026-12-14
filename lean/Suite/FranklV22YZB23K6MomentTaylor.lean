import Suite.FranklV22YZB23K6Moment
namespace FranklV22YZB23K6MomentTaylor
open Real Set Filter
open Finset (range sum_mul_sq_le_sq_mul_sq sum_congr sum_nonneg sum_range_succ)
open FranklV22YZB23K6Moment (component component1 component2 component_deriv component1_deriv component_contact)

theorem convex_quadratic_from_derivatives {S : Set ℝ} (CS : Convex ℝ S)
    {f d e : ℝ → ℝ} {q x K : ℝ} (Q : q∈S) (X : x∈S)
    (F0 : f q=0) (D0 : d q=0)
    (F : ∀ y∈S,HasDerivAt f (d y) y)
    (D : ∀ y∈S,HasDerivAt (deriv f) (e y) y)
    (E : ∀ y∈S,K≤e y) : (K/2)*(x-q)^2≤f x := by
  let g := fun y : ℝ => f y-(K/2)*(y-q)^2
  let g1 := fun y : ℝ => d y-K*(y-q)
  have FD (y : ℝ) (Y : y∈S) : HasDerivAt g (g1 y) y := by
    have W := (F y Y).sub ((((hasDerivAt_id y).sub_const q).pow 2).const_mul (K/2))
    convert W using 1
    simp [g1] <;> ring
  have GD (y : ℝ) (Y : y∈interior S) : HasDerivAt (deriv g) (e y-K) y := by
    have J := (D y (interior_subset Y)).sub (((hasDerivAt_id y).sub_const q).const_mul K)
    apply (show HasDerivAt (fun a=>deriv f a-K*(a-q)) (e y-K) y by simpa using J).congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp Y] with v V
    rw [(FD v V).deriv,(F v V).deriv]
  have C : ConvexOn ℝ S g := by
    apply convexOn_of_deriv2_nonneg CS
    · exact fun y Y => (FD y Y).continuousAt.continuousWithinAt
    · exact fun y Y => (FD y (interior_subset Y)).differentiableAt.differentiableWithinAt
    · exact fun y Y => (GD y Y).differentiableAt.differentiableWithinAt
    · intro y Y
      change 0≤deriv (deriv g) y
      rw [(GD y Y).deriv]
      exact sub_nonneg.mpr (E y (interior_subset Y))
  have Z : g q=0 := by simp [g,F0]
  have L : HasDerivAt g 0 q := by simpa [g1,D0] using FD q Q
  have G : 0≤g x := by
    rcases lt_trichotomy x q with H|H|H
    · have J := C.slope_le_of_hasDerivAt X Q H L
      rw [slope_def_field,Z] at J
      linarith only [(div_le_iff₀ (sub_pos.mpr H)).mp J]
    · simp [H,Z]
    · have J := C.le_slope_of_hasDerivAt Q X H L
      rw [slope_def_field,Z] at J
      linarith only [(le_div_iff₀ (sub_pos.mpr H)).mp J]
  exact sub_nonneg.mp G

theorem finite_weighted_taylor_square (n : ℕ) {a b q x C : ℝ}
    (Q : q∈Icc a b) (X : x∈Icc a b) (Legal : Icc a b⊆Ioo (0:ℝ) 1)
    (w : ℕ→ℝ) (W : ∀ j∈range n,0≤w j) (C0 : 0≤C)
    (D : ∀ y∈Icc a b, (∑ j∈range n,w j*(component2 (j+1) q y)^2)≤C) :
    (∑ j∈range n,w j*(component (j+1) q x)^2)≤C*(x-q)^4/4 := by
  let S := Icc a b
  let F := fun j y=>component (j+1) q y
  let F1 := fun j y=>component1 (j+1) q y
  let F2 := fun j y=>component2 (j+1) q y
  let A := ∑ j∈range n,w j*(F j x)^2
  have A0 : 0≤A := sum_nonneg fun j J=>mul_nonneg (W j J) (sq_nonneg _)
  let g := fun y : ℝ => -(∑ j∈range n,w j*F j x*F j y)
  let g1 := fun y : ℝ => -(∑ j∈range n,w j*F j x*F1 j y)
  let g2 := fun y : ℝ => -(∑ j∈range n,w j*F j x*F2 j y)
  have G0 : g q=0 := by simp [g,F,(component_contact _ (Legal Q)).1]
  have G1 : g1 q=0 := by simp [g1,F1,(component_contact _ (Legal Q)).2]
  have GD (y : ℝ) (Y : y∈Ioo (0:ℝ) 1) : HasDerivAt g (g1 y) y := by
    exact (HasDerivAt.sum (u:=range n) (fun j _=>
      (component_deriv (j+1) (q:=q) Y).const_mul (w j*F j x))).neg
  have GD2 (y : ℝ) (Y : y∈S) : HasDerivAt (deriv g) (g2 y) y := by
    have H : HasDerivAt g1 (g2 y) y :=
      (HasDerivAt.sum (u:=range n) (fun j _=>
        (component1_deriv (j+1) (q:=q) (Legal Y)).const_mul (w j*F j x))).neg
    apply H.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (Legal Y).1 (Legal Y).2] with v V
    exact (GD v V).deriv
  have B (y : ℝ) (Y : y∈S) : -√(A*C)≤g2 y := by
    let f := fun j => √(w j)*F j x
    let h := fun j => √(w j)*F2 j y
    have P : (∑ j∈range n,f j*h j)= -g2 y := by
      unfold g2
      rw [neg_neg]
      apply sum_congr rfl
      intro j J
      dsimp [f,h]
      rw [show √(w j)*F j x*(√(w j)*F2 j y)=(√(w j))^2*F j x*F2 j y by ring,
        sq_sqrt (W j J)]
    have P1 : (∑ j∈range n,(f j)^2)=A := by
      apply sum_congr rfl
      intro j J
      dsimp [f]
      rw [mul_pow,sq_sqrt (W j J)]
    have P2 : (∑ j∈range n,(h j)^2)≤C := by
      calc
        _ = ∑ j∈range n,w j*(F2 j y)^2 := by
          apply sum_congr rfl
          intro j J
          dsimp [h]
          rw [mul_pow,sq_sqrt (W j J)]
        _ ≤ C := D y Y
    have T := sum_mul_sq_le_sq_mul_sq (range n) f h
    rw [P,P1] at T
    have T' := T.trans (mul_le_mul_of_nonneg_left P2 A0)
    have K : -g2 y≤√(A*C) := by
      by_cases N : 0≤ -g2 y
      · apply (sq_le_sq₀ N (sqrt_nonneg _)).mp
        rwa [sq_sqrt (mul_nonneg A0 C0)]
      · exact (le_of_not_ge N).trans (sqrt_nonneg _)
    linarith only [K]
  have I := convex_quadratic_from_derivatives (convex_Icc a b) Q X G0 G1
    (fun y Y=>GD y (Legal Y)) GD2 B
  have GE : g x= -A := by
    unfold g A
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  rw [GE] at I
  have RI : A≤√(A*C)*((x-q)^2/2) := by linarith only [I]
  rcases eq_or_lt_of_le A0 with H|H
  · change A≤_
    rw [←H]
    positivity
  have F := (sq_le_sq₀ A0 (mul_nonneg (sqrt_nonneg _) (by positivity))).mpr RI
  rw [mul_pow,sq_sqrt (mul_nonneg A0 C0)] at F
  have F' : A*A ≤ (C*(x-q)^4/4)*A := by nlinarith only [F]
  exact le_of_mul_le_mul_right F' H
end FranklV22YZB23K6MomentTaylor
#print axioms FranklV22YZB23K6MomentTaylor.finite_weighted_taylor_square

