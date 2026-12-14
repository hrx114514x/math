import Suite.FranklV22YZB22Support
namespace FranklV22YZB22K4Contact
open Real Set Filter
open scoped Topology
open FranklV22YZB22Support
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB19EdgeDerivative (g1 edgeW edgeW_deriv edgeW_deriv2 B40 edgeSecond)
open FranklV22YZB19BranchJoin (after_join_is_edge)
open FranklV22YZB18SlopePrice (edgeD)
open FranklV22YZB39ActualSlope (G anchored)
open FranklV22YZEarlyRawTransfer (sourceS)

noncomputable def edgeAnchor (q p : ℝ) := (edgeW (ell q) p-φ (ell q) 0)/p
noncomputable def edgeAnchorD (q p : ℝ) :=
  g1 (ell q) p/p-(edgeW (ell q) p-φ (ell q) 0)/p^2
noncomputable def edgeAnchorDD (q p : ℝ) :=
  (B40 p+(edgeD (√p)-ell q)*edgeSecond p)/p-
     2*g1 (ell q) p/p^2+2*(edgeW (ell q) p-φ (ell q) 0)/p^3

theorem edgeAnchor_derivative {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (edgeAnchor q) (edgeAnchorD q p) p := by
  have H := ((edgeW_deriv (ell:=ell q) P).sub_const (φ (ell q) 0)).div
    (hasDerivAt_id p) P.1.ne'
  convert H using 1
  simp only [edgeAnchorD,id_eq,mul_one]
  field_simp [P.1.ne']
  <;> ring

theorem edgeAnchor_second {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (edgeAnchorD q) (edgeAnchorDD q p) p := by
  have A := edgeW_deriv (ell:=ell q) P
  have C := edgeW_deriv2 (ell:=ell q) P
  have C' : HasDerivAt (g1 (ell q)) (B40 p+(edgeD (√p)-ell q)*edgeSecond p) p := by
    apply C.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds P.1 P.2] with x X
    exact (edgeW_deriv X).deriv.symm
  have H := (C'.div (hasDerivAt_id p) P.1.ne').sub
    ((A.sub_const (φ (ell q) 0)).div ((hasDerivAt_id p).pow 2) (pow_ne_zero _ P.1.ne'))
  convert H using 1
  norm_num [edgeAnchorDD]
  field_simp [P.1.ne']
  <;> ring

noncomputable def rem4 (q p : ℝ) := edgeAnchor q p-GH4 q p
noncomputable def rem4D (q p : ℝ) := edgeAnchorD q p-(slopeG q-2*coeff4 q*(p-q^2))

theorem rem4_deriv {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (rem4 q) (rem4D q p) p := by
  have Z := (hasDerivAt_id p).sub_const (q^2)
  have F := ((((Z.const_mul (slopeG q)).const_add (baseG q))).sub ((Z.pow 2).const_mul (coeff4 q)))
  convert (edgeAnchor_derivative P (q:=q)).sub F using 1
  simp only [rem4D,id_eq,mul_one,Nat.cast_ofNat,pow_one]
  ring

theorem rem4_second {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (deriv (rem4 q)) (edgeAnchorDD q p+2*coeff4 q) p := by
  have Z := ((hasDerivAt_id p).sub_const (q^2)).const_mul (2*coeff4 q)
  have Y := (edgeAnchor_second P (q:=q)).sub (Z.const_sub (slopeG q))
  have H : HasDerivAt (rem4D q) (edgeAnchorDD q p+2*coeff4 q) p := by
    convert Y using 1
    simp only [mul_one]
    ring
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds P.1 P.2] with t T
  exact (rem4_deriv T).deriv

theorem original_K4_contact_from_paid_curvature {q a b p : ℝ}
    (Range : Icc a b ⊆ Ioo (0:ℝ) 1)
    (Center : q^2∈Icc a b) (X : p∈Icc a b)
    (Edge : ∀ x∈Icc a b, ell q≤edgeD (√x))
    (Curv : ∀ x∈Icc a b, 0≤edgeAnchorDD q x+2*coeff4 q) :
    GH4 q p≤G sourceS q p := by
  let f := rem4 q
  have Cf : ∀ x∈Icc a b, edgeAnchor q x=G sourceS q x := by
    intro x HX
    have E := after_join_is_edge (Range HX) (Edge x HX)
    change φ (ell q) x=edgeW (ell q) x at E
    change (edgeW (ell q) x-φ (ell q) 0)/x=(φ (ell q) x-φ (ell q) 0)/x
    rw [E]
  have Z : f (q^2)=0 := by rw [show f (q^2)=edgeAnchor q (q^2)-GH4 q (q^2) from rfl,
    Cf _ Center,exact_support_four_contact,sub_self]
  have A : edgeAnchorD q (q^2)=slopeG q := by
    have B := Cf _ Center
    unfold edgeAnchorD slopeG baseG
    rw [←B]
    unfold edgeAnchor
    field_simp [(Range Center).1.ne']
    <;> ring
    <;> simp
  have DZ : HasDerivAt f 0 (q^2) := by
    have E := rem4_deriv (q:=q) (Range Center)
    simpa only [f,rem4D,A,sub_self,mul_zero,sub_zero] using E
  have Cvx : ConvexOn ℝ (Icc a b) f := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    · exact fun x X=>(rem4_deriv (q:=q) (Range X)).continuousAt.continuousWithinAt
    · exact fun x X=>(rem4_deriv (q:=q) (Range (interior_subset X))).differentiableAt.differentiableWithinAt
    · exact fun x X=>(rem4_second (q:=q) (Range (interior_subset X))).differentiableAt.differentiableWithinAt
    · intro x X
      change 0≤deriv (deriv (rem4 q)) x
      rw [(rem4_second (q:=q) (Range (interior_subset X))).deriv]
      exact Curv _ (interior_subset X)
  have H : 0≤f p := by
    rcases lt_trichotomy p (q^2) with H|H|H
    · have S := Cvx.slope_le_of_hasDerivAt X Center H DZ
      rw [slope_def_field,Z] at S
      have Y := (div_le_iff₀ (sub_pos.mpr H)).mp S
      linarith only [Y]
    · simp only [H,Z,le_refl]
    · have S := Cvx.le_slope_of_hasDerivAt Center X H DZ
      rw [slope_def_field,Z] at S
      have Y := (le_div_iff₀ (sub_pos.mpr H)).mp S
      linarith only [Y]
  change 0≤edgeAnchor q p-GH4 q p at H
  rw [Cf p X] at H
  exact sub_nonneg.mp H

end FranklV22YZB22K4Contact
#print axioms FranklV22YZB22K4Contact.edgeAnchor_second
#print axioms FranklV22YZB22K4Contact.original_K4_contact_from_paid_curvature
