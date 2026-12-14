import Suite.FranklV22YZB22K4Contact
namespace FranklV22YZB22K5EntropyContact
open Real Set Filter
open scoped Topology
open FranklV22YZB22Support (ell slopeG baseG)
open FranklV22YZB22K4Contact (edgeAnchor edgeAnchorD edgeAnchorDD edgeAnchor_derivative edgeAnchor_second)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB39ActualSlope (G anchored)
open FranklV22YZB19EdgeDerivative (edgeW)
open FranklV22YZB19BranchJoin (after_join_is_edge)
open FranklV22YZB18SlopePrice (edgeD)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZB18LiteralIdentity (M)

noncomputable def D (p : ℝ) := if p=0 then 0 else 1+(1-p)*log (1-p)/p
noncomputable def D1 (p : ℝ) := (-log (1-p)-p)/p^2
noncomputable def D2 (p : ℝ) := (p^2/(1-p)+2*log (1-p)+2*p)/p^3
def lambda5 (q : ℝ) := 0.505+2.25*(q-0.700)
noncomputable def GH5 (q p : ℝ) :=
  baseG q+slopeG q*(p-q^2)-lambda5 q*(D p-D (q^2)-D1 (q^2)*(p-q^2))
noncomputable def coeff5 (q : ℝ) := (M+lambda5 q)/2-slopeG q-lambda5 q*D1 (q^2)

theorem D_at_zero : D 0=0 := by simp [D]
theorem D_at_one : D 1=1 := by norm_num [D]

theorem D_deriv {p : ℝ} (P : p∈Ioo (0:ℝ) 1) : HasDerivAt D (D1 p) p := by
  have A := (hasDerivAt_id p).const_sub (1:ℝ)
  have H := ((A.mul (A.log (sub_pos.mpr P.2).ne')).div (hasDerivAt_id p) P.1.ne').const_add (1:ℝ)
  have J : HasDerivAt (fun x : ℝ=>1+(1-x)*log (1-x)/x) (D1 p) p := by
    convert H using 1
    simp only [D1,id_eq,mul_one]
    field_simp [P.1.ne',(sub_pos.mpr P.2).ne']
    <;> ring
  apply J.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds P.1] with x X
  exact if_neg (ne_of_gt X)

theorem D1_deriv {p : ℝ} (P : p∈Ioo (0:ℝ) 1) : HasDerivAt D1 (D2 p) p := by
  have H := ((((hasDerivAt_id p).const_sub (1:ℝ)).log (sub_pos.mpr P.2).ne').neg.sub
    (hasDerivAt_id p)).div ((hasDerivAt_id p).pow 2) (pow_ne_zero _ P.1.ne')
  convert H using 1
  norm_num [D2]
  field_simp [P.1.ne',(sub_pos.mpr P.2).ne']
  <;> ring

noncomputable def GH5D (q p : ℝ) := slopeG q-lambda5 q*(D1 p-D1 (q^2))
theorem GH5_deriv {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (GH5 q) (GH5D q p) p := by
  have Z := (hasDerivAt_id p).sub_const (q^2)
  have H := (((Z.const_mul (slopeG q)).const_add (baseG q))).sub
    ((((D_deriv P).sub_const (D (q^2))).sub (Z.const_mul (D1 (q^2)))).const_mul (lambda5 q))
  convert H using 1
  simp only [GH5D,mul_one]
theorem GH5D_deriv {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (GH5D q) (-(lambda5 q*D2 p)) p := by
  have H := (((D1_deriv P).sub_const (D1 (q^2))).const_mul (lambda5 q)).const_sub (slopeG q)
  convert H using 1

theorem K5_center_contact {q : ℝ} : GH5 q (q^2)=G sourceS q (q^2) := by
  simp [GH5,baseG]

noncomputable def rem (q p : ℝ) := edgeAnchor q p-GH5 q p
noncomputable def remD (q p : ℝ) := edgeAnchorD q p-GH5D q p
theorem rem_deriv {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (rem q) (remD q p) p :=
  (edgeAnchor_derivative P).sub (GH5_deriv P)
theorem rem_second {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (deriv (rem q)) (edgeAnchorDD q p+lambda5 q*D2 p) p := by
  have H : HasDerivAt (remD q) (edgeAnchorDD q p+lambda5 q*D2 p) p := by
    simpa only [remD,sub_neg_eq_add] using (edgeAnchor_second (q:=q) P).sub (GH5D_deriv (q:=q) P)
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds P.1 P.2] with t T
  exact (rem_deriv T).deriv

theorem original_K5_contact_from_paid_curvature {q a b p : ℝ}
    (Q : q∈Icc (0.700:ℝ) 0.800)
    (Range : Icc a b ⊆ Ioo (0:ℝ) 1)
    (Center : q^2∈Icc a b) (X : p∈Icc a b)
    (Edge : ∀ x∈Icc a b, ell q≤edgeD (√x))
    (Curv : ∀ x∈Icc a b, 0≤edgeAnchorDD q x+lambda5 q*D2 x) :
    GH5 q p≤G sourceS q p := by
  let f := rem q
  have Cf : ∀ x∈Icc a b, edgeAnchor q x=G sourceS q x := by
    intro x HX
    have E := after_join_is_edge (Range HX) (Edge x HX)
    change φ (ell q) x=edgeW (ell q) x at E
    change (edgeW (ell q) x-φ (ell q) 0)/x=(φ (ell q) x-φ (ell q) 0)/x
    rw [E]
  have Z : f (q^2)=0 := by rw [show f (q^2)=edgeAnchor q (q^2)-GH5 q (q^2) from rfl,
    Cf _ Center,K5_center_contact,sub_self]
  have A : edgeAnchorD q (q^2)=slopeG q := by
    have B := Cf _ Center
    unfold edgeAnchorD slopeG baseG
    rw [←B]
    unfold edgeAnchor
    field_simp [(Range Center).1.ne']
    <;> ring
  have DZ : HasDerivAt f 0 (q^2) := by
    have E := rem_deriv (q:=q) (Range Center)
    simpa only [f,remD,GH5D,A,sub_self,mul_zero,sub_zero] using E
  have Cvx : ConvexOn ℝ (Icc a b) f := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    · exact fun x X=>(rem_deriv (q:=q) (Range X)).continuousAt.continuousWithinAt
    · exact fun x X=>(rem_deriv (q:=q) (Range (interior_subset X))).differentiableAt.differentiableWithinAt
    · exact fun x X=>(rem_second (q:=q) (Range (interior_subset X))).differentiableAt.differentiableWithinAt
    · intro x X
      change 0≤deriv (deriv (rem q)) x
      rw [(rem_second (q:=q) (Range (interior_subset X))).deriv]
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
  change 0≤edgeAnchor q p-GH5 q p at H
  rw [Cf p X] at H
  exact sub_nonneg.mp H


theorem K5_entropy_factor {p : ℝ} (P : p∈Ioc (0:ℝ) 1) :
    FranklV10MaskedConstants.bitEntropy p = p*(1-log p-D p) := by
  unfold D FranklV10MaskedConstants.bitEntropy FranklV10Coupling.entropyTerm
  rw [if_neg P.1.ne']
  field_simp [P.1.ne']
  <;> ring

theorem K5_coeff_positive_from_primary_threshold {q : ℝ}
    (H : (5.82079:ℝ)<coeff5 q) : 0<coeff5 q :=
  (show (0:ℝ)<5.82079 by norm_num).trans H

theorem D_continuous_at_zero : ContinuousAt D 0 := by
  have L := (hasDerivAt_id (0:ℝ)).const_sub (1:ℝ)
  have H : HasDerivAt (fun x : ℝ=>(1-x)*log (1-x)) (-1) 0 := by
    convert L.mul (L.log (by norm_num : (1:ℝ)-0≠0)) using 1
    norm_num
  have T : Tendsto (fun x : ℝ=>(1-x)*log (1-x)/x) (𝓝[≠] 0) (𝓝 (-1)) := by
    simpa only [zero_add,sub_zero,log_one,mul_zero,smul_eq_mul,div_eq_inv_mul] using H.tendsto_slope_zero
  have C : Tendsto (fun x : ℝ=>1+(1-x)*log (1-x)/x) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add T
  have E : D=Function.update (fun x : ℝ=>1+(1-x)*log (1-x)/x) 0 0 := by
    funext x
    rcases eq_or_ne x 0 with rfl|X
    · simp [D]
    · simp [D,X,Function.update_of_ne]
  rw [E,continuousAt_update_same]
  exact C


theorem D2_strict_positive {p : ℝ} (P : p∈Ioo (0:ℝ) 1) : 0<D2 p := by
  let N := fun x : ℝ=>x^2/(1-x)+2*log (1-x)+2*x
  have DD (x : ℝ) (X : x<1) : HasDerivAt N (x^2/(1-x)^2) x := by
    have L := (hasDerivAt_id x).const_sub (1:ℝ)
    have R := (((hasDerivAt_id x).pow 2).div L (sub_pos.mpr X).ne').add
      ((L.log (sub_pos.mpr X).ne').const_mul 2)
    convert R.add ((hasDerivAt_id x).const_mul 2) using 1
    norm_num
    field_simp [(sub_pos.mpr X).ne']
    <;> ring
  have T : StrictMonoOn N (Icc (0:ℝ) p) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun x X=>(DD x (X.2.trans_lt P.2)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro x X
      rw [(DD x (X.2.trans P.2)).deriv]
      exact div_pos (sq_pos_of_pos X.1) (sq_pos_of_pos (sub_pos.mpr (X.2.trans P.2)))
  have H := T ⟨le_rfl,P.1.le⟩ ⟨P.1.le,le_rfl⟩ P.1
  have N0 : N 0=0 := by norm_num [N]
  rw [N0] at H
  exact div_pos H (pow_pos P.1 3)

end FranklV22YZB22K5EntropyContact
#print axioms FranklV22YZB22K5EntropyContact.D1_deriv
#print axioms FranklV22YZB22K5EntropyContact.original_K5_contact_from_paid_curvature

#print axioms FranklV22YZB22K5EntropyContact.D_continuous_at_zero
#print axioms FranklV22YZB22K5EntropyContact.D2_strict_positive
