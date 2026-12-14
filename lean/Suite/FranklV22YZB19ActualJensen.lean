import Suite.FranklV22YZB19BranchJoin
import Suite.FranklV22YZB19ConcavePatch
import Suite.FranklV22YZB19EdgeConcavity
import Mathlib.Analysis.Convex.Jensen

namespace FranklV22YZB19ActualJensen
open Real Set Finset
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB19UnconstrainedConcavity (fixedV fixedV_eq unφ fixedV_concave
  unconstrained_count_envelope_concave affine_cell)
open FranklV22YZB19ConcavePatch (sec concave_patch_on_closed)
open FranklV22YZB19BranchJoin
open FranklV22YZB19EdgeDerivative (edgeW edgeW_deriv g1 zEdge zPrime edgeV edgeSlope)
open FranklV22YZB19EdgeConcavity (right_edge_concave)
open FranklV22YZB18CountConvexity (first pt vv)
open FranklV22YZB18SlopePrice (edgeD edgeD_mono)
open FranklV22YZB18LiteralIdentity (W)
open FranklV22YZEarlyRawTransfer (sourceA)
open FranklV10MaskedConstants (bitEntropy)
open FranklV10MaskedCurvature (entropySlope bitEntropy_deriv)
open FranklV22YZLateB18CountInterface (avg edge)

noncomputable def fixedPrime (ell v p : ℝ) :=
  0.03*(entropySlope (p+(1/4)*(1-p)*v)*(1-(1/4)*v))+
  0.97*(entropySlope (p+(1/8)*(1-p)*v)*(1-(1/8)*v))+
  sourceA*bitEntropy v+ell*v

theorem fixedV_deriv {p v ell : ℝ} (P : p∈Ioo (0:ℝ) 1) (V : v∈Icc (0:ℝ) 1) :
    HasDerivAt (fixedV ell v) (fixedPrime ell v p) p := by
  have aux (a : ℝ) (A : a∈Ioo (0:ℝ) 1) :
      HasDerivAt (fun p=>bitEntropy (p+a*(1-p)*v))
        (entropySlope (p+a*(1-p)*v)*(1-a*v)) p := by
    have U : p+a*(1-p)*v∈Ioo (0:ℝ) 1 := by
      refine ⟨P.1.trans_le (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg A.1.le (sub_nonneg.mpr P.2.le)) V.1)),?_⟩
      have N := mul_le_of_le_one_right (mul_nonneg A.1.le (sub_nonneg.mpr P.2.le)) V.2
      have Y := mul_lt_of_lt_one_left (sub_pos.mpr P.2) A.2
      linarith only [N,Y]
    have E := (hasDerivAt_id p).add ((((hasDerivAt_id p).const_sub (1:ℝ)).const_mul a).mul_const v)
    convert (bitEntropy_deriv U.1 U.2).comp p E using 1
    ring
  have A := (aux (1/4) (by norm_num)).const_mul (0.03:ℝ)
  have B := (aux (1/8) (by norm_num)).const_mul (0.97:ℝ)
  have C := (((hasDerivAt_id p).const_sub (1:ℝ)).const_mul sourceA).mul_const (bitEntropy v)
  have D := (((hasDerivAt_id p).const_sub (1:ℝ)).const_mul ell).mul_const v
  convert (((A.add B).sub C).sub D) using 1
  unfold fixedPrime
  ring

theorem at_join_equal_tangents {p ell : ℝ} (P : p∈Ioo (0:ℝ) 1) (J : edgeD (√p)=ell) :
    fixedPrime ell (edgeV p) p=g1 ell p := by
  have E : (1-p)*edgeV p=edge p := by
    unfold edgeV vv
    field_simp [(sub_pos.mpr P.2).ne']
  have E4 : p+(1/4)*(1-p)*edgeV p=zEdge (1/4) p := by
    rw [mul_assoc,E]
    rfl
  have E8 : p+(1/8)*(1-p)*edgeV p=zEdge (1/8) p := by
    rw [mul_assoc,E]
    rfl
  have H := FranklV22YZB18CountConvexity.W_first (ell:=ell) ⟨P.1.le,P.2⟩ (edge_positive_and_interior P)
  have Z : first p ell (edge p)=0 := by
    rw [←H.deriv,true_edge_slope P,J,sub_self]
  unfold fixedPrime g1 zPrime
  rw [E4,E8]
  change
    (0.03:ℝ)*(entropySlope (zEdge (1/4) p)*(1-1/4*edgeV p))+
      0.97*(entropySlope (zEdge (1/8) p)*(1-1/8*edgeV p))+sourceA*bitEntropy (edgeV p)+ell*edgeV p =
    0.03*(entropySlope (zEdge (1/4) p)*(1+1/4*edgeSlope p))+
      0.97*(entropySlope (zEdge (1/8) p)*(1+1/8*edgeSlope p))-
      sourceA*(-bitEntropy (edgeV p)+entropySlope (edgeV p)*(edgeSlope p+edgeV p))-
      ell*edgeSlope p
  have Z' :
      0.03*(1/4)*entropySlope (zEdge (1/4) p)+0.97*(1/8)*entropySlope (zEdge (1/8) p)-
      sourceA*entropySlope (edgeV p)-ell=0 := Z
  linear_combination -(edgeSlope p+edgeV p)*Z'

theorem actual_B19_count_envelope_concave {ell : ℝ} (L : ell∈Icc (0.58:ℝ) 0.80) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (φ ell) := by
  obtain ⟨u,U,H⟩ := actual_join_exists L
  let e := u^2
  have U0 : 0<u := by linarith [U.1]
  have U1 : u<1 := by linarith [U.2]
  have E : e∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos U0,by
    exact (pow_lt_one₀ U0.le U1 (by norm_num))⟩
  have ES : √e=u := sqrt_sq U0.le
  have J : edgeD (√e)=ell := by rwa [ES]
  have LEFT (p : ℝ) (P : p∈Icc (0:ℝ) e) : φ ell p=unφ ell p := by
    have P1 : p<1 := P.2.trans_lt E.2
    apply before_join_is_unconstrained ⟨P.1,P1.le⟩ P1
    rcases P.1.eq_or_lt with Z|Z
    · exact Or.inl Z.symm
    · right
      have PS : √p∈Ioo (0:ℝ) 1 :=
        ⟨sqrt_pos.2 Z,by simpa only [sqrt_one] using sqrt_lt_sqrt Z.le P1⟩
      exact (edgeD_mono PS ⟨U0,U1⟩ (by rw [←ES]; exact sqrt_le_sqrt P.2)).trans H.le
  have RIGHT (p : ℝ) (P : p∈Icc e 1) : φ ell p=edgeW ell p := by
    rcases P.2.eq_or_lt with Z|Z
    · rw [Z]
      have A := FranklV22YZB18CalibratedCountEndpoints.actual_calibrated_one_count ell
      simpa [edgeW,edge,A.1] using A.2
    · have P0 := E.1.trans_le P.1
      apply after_join_is_edge ⟨P0,Z⟩
      have PS : √p∈Ioo (0:ℝ) 1 :=
        ⟨sqrt_pos.2 P0,by simpa only [sqrt_one] using sqrt_lt_sqrt P0.le Z⟩
      exact H.ge.trans (edgeD_mono ⟨U0,U1⟩ PS (by rw [←ES]; exact sqrt_le_sqrt P.1))
  have Lcon : ConcaveOn ℝ (Icc 0 e) (φ ell) :=
    ((unconstrained_count_envelope_concave ell).subset
      (fun _ P=>⟨P.1,P.2.trans E.2.le⟩) (convex_Icc _ _)).congr
        (fun p P=>(LEFT p P).symm)
  have Redge : ConcaveOn ℝ (Icc e 1) (edgeW ell) := right_edge_concave E
    (by rw [ES]; exact U.1.le) fun p P=>by
      have PS : √p∈Ioo (0:ℝ) 1 :=
        ⟨sqrt_pos.2 (E.1.trans P.1),by simpa only [sqrt_one] using sqrt_lt_sqrt (E.1.trans P.1).le P.2⟩
      exact H.ge.trans (edgeD_mono ⟨U0,U1⟩ PS (by rw [←ES]; exact sqrt_le_sqrt P.1.le))
  have Rcon : ConcaveOn ℝ (Icc e 1) (φ ell) :=
    Redge.congr (fun p P=>(RIGHT p P).symm)
  have vLegal : edgeV e∈Icc (0:ℝ) 1 := by
    have V := FranklV22YZB18CountConvexity.vv_legal ⟨E.1.le,E.2⟩ (edge_positive_and_interior E)
    exact ⟨V.1.le,V.2.le⟩
  let tangent := g1 ell e
  apply concave_patch_on_closed (φ ell) tangent Lcon Rcon
  · intro x X XE
    have R := (fixedV_concave (ell:=ell) vLegal).le_slope_of_hasDerivAt
      (show x∈Icc (0:ℝ) 1 from ⟨X.1,X.2.trans E.2.le⟩)
      (show e∈Icc (0:ℝ) 1 from ⟨E.1.le,E.2.le⟩) XE
      (fixedV_deriv (ell:=ell) E vLegal)
    rw [at_join_equal_tangents E J,slope_def_field] at R
    have F : fixedV ell (edgeV e) e=φ ell e := by
      rw [fixedV_eq,RIGHT e ⟨le_rfl,E.2.le⟩]
      unfold edgeW
      congr 1
      unfold edgeV vv
      field_simp [(sub_pos.mpr E.2).ne']
    have Hx : φ ell x≤fixedV ell (edgeV e) x := by
      rw [LEFT x X,fixedV_eq]
      apply csInf_le
      · exact (isCompact_Icc.image ((FranklV22YZB18CountMinimizer.continuous_W ell x).comp
          (continuous_const.mul continuous_id))).bddBelow
      · exact ⟨edgeV e,vLegal,rfl⟩
    rw [F] at R
    exact R.trans (div_le_div_of_nonneg_right (sub_le_sub_left Hx _) (sub_nonneg.mpr XE.le))
  · intro y Y EY
    have H := Redge.slope_le_of_hasDerivAt (show e∈Icc e 1 from ⟨le_rfl,E.2.le⟩) Y EY
      (edgeW_deriv (ell:=ell) E)
    rw [slope_def_field,←RIGHT y Y,←RIGHT e ⟨le_rfl,E.2.le⟩] at H
    exact H

theorem actual_B19_same_law_Jensen {I : Type*} [Fintype I] (a p : I→ℝ)
    (A : ∀ i,0≤a i) (N : ∑ i,a i=1) (P : ∀ i,p i∈Icc (0:ℝ) 1)
    {ell : ℝ} (L : ell∈Icc (0.58:ℝ) 0.80) :
    avg a (fun i=>φ ell (p i)) ≤ φ ell (avg a p) := by
  simpa only [avg,smul_eq_mul] using
    (actual_B19_count_envelope_concave L).le_map_sum (fun i _=>A i) N (fun i _=>P i)

end FranklV22YZB19ActualJensen
#print axioms FranklV22YZB19ActualJensen.actual_B19_same_law_Jensen

