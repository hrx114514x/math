import Suite.FranklV22YZB19EdgeDerivative

namespace FranklV22YZB19EdgeConcavity
open Real Set
open FranklV22YZB19EdgeDerivative
open FranklV22YZB18LiteralIdentity (W)
open FranklV22YZEarlyRawTransfer (sourceA bitEntropy_eq_bin)
open FranklV22YZB18SlopePrice (numeric_sourceA edgeD)
open FranklV22YZLateB18CountInterface (edge)
open FranklV22YZB18CountConvexity (pt vv pt_legal vv_legal)
open FranklV10MaskedConstants (bitEntropy)

theorem edgeW_cont (ell : ℝ) : ContinuousOn (edgeW ell) (Icc (0:ℝ) 1) := by
  let v := fun p : ℝ=>2*√p/(1+√p)
  have V : Continuous v :=
    (continuous_const.mul continuous_sqrt).div (continuous_const.add continuous_sqrt)
      (fun p=>by have Q := sqrt_nonneg p; positivity)
  have E : Continuous edge := (continuous_const.mul continuous_sqrt).sub (continuous_const.mul continuous_id)
  have Ent : Continuous bitEntropy := by
    rw [show bitEntropy=Real.binEntropy from funext bitEntropy_eq_bin]
    exact Real.binEntropy_continuous
  let F : ℝ→ℝ := fun p=>0.03*bitEntropy (p+(1/4)*edge p)+
    0.97*bitEntropy (p+(1/8)*edge p)-sourceA*((1-p)*bitEntropy (v p))-ell*edge p
  have H1 : Continuous (fun p:ℝ=>0.03*bitEntropy (p+(1/4)*edge p)) :=
    continuous_const.mul (Ent.comp (continuous_id.add (continuous_const.mul E)))
  have H2 : Continuous (fun p:ℝ=>0.97*bitEntropy (p+(1/8)*edge p)) :=
    continuous_const.mul (Ent.comp (continuous_id.add (continuous_const.mul E)))
  have H3 : Continuous (fun p:ℝ=>sourceA*((1-p)*bitEntropy (v p))) :=
    continuous_const.mul ((continuous_const.sub continuous_id).mul (Ent.comp V))
  have C : Continuous F := ((H1.add H2).sub H3).sub (continuous_const.mul E)
  apply C.continuousOn.congr
  intro p P
  rcases P.1.eq_or_lt with Z|Z
  · simp [←Z,edgeW,W,FranklV22YZB18LiteralIdentity.K0,edge,F,v]
  rcases P.2.eq_or_lt with O|O
  · simp [O,edgeW,W,FranklV22YZB18LiteralIdentity.K0,edge,F,v]
  have E' := edgeV_eq ⟨Z,O⟩
  change vv p (edge p)=v p at E'
  unfold edgeW W FranklV22YZB18LiteralIdentity.K0 F
  rw [show edge p/(1-p)=vv p (edge p) from rfl,E']

theorem scaled_edge_positive_term {p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    p*(1-p)*(sourceA*(edgeSlope p+edgeV p)^2/((1-p)*edgeV p*(1-edgeV p))) =
       sourceA*(1-√p)/(2*√p) := by
  have U := Real.sqrt_pos.2 P.1
  have U1 : √p<1 := by simpa only [sqrt_one] using sqrt_lt_sqrt P.1.le P.2
  have U' : 0<1+√p := by linarith
  rw [edgeV_eq P]
  unfold edgeSlope
  have D : 1-2*√p/(1+√p)=(1-√p)/(1+√p) := by field_simp [U'.ne']; ring
  rw [D]
  have H : (√p)^2=p := sq_sqrt P.1.le
  generalize hU : √p=u at *
  rw [←H]
  have NU : 1-u^2≠0 := (sub_pos.mpr (pow_lt_one₀ U.le U1 two_ne_zero)).ne'
  field_simp [U.ne',U'.ne',(sub_pos.mpr U1).ne',NU]
  ring

theorem scaled_edge_channel_lower {p a : ℝ} (P : p∈Ioo (0:ℝ) 1)
    (A : a∈Icc (1/8:ℝ) (1/4)) :
    (9/16)*(2*√p/(1+√p)) ≤
      p*(1-p)*((1+a*edgeSlope p)^2/(pt p a (edge p)*(1-pt p a (edge p)))) := by
  let u := √p
  have U : u∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.2 P.1,by simpa only [sqrt_one] using sqrt_lt_sqrt P.1.le P.2⟩
  have HP : u^2=p := sq_sqrt P.1.le
  have E : edge p=2*u*(1-u) := by unfold edge u; nlinarith only [sq_sqrt P.1.le]
  have J := pt_legal ⟨P.1.le,P.2⟩
    (show a∈Ioo (0:ℝ) 1 from ⟨by linarith [A.1],by linarith [A.2]⟩) (edge_interior P)
  let z := pt p a (edge p)
  have Z : z∈Ioo (0:ℝ) 1 := J
  have Bz : 1-z≤1-p := by
    have N := mul_nonneg (show 0≤a by linarith [A.1]) (edge_interior P).1.le
    unfold z pt
    linarith only [N]
  have C : z ≤ u*(1+u)/2 := by
    have L := mul_le_mul_of_nonneg_right A.2 (edge_interior P).1.le
    unfold z pt
    rw [E] at L ⊢
    nlinarith only [L,HP]
  have D : 2*u/(1+u) ≤ p/z := by
    have U' : 0<1+u := by linarith [U.1]
    apply (div_le_div_iff₀ U' Z.1).mpr
    have H := mul_le_mul_of_nonneg_left C (show 0≤2*u by linarith [U.1])
    have HH : u*u=p := by simpa only [pow_two] using HP
    have C3 : u*(u*u)=u*p := congrArg (fun k=>u*k) HH
    nlinarith only [H,HP,C3]
  have F' : -1≤edgeSlope p := by
    unfold edgeSlope
    change -1≤1/u-2
    have H := (le_div_iff₀ U.1).mpr (show 1*u≤1 by simpa using U.2.le)
    linarith only [H]
  have F : (3/4:ℝ)≤1+a*edgeSlope p := by
    have H := mul_le_mul_of_nonneg_left F' (show 0≤a by linarith [A.1])
    linarith only [H,A.2]
  have FS : (9/16:ℝ)≤(1+a*edgeSlope p)^2 := by
    nlinarith only [F,mul_nonneg (sub_nonneg.mpr F) (show 0≤1+a*edgeSlope p+3/4 by linarith)]
  have Zq : (1:ℝ)≤(1-p)/(1-z) := (le_div_iff₀ (sub_pos.mpr Z.2)).mpr (by simpa using Bz)
  change (9/16)*(2*u/(1+u)) ≤ p*(1-p)*((1+a*edgeSlope p)^2/(z*(1-z)))
  calc
    _ ≤ (1+a*edgeSlope p)^2*(p/z) :=
      mul_le_mul FS D (by positivity) (by positivity)
    _ ≤ (1+a*edgeSlope p)^2*(p/z)*((1-p)/(1-z)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left Zq
        (mul_nonneg (sq_nonneg _) (div_nonneg P.1.le Z.1.le))
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem actual_edge_B40_nonpositive {p : ℝ} (P : p∈Ioo (0:ℝ) 1) (U55 : (0.55:ℝ)≤√p) :
    B40 p≤0 := by
  have U := sqrt_pos.2 P.1
  have UP := mul_pos P.1 (sub_pos.mpr P.2)
  have U1 : √p<1 := by simpa only [sqrt_one] using sqrt_lt_sqrt P.1.le P.2
  have G1 : (1-√p)/(2*√p)≤9/22 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have G2 : (22/31:ℝ)≤2*√p/(1+√p) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have F1 := mul_le_mul_of_nonneg_left G1 FranklV22YZEarlyRawTransfer.sourceA_nonneg
  rw [←mul_div_assoc] at F1
  have F2 := mul_le_mul_of_nonneg_right numeric_sourceA.le (show (0:ℝ)≤9/22 by norm_num)
  have Y := scaled_edge_channel_lower P (show (1/4:ℝ)∈Icc (1/8:ℝ) (1/4) by norm_num)
  have Z := scaled_edge_channel_lower P (show (1/8:ℝ)∈Icc (1/8:ℝ) (1/4) by norm_num)
  have H := scaled_edge_positive_term P
  have HP : p*(1-p)*B40 p ≤ 0 := by
    unfold B40
    have F3 := mul_le_mul_of_nonneg_left G2 (show (0:ℝ)≤9/16 by norm_num)
    have EQ (a z : ℝ) :
      p*(1-p)*(a*z^2/(pt p (1/4) (edge p)*(1-pt p (1/4) (edge p)))) =
      a*(p*(1-p)*(z^2/(pt p (1/4) (edge p)*(1-pt p (1/4) (edge p))))) := by ring
    have EQ' (a z : ℝ) :
      p*(1-p)*(a*z^2/(pt p (1/8) (edge p)*(1-pt p (1/8) (edge p)))) =
      a*(p*(1-p)*(z^2/(pt p (1/8) (edge p)*(1-pt p (1/8) (edge p))))) := by ring
    rw [mul_sub,mul_sub,EQ,EQ']
    linarith only [H,F1,F2,F3,Y,Z]
  exact nonpos_of_mul_nonpos_right HP UP

theorem right_edge_concave {ell e : ℝ} (E : e∈Ioo (0:ℝ) 1)
    (E55 : (0.55:ℝ)≤√e) (M : ∀ p∈Ioo e 1,ell≤edgeD (√p)) :
    ConcaveOn ℝ (Icc e 1) (edgeW ell) := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
  · exact (edgeW_cont ell).mono (fun p P=>⟨E.1.le.trans P.1,P.2⟩)
  · rw [interior_Icc]
    exact fun p P=>(edgeW_deriv (ell:=ell) ⟨E.1.trans P.1,P.2⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun p P=>(edgeW_deriv2 (ell:=ell) ⟨E.1.trans P.1,P.2⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro p P
    have p0 := E.1.trans P.1
    rw [show deriv^[2] (edgeW ell) p=deriv (deriv (edgeW ell)) p from rfl,
      (edgeW_deriv2 ⟨p0,P.2⟩).deriv]
    have A := actual_edge_B40_nonpositive ⟨p0,P.2⟩ (E55.trans (sqrt_le_sqrt P.1.le))
    have B : edgeSecond p≤0 := by
      unfold edgeSecond
      exact neg_nonpos.mpr (div_nonneg one_pos.le (by positivity))
    exact add_nonpos A (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (M p P)) B)

end FranklV22YZB19EdgeConcavity
#print axioms FranklV22YZB19EdgeConcavity.right_edge_concave

