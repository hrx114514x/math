import Suite.FranklV22YZSecondTierPlaneSigns
import Suite.FranklV22YZBreakpoints
namespace FranklV22YZSecondTierBreakpoints
open Finset Real FranklV22ShiftEntropyConcave FranklV22YZBreakpoints
open FranklV22YZSecondTierPlaneSigns
def bands : List Weight := [⟨0.50,0.20⟩,⟨0.55,0.32⟩,⟨0.59,0.43⟩,⟨0.62,0.50⟩,⟨0.66,0.75⟩,⟨0.69,0.90⟩,⟨0.708,1⟩]
def rowCuts (p : Plane) : List ℚ := [0,1,0.02,0.925] ++ bands.map Weight.cut ++ p.gates.map Gate.cut
def maxBand (x : ℚ) : ℚ := (bands.filter (fun w => decide (w.cut≤x))).foldl (fun a w => max a w.w) 0
structure Coeff where
  k : ℚ
  lx : ℚ
  e : ℚ
  f : ℚ
  g : ℚ
  z : ℚ
def coefficients (p : Plane) (x : ℚ) : Coeff :=
  let l := p.moments
  let ep := (p.endpoints.map Weight.w).sum
  let s : ℚ := 0.61120
  let meanPay : ℚ := 0.20308538
  let k : ℚ := 0.15135016
  let d : ℚ := 0.10922534
  let extraDebit : ℚ := 0.1139108
  let exactEp : ℚ := 0.02868273
  let B := p.box
  let betas : List ℚ := [-s,0.61230,-0.09,0.295,-B.fl,B.fr,-B.ql,B.qr]
  let constant := B.fl*B.fr-meanPay*s-(List.zipWith (·*·) l betas).sum
    -(p.gates.map (fun t => t.w*(t.a^2+t.b^2))).sum
    -(p.marks.map (fun t => t.w*2*k*B.ql^3*t.cut^3)).sum
    +ep*extraDebit*B.fl*B.fr-(p.endpoints.map (fun t => t.w*exactEp*t.cut*t.cut)).sum
  let ell := (p.marks.map (fun t => t.w*3*k*B.ql^3*t.cut^2)).sum
  let leak := -(p.marks.map (fun t => t.w*d*B.qr)).sum
  let epWeight := (p.endpoints.map (fun t => t.w*2*exactEp*t.cut)).sum
  let fWeight := l[5]! - l[4]! - (1+ep*extraDebit)*(B.fl+B.fr)
  let affine := meanPay+l[1]! - l[0]!+(p.gates.map (fun t => if t.cut ≤ x then t.w*t.b^2 else 0)).sum
  ⟨constant+(if x≤0.02 then ell else 0),
    affine+(if x≤0.02 then leak-ell else 0)+(if 0.02<x ∧ x≤0.925 then l[7]!-l[6]! else 0),
    l[3]!-l[2]!,fWeight,
    (p.gates.map (fun t => 2*t.w*(if t.cut≤x then t.a else t.b))).sum,
    epWeight*maxBand x⟩
def productLower (a lo hi : ℚ) : ℚ := if 0≤a then a*lo else a*hi
def scoreLower (v : Env) (c : Coeff) : ℚ :=
  c.k+c.lx*v.x + productLower c.e v.elo v.ehi + productLower c.f v.flo v.fhi +
    productLower c.g v.glo v.ghi + productLower c.z v.zlo v.zhi
noncomputable def actualScore (c : Coeff) (x : ℝ) : ℝ :=
  (c.k:ℝ)+(c.lx:ℝ)*x+(c.e:ℝ)*h x+(c.f:ℝ)*f x+(c.g:ℝ)*g x+(c.z:ℝ)*z x
private theorem product_lower_real (a lo hi : ℚ) (x : ℝ) (hl : (lo:ℝ)≤x) (hh : x≤(hi:ℝ)) :
    (productLower a lo hi:ℝ) ≤ (a:ℝ)*x := by
  unfold productLower
  split
  · rename_i H
    rw [Rat.cast_mul]
    exact mul_le_mul_of_nonneg_left hl (Rat.cast_nonneg.mpr H)
  · rename_i H
    rw [Rat.cast_mul]
    exact mul_le_mul_of_nonpos_left hh (Rat.cast_nonpos.mpr (le_of_lt (lt_of_not_ge H)))
theorem score_lower_real (v : Env) (c : Coeff) (hv : v.valid) :
    (scoreLower v c:ℝ) ≤ actualScore c (v.x:ℝ) := by
  obtain ⟨⟨e1,e2⟩,⟨f1,f2⟩,⟨g1,g2⟩,⟨z1,z2⟩⟩ := enclosure v hv
  unfold scoreLower actualScore
  push_cast
  linarith only [product_lower_real c.e _ _ _ e1 e2,product_lower_real c.f _ _ _ f1 f2,
    product_lower_real c.g _ _ _ g1 g2,product_lower_real c.z _ _ _ z1 z2]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
theorem all_original_breakpoints_closed :
    officialPackedRows.all (fun p => (rowCuts p).all (fun x =>
      envs.any (fun v => decide (v.x=x ∧ 0.00000040 < scoreLower v (coefficients p x))))) = true := by
  native_decide
theorem actual_breakpoint_margin (p : Plane) (hp : p∈officialPackedRows) (x : ℚ) (hx : x∈rowCuts p) :
    (0.00000040:ℝ) < actualScore (coefficients p x) (x:ℝ) := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp all_original_breakpoints_closed p hp) x hx
  obtain ⟨v,hv,hT⟩ := List.any_eq_true.mp H
  obtain ⟨he,hp⟩ := of_decide_eq_true hT
  have hs := score_lower_real v (coefficients p x) (of_decide_eq_true (List.all_eq_true.mp all_envs_valid v hv))
  rw [he] at hs
  have ht : ((0.00000040:ℚ):ℝ) < (scoreLower v (coefficients p x):ℝ) := Rat.cast_lt.mpr hp
  push_cast at ht
  exact ht.trans_le hs
end FranklV22YZSecondTierBreakpoints
#print axioms FranklV22YZSecondTierBreakpoints.actual_breakpoint_margin
