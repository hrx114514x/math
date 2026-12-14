import Suite.FranklV22YZAdaptiveSecondTier
namespace FranklV22YZActualSecondPlane
open Real Set FranklV22YZAdaptiveSecondTier FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns

def coefficientsAt (p : Plane) (le lt : ℚ→Prop) [DecidablePred le] [DecidablePred lt] : Coeff :=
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
  let affine := meanPay+l[1]! - l[0]!+(p.gates.map (fun t => if le t.cut then t.w*t.b^2 else 0)).sum
  ⟨constant+(if ¬ lt 0.02 then ell else 0),
    affine+(if ¬ lt 0.02 then leak-ell else 0)+(if lt 0.02 ∧ ¬lt 0.925 then l[7]!-l[6]! else 0),
    l[3]!-l[2]!,fWeight,
    (p.gates.map (fun t => 2*t.w*(if le t.cut then t.a else t.b))).sum,
    epWeight*((bands.filter (fun w => decide (le w.cut))).foldl (fun a w => max a w.w) 0)⟩
noncomputable def realPlane (p : Plane) (x : ℝ) : ℝ := by
  classical
  exact actualScore (coefficientsAt p (fun t=>(t:ℝ)≤x) (fun t=>(t:ℝ)<x)) x

theorem coefficientsAt_congr (p : Plane) (r : ℚ) (le lt : ℚ→Prop) [DecidablePred le] [DecidablePred lt]
    (hL : ∀ t∈rowCuts p, (le t ↔ t≤r)) (hT : ∀ t∈rowCuts p, (lt t ↔ t<r)) :
    coefficientsAt p le lt=coefficients p r := by
  have h03 : (¬ lt 0.02 ↔ r≤0.02) := (not_congr (hT 0.02 (by simp [rowCuts]))).trans not_lt
  have h925 : (¬ lt 0.925 ↔ r≤0.925) := (not_congr (hT 0.925 (by simp [rowCuts]))).trans not_lt
  have h02 := hT 0.02 (by simp [rowCuts])
  have hG (t : Gate) (ht : t∈p.gates) : le t.cut ↔ t.cut≤r :=
    hL _ (by simp [rowCuts,List.mem_map.mpr ⟨t,ht,rfl⟩])
  have hW (w : Weight) (hw : w∈bands) : le w.cut ↔ w.cut≤r :=
    hL _ (by simp [rowCuts,List.mem_map.mpr ⟨w,hw,rfl⟩])
  have A : (p.gates.map (fun t=>if le t.cut then t.w*t.b^2 else 0))=
      p.gates.map (fun t=>if t.cut≤r then t.w*t.b^2 else 0) := by
    apply List.map_congr_left
    intro t ht
    by_cases H : le t.cut
    · rw [if_pos H,if_pos ((hG t ht).mp H)]
    · rw [if_neg H,if_neg (fun E=>H ((hG t ht).mpr E))]
  have B : (p.gates.map (fun t=>2*t.w*(if le t.cut then t.a else t.b)))=
      p.gates.map (fun t=>2*t.w*(if t.cut≤r then t.a else t.b)) := by
    apply List.map_congr_left
    intro t ht
    by_cases H : le t.cut
    · rw [if_pos H,if_pos ((hG t ht).mp H)]
    · rw [if_neg H,if_neg (fun E=>H ((hG t ht).mpr E))]
  have W : bands.filter (fun t=>decide (le t.cut)) =
      bands.filter (fun t=>decide (t.cut≤r)) := by
    apply List.filter_congr
    intro t ht
    by_cases H : le t.cut
    · simp [H,(hW t ht).mp H]
    · simp [H,show ¬t.cut≤r from fun E=>H ((hW t ht).mpr E)]
  unfold coefficientsAt coefficients maxBand
  dsimp only
  rw [A,B,W]
  simp only [h03,h925,h02,not_lt]

theorem real_at_cut (p : Plane) (r : ℚ) :
    realPlane p (r:ℝ)=actualScore (coefficients p r) (r:ℝ) := by
  classical
  unfold realPlane
  rw [coefficientsAt_congr p r _ _ (fun t _=>Rat.cast_le) (fun t _=>Rat.cast_lt)]

theorem real_original_plane_margin (p : Plane) (hp : p∈officialPackedRows)
    (hband : ∀ l r : ℚ, (l,r)∈rowBands p → ∀ x : ℝ, (l:ℝ)≤x → x≤(r:ℝ) →
      (0.00000040:ℝ)<actualScore (coefficients p ((l+r)/2)) x)
    (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    (0.00000040:ℝ)< realPlane p x := by
  classical
  rcases entire_source_plane_from_bands p hp hband x hx with ⟨t,ht,rfl,hs⟩ | ⟨l,r,hr,hlx,hxr,hs,hT⟩
  · rwa [real_at_cut]
  · unfold realPlane
    rw [coefficientsAt_congr p ((l+r)/2) _ _ (fun t ht=>(hT t ht).2) (fun t ht=>(hT t ht).1)]
    exact hs
#print axioms real_original_plane_margin
end FranklV22YZActualSecondPlane
namespace FranklV22YZActualSecondPlane
open Real Set Finset FranklV22YZAdaptiveSecondTier FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
theorem finite_actual_plane_payment {I : Type*} [Fintype I] (p : Plane) (w x : I→ℝ)
    (hp : p∈officialPackedRows) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hband : ∀ l r : ℚ, (l,r)∈rowBands p → ∀ x : ℝ, (l:ℝ)≤x → x≤(r:ℝ) →
      (0.00000040:ℝ)<actualScore (coefficients p ((l+r)/2)) x) :
    (0.00000040:ℝ)<∑ i,w i*realPlane p (x i) := by
  obtain ⟨i,hi⟩ : ∃ i,0<w i := by
    by_contra! H
    have T : (∑ i,w i)≤0 := sum_nonpos (fun i _=>H i)
    linarith only [T,hW]
  have A (i : I) := real_original_plane_margin p hp hband (x i) (hx i)
  calc
    (0.00000040:ℝ) = ∑ j,w j*0.00000040 := by rw [←sum_mul,hW,one_mul]
    _ < _ := sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (A j).le (hw j))
      ⟨i,mem_univ i,mul_lt_mul_of_pos_left (A i) hi⟩
#print axioms finite_actual_plane_payment
end FranklV22YZActualSecondPlane
namespace FranklV22YZActualSecondPlane
open Real Set Finset FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
open FranklV22YZBreakpoints FranklV22YZClosedRateCell FranklV22YZPlaneIntervals FranklV22ShiftEntropyConcave
noncomputable def qRate (x : ℝ) : ℝ := if 0.02<x ∧ x≤0.925 then x else 0
theorem source_moments_fit {I : Type*} [Fintype I] (w x : I→ℝ)
    (hw : ∀ i,0≤w i) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : ∑ i,w i*x i≤0.61230) :
    ∃ p∈officialPackedRows, planeOK p=true ∧
     (p.box.fl:ℝ)≤∑ i,w i*f (x i) ∧ (∑ i,w i*f (x i))≤(p.box.fr:ℝ) ∧
     (p.box.ql:ℝ)≤∑ i,w i*qRate (x i) ∧ (∑ i,w i*qRate (x i))≤(p.box.qr:ℝ) := by
  have F (i : I) : 0≤f (x i) ∧ f (x i)≤x i := by
    refine ⟨sqrt_nonneg _,?_⟩
    rcases eq_or_lt_of_le (hx i).1 with E|E
    · rw [←E]; simp [f,h]
    rw [f_eq]
    have T := f_norm_le_one (x i) E (hx i).2
    apply sqrt_le_iff.mpr
    refine ⟨(hx i).1,?_⟩
    have R := normalized_debit_upper (x i) E (hx i).2
    rw [div_le_iff₀ (mul_pos E E)] at R
    simpa [pow_two] using R
  have Q (i : I) : 0≤qRate (x i) ∧ qRate (x i)≤x i := by
    constructor <;> unfold qRate <;> split_ifs <;> first | exact (hx i).1 | exact le_rfl
  have L₁ : 0≤∑ i,w i*f (x i) := sum_nonneg (fun i _=>mul_nonneg (hw i) (F i).1)
  have L₂ : 0≤∑ i,w i*qRate (x i) := sum_nonneg (fun i _=>mul_nonneg (hw i) (Q i).1)
  have U₁ := (sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (F i).2 (hw i))).trans hm
  have U₂ := (sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (Q i).2 (hw i))).trans hm
  exact actual_signed_cover _ _ L₁ (by linarith only [U₁]) L₂ (by linarith only [U₂])
theorem source_chord_nonneg (l r F : ℝ) (hl : l≤F) (hr : F≤r) :
    F^2≤(l+r)*F-l*r := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
#print axioms source_moments_fit
end FranklV22YZActualSecondPlane
