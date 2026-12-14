import Suite.FranklV22YZAdaptiveCenter
import Suite.FranklV22YZAffineDiagonalTail
namespace FranklV22YZEZeroTailRepair
open Real Set FranklV22ShiftEntropyConcave FranklV22YZExteriorGram FranklV22YZPlaneIntervals
open FranklV22YZBreakpoints FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
open FranklV22YZAdaptiveCenter FranklV22YZAdaptiveSecondTier FranklV22YZClosedRateCell
def tailLower (r : ℚ) (c : Coeff) := c.k+min 0 (c.lx+min 0 c.f+3*c.e+2.4*c.g)*r
def tailZero (l r : ℚ) (c : Coeff) : Bool :=
  decide (0≤l ∧ 0≤r ∧ r≤0.02 ∧ 0≤c.e ∧ 0≤c.g ∧ 0≤c.z ∧ 0.00000040<tailLower r c)
theorem tail_zero_sound (l r : ℚ) (c : Coeff) (C : tailZero l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.00000040:ℝ)<actualScore c x := by
  obtain ⟨hl0,hr0,hr1,ce,cg,cz,P⟩ := of_decide_eq_true C
  have x0 : 0≤x := (Rat.cast_nonneg.mpr hl0).trans hl
  have r2 : (r:ℝ)≤0.02 := by
    have H : (r:ℝ)≤((0.02:ℚ):ℝ) := Rat.cast_le.mpr hr1
    push_cast at H
    exact H
  have r1 : (r:ℝ)≤1 := by linarith
  have x1 := hr.trans r1
  have he : 0≤h x := by rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg x0 x1
  have hg : 0≤g x := sqrt_nonneg _
  have hz : 0≤z x := sqrt_nonneg _
  have hf0 : 0≤f x := sqrt_nonneg _
  have hf1 : f x≤x := by
    rcases eq_or_lt_of_le x0 with rfl|H
    · simp [f,h]
    rw [f_eq]
    apply sqrt_le_iff.mpr
    refine ⟨x0,?_⟩
    have K := normalized_debit_upper x H x1
    rw [div_le_iff₀ (mul_pos H H)] at K
    simpa [pow_two] using K
  have hx2 : x≤0.02 := hr.trans r2
  have log50 : (3:ℝ)≤Real.log 50 := by
    have U := (FranklV22ShiftRatLog.directed_log 50 (by norm_num) (by decide +kernel)).1
    have T : (3:ℚ)≤FranklV22ShiftRatLog.lower 50 := by decide +kernel
    exact (by exact_mod_cast T : (3:ℝ)≤(FranklV22ShiftRatLog.lower 50:ℝ)).trans U
  have hE : 3*x≤h x := by
    rcases eq_or_lt_of_le x0 with rfl|Z
    · simp [h]
    apply FranklV22YZAffineDiagonalTail.h_lower_small 3 0.02 x Z hx2 (by norm_num)
    rw [show (0.02:ℝ)=(50:ℝ)⁻¹ by norm_num,Real.log_inv,neg_neg]
    exact log50
  have hG : 2.4*x≤g x := by
    rcases eq_or_lt_of_le x0 with rfl|Z
    · simp [g,h]
    have hX : x*x≤0.0004 := by nlinarith only [mul_le_mul hx2 hx2 x0 (by norm_num : (0:ℝ)≤0.02)]
    have hL : (6:ℝ)≤-log 0.0004 := by
      rw [show (0.0004:ℝ)=((50:ℝ)^2)⁻¹ by norm_num,Real.log_inv,neg_neg,Real.log_pow]
      norm_num
      linarith only [log50]
    have D := FranklV22YZAffineDiagonalTail.h_lower_small 6 0.0004 (x*x) (mul_pos Z Z) hX (by norm_num) hL
    unfold g
    rw [pow_two]
    apply le_sqrt_of_sq_le
    nlinarith only [D,sq_nonneg x]
  have Gf : min 0 (c.f:ℝ)*x≤(c.f:ℝ)*f x := by
    rcases le_total (c.f:ℝ) 0 with F|F
    · rw [min_eq_right F]
      exact mul_le_mul_of_nonpos_left hf1 F
    · rw [min_eq_left F,zero_mul]
      exact mul_nonneg F hf0
  let slope : ℝ := (c.lx:ℝ)+min 0 (c.f:ℝ)+3*(c.e:ℝ)+2.4*(c.g:ℝ)
  have useSlope : min 0 slope*(r:ℝ)≤slope*x := by
    rcases le_total slope 0 with L|L
    · rw [min_eq_right L]
      exact mul_le_mul_of_nonpos_left hr L
    · rw [min_eq_left L,zero_mul]
      exact mul_nonneg L x0
  have G₁ := mul_le_mul_of_nonneg_left hE (Rat.cast_nonneg.mpr ce)
  have G₂ := mul_le_mul_of_nonneg_left hG (Rat.cast_nonneg.mpr cg)
  have P' : ((0.00000040:ℚ):ℝ) < (tailLower r c:ℝ) := Rat.cast_lt.mpr P
  unfold tailLower at P'
  push_cast at P'
  change 0.00000040 < (c.k:ℝ)+min 0 slope*(r:ℝ) at P'
  unfold actualScore
  dsimp [slope] at useSlope P'
  nlinarith only [P',useSlope,Gf,G₁,G₂,mul_nonneg (Rat.cast_nonneg.mpr cz) hz]
def Ue (l : ℚ) := FranklV22ShiftRatEntropy.Hhi l
def Uf (l : ℚ) := sqrtU ((1-l*l)*0.7)
def Ug (l : ℚ) := sqrtU (FranklV22ShiftRatEntropy.Hhi (l*l))
def Uz (l : ℚ) := sqrtU ((1-l)*Ue l)
def tailOneLower (l : ℚ) (c : Coeff) :=
  c.k+productLower c.lx l 1+(min 0 c.e)*Ue l+(min 0 c.f)*Uf l+(min 0 c.g)*Ug l+(min 0 c.z)*Uz l
def tailOne (l r : ℚ) (c : Coeff) : Bool := decide
  (0.9≤l ∧ l≤r ∧ r≤1 ∧ FranklV22ShiftRatEntropy.valid l ∧ FranklV22ShiftRatEntropy.valid (l*l) ∧
    0≤Uf l ∧ (1-l*l)*0.7 ≤ (Uf l)^2 ∧
    0≤Ug l ∧ FranklV22ShiftRatEntropy.Hhi (l*l) ≤ (Ug l)^2 ∧
    0≤Uz l ∧ (1-l)*Ue l ≤ (Uz l)^2 ∧ 0.00000040<tailOneLower l c)
theorem tail_one_sound (l r : ℚ) (c : Coeff) (H : tailOne l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.00000040:ℝ)<actualScore c x := by
  obtain ⟨l9,lr,r1,vl,vl2,uf0,uf2,ug0,ug2,uz0,uz2,P⟩ := of_decide_eq_true H
  have l9' : (0.9:ℝ)≤(l:ℝ) := by
    have B : ((0.9:ℚ):ℝ)≤(l:ℝ) := Rat.cast_le.mpr l9
    push_cast at B
    exact B
  have l0 : (0:ℝ)≤(l:ℝ) := by linarith
  have x0 := l0.trans hl
  have r1' : (r:ℝ)≤1 := by exact_mod_cast r1
  have x1 := hr.trans r1'
  have l1 := hl.trans x1
  have L := (FranklV22ShiftRatEntropy.bounded_h l vl).2
  have Ls := (FranklV22ShiftRatEntropy.bounded_h (l*l) vl2).2
  push_cast at Ls
  have hₗ : x∈Icc ((2:ℝ)⁻¹) 1 := ⟨by linarith [hl],x1⟩
  have X : h x≤(Ue l:ℝ) := by
    refine (le_trans ?_ L)
    simp only [FranklV22ShiftLateScalar.h_eq_bin]
    exact binEntropy_strictAntiOn.antitoneOn ⟨by linarith,l1⟩ hₗ hl
  have xs : x*x≤1 := by nlinarith only [mul_le_mul x1 x1 x0 (by norm_num : (0:ℝ)≤1)]
  have ls : (l:ℝ)*(l:ℝ)≥(2:ℝ)⁻¹ := by
    have U := mul_le_mul l9' l9' (by norm_num : (0:ℝ)≤0.9) l0
    linarith
  have Q := mul_le_mul hl hl l0 x0
  have Y : h (x*x)≤(FranklV22ShiftRatEntropy.Hhi (l*l):ℝ) := by
    refine (le_trans ?_ Ls)
    simp only [FranklV22ShiftLateScalar.h_eq_bin]
    exact binEntropy_strictAntiOn.antitoneOn ⟨ls,Q.trans xs⟩ ⟨ls.trans Q,xs⟩ Q
  have Z : D x x≤(1-(l:ℝ)*(l:ℝ))*0.7 := by
    rcases eq_or_lt_of_le x1 with E|E
    · rw [E]; simp [D,h]
      have HH := mul_le_mul l1 l1 l0 (by norm_num : (0:ℝ)≤1)
      linarith
    · have M := FranklV22YZAffineDiagonalTail.D_tail_upper x (by linarith [hl]) E
      have L := FranklV22YZAffineDiagonalTail.logarithms.2.2.2.1
      have B := mul_le_mul_of_nonneg_left L (sub_nonneg.mpr xs)
      linarith only [M,B,Q]
  have X0 : 0≤h x := by rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg x0 x1
  have Z' : (1-x)*h x≤(1-(l:ℝ))*(Ue l:ℝ) :=
    mul_le_mul (sub_le_sub_left hl 1) X X0 (sub_nonneg.mpr l1)
  have Uf' : 0≤(Uf l:ℝ) := Rat.cast_nonneg.mpr uf0
  have Ug' : 0≤(Ug l:ℝ) := Rat.cast_nonneg.mpr ug0
  have Uz' : 0≤(Uz l:ℝ) := Rat.cast_nonneg.mpr uz0
  have F₂ : (( (1-l*l)*0.7 : ℚ):ℝ)≤((Uf l)^2:ℚ) := Rat.cast_le.mpr uf2
  have G₂ : (FranklV22ShiftRatEntropy.Hhi (l*l):ℝ)≤((Ug l)^2:ℚ) := Rat.cast_le.mpr ug2
  have Z₂ : (((1-l)*Ue l:ℚ):ℝ)≤((Uz l)^2:ℚ) := Rat.cast_le.mpr uz2
  push_cast at F₂ G₂ Z₂
  have F : f x≤(Uf l:ℝ) := by rw [f_eq]; exact sqrt_le_iff.mpr ⟨Uf',Z.trans F₂⟩
  have G : g x≤(Ug l:ℝ) := by
    unfold g; rw [pow_two]; exact sqrt_le_iff.mpr ⟨Ug',Y.trans G₂⟩
  have ZZ : z x≤(Uz l:ℝ) := sqrt_le_iff.mpr ⟨Uz',Z'.trans Z₂⟩
  have LX : (productLower c.lx l 1:ℝ)≤(c.lx:ℝ)*x := by
    unfold productLower
    split
    · rename_i H
      rw [Rat.cast_mul]
      exact mul_le_mul_of_nonneg_left hl (Rat.cast_nonneg.mpr H)
    · rename_i H
      rw [Rat.cast_mul,Rat.cast_one]
      exact mul_le_mul_of_nonpos_left x1 (Rat.cast_nonpos.mpr (le_of_not_ge H))
  have MM (a x u : ℝ) (X : 0≤x) (G : x≤u) : min 0 a*u≤a*x := by
    rcases le_total a 0 with H|H
    · rw [min_eq_right H]; exact mul_le_mul_of_nonpos_left G H
    · rw [min_eq_left H,zero_mul]; exact mul_nonneg H X
  have TR : ((0.00000040:ℚ):ℝ)<(tailOneLower l c:ℝ) := Rat.cast_lt.mpr P
  unfold tailOneLower at TR
  push_cast at TR
  unfold actualScore
  exact TR.trans_le (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add_left LX _)
    (MM (c.e:ℝ) (h x) (Ue l:ℝ) X0 X))
    (MM (c.f:ℝ) (f x) (Uf l:ℝ) (sqrt_nonneg _) F))
    (MM (c.g:ℝ) (g x) (Ug l:ℝ) (sqrt_nonneg _) G))
    (MM (c.z:ℝ) (z x) (Uz l:ℝ) (sqrt_nonneg _) ZZ))
def tailHighGram (l r : ℚ) (c : Coeff) : Bool := decide
  (0.9999≤l ∧ r≤1 ∧ 0≤c.e ∧ 0≤c.z ∧ 0≤c.g+0.3*min 0 c.f ∧
    0.00000040<c.k+productLower c.lx l 1)
theorem high_gram_sound (l r : ℚ) (c : Coeff) (H : tailHighGram l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.00000040:ℝ)<actualScore c x := by
  obtain ⟨L,R,ce,cz,C,P⟩ := of_decide_eq_true H
  have L' : (0.9999:ℝ)≤(l:ℝ) := by
    have H : ((0.9999:ℚ):ℝ)≤(l:ℝ) := Rat.cast_le.mpr L
    push_cast at H
    exact H
  have x0 : 0≤x := by linarith
  have R' : (r:ℝ)≤1 := by exact_mod_cast R
  have x1 := hr.trans R'
  have H := FranklV22YZAffineDiagonalTail.diag_very_high x ⟨L'.trans hl,x1⟩
  have HE : 0≤h (x*x) := by
    rw [FranklV22ShiftLateScalar.h_eq_bin]
    exact binEntropy_nonneg (mul_nonneg x0 x0)
      (by nlinarith only [mul_le_mul x1 x1 x0 (by norm_num : (0:ℝ)≤1)])
  have g0 : 0≤g x := sqrt_nonneg _
  have f0 : 0≤f x := sqrt_nonneg _
  have W : f x≤0.3*g x := by
    rw [f_eq]
    unfold g
    rw [pow_two]
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have HH := sq_sqrt HE
    rw [mul_pow,HH]
    nlinarith only [H,HE]
  have GF : (c.g:ℝ)*g x+(c.f:ℝ)*f x≥0 := by
    have C' : (0:ℝ)≤((c.g+0.3*min 0 c.f:ℚ):ℝ) := Rat.cast_nonneg.mpr C
    push_cast at C'
    rcases le_total (c.f:ℝ) 0 with E|E
    · rw [min_eq_right E] at C'
      have F := mul_le_mul_of_nonpos_left W E
      have M := mul_nonneg C' g0
      nlinarith only [F,M]
    · rw [min_eq_left E,mul_zero,add_zero] at C'
      exact add_nonneg (mul_nonneg C' g0) (mul_nonneg E f0)
  have LX : (productLower c.lx l 1:ℝ)≤(c.lx:ℝ)*x := by
    unfold productLower
    split
    · rename_i H
      rw [Rat.cast_mul]
      exact mul_le_mul_of_nonneg_left hl (Rat.cast_nonneg.mpr H)
    · rename_i H
      rw [Rat.cast_mul,Rat.cast_one]
      exact mul_le_mul_of_nonpos_left x1 (Rat.cast_nonpos.mpr (le_of_not_ge H))
  have TR : ((0.00000040:ℚ):ℝ)<((c.k+productLower c.lx l 1:ℚ):ℝ) := Rat.cast_lt.mpr P
  push_cast at TR
  have HE' : 0≤h x := by rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg x0 x1
  have ZE : 0≤(c.z:ℝ)*z x := mul_nonneg (Rat.cast_nonneg.mpr cz) (sqrt_nonneg _)
  have EH : 0≤(c.e:ℝ)*h x := mul_nonneg (Rat.cast_nonneg.mpr ce) HE'
  apply TR.trans_le
  unfold actualScore
  calc
    _ ≤ (c.k:ℝ)+(c.lx:ℝ)*x := add_le_add_left LX _
    _ ≤ (c.k:ℝ)+(c.lx:ℝ)*x+((c.e:ℝ)*h x+((c.g:ℝ)*g x+(c.f:ℝ)*f x)+(c.z:ℝ)*z x) :=
      le_add_of_nonneg_right (add_nonneg (add_nonneg EH GF) ZE)
    _ = _ := by ring
def fastRepair (l r : ℚ) (c : Coeff) : Bool := ((tailZero l r c || tailHighGram l r c) || tailOne l r c) || fast l r c
def verifyRepair : Nat→ℚ→ℚ→Coeff→Bool
  | 0,l,r,c => fastRepair l r c
  | n+1,l,r,c => if fastRepair l r c then true else
      verifyRepair n l ((l+r)/2) c && verifyRepair n ((l+r)/2) r c
theorem fast_repair_sound (l r : ℚ) (c : Coeff) (C : fastRepair l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.00000040:ℝ)<actualScore c x := by
  have H : ((tailZero l r c=true ∨ tailHighGram l r c=true) ∨ tailOne l r c=true) ∨ fast l r c=true := by simpa [fastRepair,Bool.or_eq_true] using C
  rcases H with ((h|h)|h)|h
  · exact tail_zero_sound l r c h x hl hr
  · exact high_gram_sound l r c h x hl hr
  · exact tail_one_sound l r c h x hl hr
  · exact fast_sound l r c h x hl hr
theorem verify_repair_sound (n : ℕ) (l r : ℚ) (c : Coeff) (C : verifyRepair n l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.00000040:ℝ)<actualScore c x := by
  induction n generalizing l r with
  | zero => exact fast_repair_sound l r c C x hl hr
  | succ n ih =>
    rw [verifyRepair] at C
    split at C
    · rename_i C'
      exact fast_repair_sound l r c C' x hl hr
    · rw [Bool.and_eq_true] at C
      by_cases H : x≤(((l+r)/2:ℚ):ℝ)
      · exact ih _ _ C.1 hl H
      · exact ih _ _ C.2 (le_of_not_ge H) hr
def rowRepair (n : ℕ) (p : Plane) : Bool :=
  (rowBands p).all (fun (l,r)=>verifyRepair n l r (coefficients p ((l+r)/2)))
set_option maxHeartbeats 0 in
theorem row_66_passes_native : (officialPackedRows.drop 66 |>.take 1).all (rowRepair 34)=true := by native_decide
#print axioms row_66_passes_native
theorem repaired_row_band (n : ℕ) (p : Plane) (hp : rowRepair n p=true)
    (l r : ℚ) (h : (l,r)∈rowBands p) (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) :
    (0.00000040:ℝ)<actualScore (coefficients p ((l+r)/2)) x :=
  verify_repair_sound n l r _ (List.all_eq_true.mp hp _ h) x hl hr

theorem repaired_row_66_real (p : Plane) (h66 : p∈(officialPackedRows.drop 66 |>.take 1))
    (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    (∃ t∈rowCuts p,(t:ℝ)=x ∧ (0.00000040:ℝ)<actualScore (coefficients p t) x) ∨
    (∃ l r : ℚ,(l,r)∈rowBands p ∧ (l:ℝ)≤x ∧ x≤(r:ℝ) ∧
      (0.00000040:ℝ)<actualScore (coefficients p ((l+r)/2)) x ∧
      ∀ t∈rowCuts p, ((t:ℝ)<x ↔ t<(l+r)/2) ∧ ((t:ℝ)≤x ↔ t≤(l+r)/2)) := by
  have hPacked : p∈officialPackedRows :=
    List.mem_of_mem_drop (List.mem_of_mem_take h66)
  exact entire_source_plane_from_bands p hPacked
    (repaired_row_band 34 p (List.all_eq_true.mp row_66_passes_native _ h66)) x hx
#print axioms repaired_row_66_real

end FranklV22YZEZeroTailRepair
