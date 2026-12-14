import Suite.FranklV22YZLateRankConjugate
import Suite.FranklS31Directed
import Mathlib.Analysis.Convex.Deriv

namespace FranklS31RowOneRankDebit
open Real Set FranklV10MaskedConstants FranklV10MaskedCurvature FranklV10Coupling
open FranklS31Directed
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 9000

def sR : ℝ := 0.6112
def θR : ℝ := ((1/2:ℝ)-sR*sR)/(sR-sR*sR)-0.014
def rR : ℝ := 1-θR
def yR (v : ℝ) := sR*sR+v
def uR (v : ℝ) := θR*sR+rR*yR v
def kR : ℝ := entropySlope (yR 0)-entropySlope (uR 0)
def aR (v : ℝ) := FranklV22YZLateRankConjugate.adjustedRank v
def lR (v : ℝ) := FranklV22YZLateRankConjugate.slope v
def base : ℝ := sR*(1-sR)
def ref : ℝ := 0.05956

def sQ : ℚ := 0.6112
def θQ : ℚ := ((1/2:ℚ)-sQ*sQ)/(sQ-sQ*sQ)-0.014
def rQ : ℚ := 1-θQ
def yQ (v : ℚ) : ℚ := sQ*sQ+v
def uQ (v : ℚ) : ℚ := θQ*sQ+rQ*yQ v
def e (q : ℚ) := Expr.rat q
def entropyQ (x : ℚ) : Expr :=
  .sub (e 0) (.add (.mul (e x) (.ln (e x))) (.mul (e (1-x)) (.ln (e (1-x)))))
def slopeQ (x : ℚ) : Expr := .sub (.ln (e (1-x))) (.ln (e x))
def kQ : Expr := .sub (slopeQ (yQ 0)) (slopeQ (uQ 0))
def centerRank : Expr :=
  .add (.sub (.div (.sub (entropyQ (uQ 0.05956)) (entropyQ (uQ 0))) (e rQ))
    (.sub (entropyQ (yQ 0.05956)) (entropyQ (yQ 0)))) (.mul kQ (e 0.05956))
def centerSlope : Expr := .add (.sub (slopeQ (uQ 0.05956)) (slopeQ (yQ 0.05956))) kQ
def inputBox (_ : ℕ) : Box := Box.point 0

theorem exact_center_rank (ρ : ℕ→ℝ) : centerRank.real ρ=aR ref := by
  change centerRank.real ρ=(bitEntropy (uR ref)-bitEntropy (uR 0))/rR-
    (bitEntropy (yR ref)-bitEntropy (yR 0))+kR*ref
  norm_num [centerRank,entropyQ,slopeQ,kQ,e,Expr.real,yQ,uQ,sQ,θQ,rQ,
    bitEntropy,entropyTerm,entropySlope,yR,uR,sR,θR,rR,kR,ref,Rat.cast_ofScientific]
  <;> ring

theorem exact_center_slope (ρ : ℕ→ℝ) : centerSlope.real ρ=lR ref := by
  change centerSlope.real ρ=entropySlope (uR ref)-entropySlope (yR ref)+kR
  norm_num [centerSlope,slopeQ,kQ,e,Expr.real,yQ,uQ,sQ,θQ,rQ,
    entropySlope,yR,uR,sR,θR,rR,kR,ref,Rat.cast_ofScientific]
  <;> ring

theorem rank_center_check :
    (centerRank.interval inputBox).1=true ∧ 0.004019≤(centerRank.interval inputBox).2.lo := by
  decide +kernel

theorem slope_center_check :
    (centerSlope.interval inputBox).1=true ∧ 0.13293≤(centerSlope.interval inputBox).2.lo ∧
    (centerSlope.interval inputBox).2.hi≤0.13294 := by
  decide +kernel

theorem exact_center_enclosures : 0.004019≤aR ref ∧ 0.13293≤lR ref ∧ lR ref≤0.13294 := by
  have h (i : ℕ) : (inputBox i).Holds ((fun _ : ℕ=> (0:ℝ)) i) := by
    simpa [inputBox] using holds_point (0:ℚ)
  have ha := interval_sound centerRank _ inputBox h rank_center_check.1
  have hs := interval_sound centerSlope _ inputBox h slope_center_check.1
  rw [exact_center_rank] at ha
  rw [exact_center_slope] at hs
  refine ⟨?_,?_,?_⟩
  · simpa only [Rat.cast_ofScientific] using (Rat.cast_le.mpr rank_center_check.2).trans ha.1
  · simpa only [Rat.cast_ofScientific] using (Rat.cast_le.mpr slope_center_check.2.1).trans hs.1
  · simpa only [Rat.cast_ofScientific] using hs.2.trans (Rat.cast_le.mpr slope_center_check.2.2)

theorem rank_curvature_nonnegative {v : ℝ} (h : v∈Icc (0:ℝ) base) :
    0≤FranklV22YZLateRankConjugate.curv v := by
  have sr : sR∈Ioo (0:ℝ) 1 := by norm_num [sR]
  have rr : 0<rR := by norm_num [rR,θR,sR]
  have th : 0<θR := by norm_num [θR,sR]
  have Y : yR v ∈ Ioo (0:ℝ) 1 := by
    have U : yR v≤sR := by dsimp [yR,base] at h ⊢; nlinarith [h.2]
    exact ⟨by unfold yR; nlinarith [h.1,show sR*sR>0 by norm_num [sR]],U.trans_lt sr.2⟩
  have U : uR v∈Ioo (0:ℝ) 1 := by
    have E : 1-uR v=θR*(1-sR)+rR*(1-yR v) := by unfold uR rR;ring
    refine ⟨add_pos (mul_pos th sr.1) (mul_pos rr Y.1),sub_pos.mp ?_⟩
    rw [E]
    exact add_pos (mul_pos th (sub_pos.mpr sr.2)) (mul_pos rr (sub_pos.mpr Y.2))
  have hp : rR*(yR v*(1-yR v))≤uR v*(1-uR v) := by
    have E : uR v*(1-uR v)-rR*(yR v*(1-yR v)) =
      θR*sR*(1-sR)+θR*rR*(sR-yR v)^2 := by unfold uR rR;ring
    apply sub_nonneg.mp
    rw [E]
    exact add_nonneg (mul_nonneg (mul_nonneg th.le sr.1.le) (sub_nonneg.mpr sr.2.le))
      (mul_nonneg (mul_nonneg th.le rr.le) (sq_nonneg _))
  change 0≤1/(yR v*(1-yR v))-rR/(uR v*(1-uR v))
  apply sub_nonneg.mpr
  exact (div_le_div_iff₀ (mul_pos U.1 (sub_pos.mpr U.2)) (mul_pos Y.1 (sub_pos.mpr Y.2))).2 (by simpa using hp)

theorem adjusted_rank_is_convex : ConvexOn ℝ (Icc (0:ℝ) base) aR := by
  have Da (x : ℝ) (hx : x∈Icc (0:ℝ) base) : HasDerivAt aR (lR x) x :=
    FranklV22YZLateRankConjugate.adjustedRank_deriv hx
  have Ds (x : ℝ) (hx : x∈Icc (0:ℝ) base) :
      HasDerivAt lR (FranklV22YZLateRankConjugate.curv x) x :=
    FranklV22YZLateRankConjugate.slope_deriv hx
  have M : MonotoneOn lR (Icc (0:ℝ) base) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx=>(Ds x hx).continuousAt.continuousWithinAt
    · exact fun x hx=>(Ds x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(Ds x (interior_subset hx)).deriv]
      exact rank_curvature_nonnegative (interior_subset hx)
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · exact fun x hx=>(Da x hx).continuousAt.continuousWithinAt
  · exact fun x hx=>(Da x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [(Da x (interior_subset hx)).deriv,(Da y (interior_subset hy)).deriv]
    exact M (interior_subset hx) (interior_subset hy) hxy

theorem rank_center_supporting_line {v : ℝ} (hv : v∈Icc (0:ℝ) base) :
    aR ref+lR ref*(v-ref)≤aR v := by
  have href : ref∈Icc (0:ℝ) base := by norm_num [ref,base,sR]
  have dref : HasDerivAt aR (lR ref) ref := FranklV22YZLateRankConjugate.adjustedRank_deriv href
  rcases lt_trichotomy ref v with h | h | h
  · have L := adjusted_rank_is_convex.le_slope_of_hasDerivAt href hv h dref
    rw [slope_def_field] at L
    have T := (le_div_iff₀ (sub_pos.mpr h)).mp L
    linarith only [T]
  · simp [h]
  · have L := adjusted_rank_is_convex.slope_le_of_hasDerivAt hv href h dref
    rw [slope_def_field] at L
    have T := (div_le_iff₀ (sub_pos.mpr h)).mp L
    linarith only [T]

/-- An actual, conservative uniform upper bound on the original first
S31 .38880 slope conjugate. The real interval check is at one point;
the supporting line extends the result to the whole physical range. -/
theorem source_first_row_rank_linear_debit_bound {v : ℝ} (hv : v∈Icc (0:ℝ) base) :
    (2.12392:ℝ)*(0.1329314*v-aR v)≤0.0083 := by
  obtain ⟨ha,hl,hu⟩ := exact_center_enclosures
  have line := rank_center_supporting_line hv
  have ref0 : 0≤ref := by norm_num [ref]
  have refmax : ref≤0.24 := by norm_num [ref]
  have vhi : v≤0.24 := by exact hv.2.trans (by norm_num [base,sR])
  have big : (0.1329314-lR ref)*(v-ref)≤0.0000024 := by
    rcases le_total ref v with h | h
    · have B := mul_le_mul_of_nonneg_right
        (show 0.1329314-lR ref≤0.00001 by linarith only [hl]) (sub_nonneg.mpr h)
      linarith only [B,vhi,ref0]
    · have B := mul_le_mul_of_nonneg_right
        (show lR ref-0.1329314≤0.00001 by linarith only [hu]) (sub_nonneg.mpr h)
      have e : (lR ref-0.1329314)*(ref-v)=(0.1329314-lR ref)*(v-ref) := by ring
      rw [e] at B
      linarith only [B,refmax,hv.1]
  have g : 0.1329314*v-aR v≤0.1329314*ref-0.004019+0.0000024 := by
    have e : 0.1329314*v-(aR ref+lR ref*(v-ref))=
        0.1329314*ref-aR ref+(0.1329314-lR ref)*(v-ref) := by ring
    calc
      _ ≤ 0.1329314*v-(aR ref+lR ref*(v-ref)) := sub_le_sub_left line _
      _ = _ := e
      _ ≤ _ := by linarith only [ha,big]
  exact (mul_le_mul_of_nonneg_left g (by norm_num)).trans (by norm_num [ref])

end
end FranklS31RowOneRankDebit

#print axioms FranklS31RowOneRankDebit.source_first_row_rank_linear_debit_bound

