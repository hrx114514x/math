import Suite.PrattResumeEarlyRunTiltBounds
import Suite.PrattResumeHarmonicBudget
import Suite.PrattResumeEarlyLastLongWord

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

def prattEarlyRunSupport (w : ℝ) : Finset ℕ :=
    Finset.Icc 2 ⌊Real.exp (w^2)⌋₊

def prattEarlyRunTiny (w : ℝ) (m : ℕ) : Bool := decide ((m:ℝ)≤w^4)

def prattEarlyRunStepIn (w : ℝ) (Good : ℕ→Prop) (q m : ℕ) : Prop :=
    Good q ∧ (m*q+1).Prime ∧ w≤Real.log (q:ℝ) ∧ Real.log (q:ℝ)≤w^2 ∧
      Real.log (m:ℝ)<(Real.log (q:ℝ))^(3/4:ℝ)

def PrattEarlyIntermediateGate (Good : ℕ→Prop) : Prop :=
  ∀ q,Good q→q.Prime ∧
    ∀ A : Finset ℕ,
      (∀ m∈A,(m*q+1).Prime ∧ (Real.log (q:ℝ))^2<(m:ℝ) ∧
        Real.log (m:ℝ)<(Real.log (q:ℝ))^(3/4:ℝ)) →
      (∑ m∈A,1/(m:ℝ))≤2*(Real.log (q:ℝ))^(-(1/32:ℝ))

theorem pratt_early_run_support_harmonic_full (w : ℝ) :
    (∑ m∈prattEarlyRunSupport w,1/(m:ℝ))≤1+w^2 := by
  let L := ⌊Real.exp (w^2)⌋₊
  have hL1 : 1≤L := (Nat.le_floor_iff (Real.exp_nonneg _)).mpr
    (by push_cast; exact Real.one_le_exp (sq_nonneg _))
  have hL : 0<L := by omega
  have hS : prattEarlyRunSupport w⊆Finset.Icc 1 L := by
    intro m hm
    obtain ⟨hMl,hMu⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨(by omega),hMu⟩
  have hV := Real.log_le_log (by exact_mod_cast hL : (0:ℝ)<L)
    (Nat.floor_le (Real.exp_nonneg (w^2)))
  rw [Real.log_exp] at hV
  exact ((Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _=>by positivity)).trans
    (pratt_harmonic_upper L hL)).trans (add_le_add_left hV 1)

theorem pratt_early_run_support_harmonic_tiny (w : ℝ) (hw : 1≤w) (S : Finset ℕ)
    (hS : ∀ m∈S,0<m) :
    (∑ m∈S.filter (fun m=>prattEarlyRunTiny w m),1/(m:ℝ))≤1+4*Real.log w := by
  let L := ⌊w^4⌋₊
  have hw0 := zero_lt_one.trans_le hw
  have hL1 : 1≤L := (Nat.le_floor_iff (by positivity)).mpr
    (by push_cast; exact one_le_pow₀ hw)
  have hL : 0<L := by omega
  have H : (S.filter (fun m=>prattEarlyRunTiny w m))⊆Finset.Icc 1 L := by
    intro m hm
    obtain ⟨hmS,hmU⟩ := Finset.mem_filter.mp hm
    change decide ((m:ℝ)≤w^4)=true at hmU
    exact Finset.mem_Icc.mpr ⟨hS m hmS,(Nat.le_floor_iff (by positivity)).mpr (of_decide_eq_true hmU)⟩
  have hV := Real.log_le_log (by exact_mod_cast hL : (0:ℝ)<L)
    (Nat.floor_le (show 0≤w^4 by positivity))
  rw [Real.log_pow] at hV
  push_cast at hV
  exact ((Finset.sum_le_sum_of_subset_of_nonneg H (fun _ _ _=>by positivity)).trans
    (pratt_harmonic_upper L hL)).trans (add_le_add_left hV 1)

theorem pratt_early_tilt_multiplier_sum_split (S : Finset ℕ) (tiny : ℕ→Bool) (r : ℝ) :
    (∑ m∈S,prattEarlyTiltedMultiplier tiny r m)=
      (∑ m∈S.filter (fun m=>tiny m),1/(m:ℝ))+r*(∑ m∈S.filter (fun m=>!(tiny m)),1/(m:ℝ)) := by
  rw [Finset.mul_sum,Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  cases h : tiny m <;> simp [prattEarlyTiltedMultiplier,h,mul_comm]

/-- Uniform few-link penalized row and many-link boosted row on the
complete literal short multiplier support. -/
theorem pratt_early_short_tilted_rows (w : ℝ) (hw : Real.exp 1≤w)
    (Good : ℕ→Prop) (hG : PrattEarlyIntermediateGate Good) :
    let S := prattEarlyRunSupport w
    let tiny := prattEarlyRunTiny w
    let R := 8*Real.log w
    ((∑ m∈S,prattEarlyTiltedMultiplier tiny (w^2)⁻¹ m)≤R) ∧
    (∀ q, (∑ m∈S.filter (prattEarlyRunStepIn w Good q),
        prattEarlyTiltedMultiplier tiny (w^(1/64:ℝ)) m)≤R) := by
  dsimp only
  let S := prattEarlyRunSupport w
  let tiny := prattEarlyRunTiny w
  let T := fun q=>S.filter (prattEarlyRunStepIn w Good q)
  let R := 8*Real.log w
  have hw1 : 1≤w := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans hw
  have hw0 := zero_lt_one.trans_le hw1
  have hLog : 1≤Real.log w := (Real.le_log_iff_exp_le hw0).mpr hw
  have hSpos (m : ℕ) (hm : m∈S) : 0<m := (by decide : 0<2).trans_le (Finset.mem_Icc.mp hm).1
  have F := pratt_early_run_support_harmonic_full w
  have H := pratt_early_run_support_harmonic_tiny w hw1 S hSpos
  constructor
  · rw [pratt_early_tilt_multiplier_sum_split]
    have H' : (∑ m∈S.filter (fun m=>!(tiny m)),1/(m:ℝ))≤1+w^2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>by positivity)).trans F
    have hU := mul_le_mul_of_nonneg_left H' (by positivity : 0≤(w^2)⁻¹)
    have hE : (w^2)⁻¹*(1+w^2)=(w^2)⁻¹+1 := by
      field_simp [hw0.ne'] <;> ring
    rw [hE] at hU
    have hD : (w^2)⁻¹≤1 := (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ hw1)
    exact (add_le_add H hU).trans (by linarith only [hLog,hD])
  · intro q
    rw [pratt_early_tilt_multiplier_sum_split]
    have hTiny := pratt_early_run_support_harmonic_tiny w hw1 (T q)
      (fun m hm=>hSpos m (Finset.mem_filter.mp hm).1)
    let U := (T q).filter (fun m=>!(tiny m))
    have hNon : ∑ m∈U,1/(m:ℝ)≤2*w^(-(1/32:ℝ)) := by
      by_cases H : U=∅
      · rw [H,Finset.sum_empty]; positivity
      · obtain ⟨m,hm⟩ := Finset.nonempty_iff_ne_empty.mpr H
        have hGq := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
        have ⟨hg,hPrime,hwq,hqu,hLog⟩ := hGq
        refine ((hG q hg).2 U ?_).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hw0 hwq (by norm_num)) (by norm_num))
        intro n hn
        have hnStep := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
        have hnB := (Finset.mem_filter.mp hn).2
        have hStrict : w^4<(n:ℝ) := by
          change (!(decide ((n:ℝ)≤w^4)))=true at hnB
          simpa only [Bool.not_eq_true', decide_eq_false_iff_not,not_le] using hnB
        have hL : (Real.log (q:ℝ))^2≤w^4 := by
          exact (pow_le_pow_left₀ (hw0.le.trans hwq) hnStep.2.2.2.1 2).trans_eq (by ring)
        exact ⟨hnStep.2.1,hL.trans_lt hStrict,hnStep.2.2.2.2⟩
    have hH := mul_le_mul_of_nonneg_left hNon (Real.rpow_nonneg hw0.le (1/64:ℝ))
    have hEq : w^(1/64:ℝ)*(2*w^(-(1/32:ℝ)))=2*w^(-(1/64:ℝ)) := by
      rw [mul_left_comm,←Real.rpow_add hw0,show (1/64:ℝ)+ -(1/32:ℝ)= -(1/64:ℝ) by norm_num]
    rw [hEq] at hH
    have hR : w^(-(1/64:ℝ))≤1 := Real.rpow_le_one_of_one_le_of_nonpos hw1 (by norm_num)
    exact (add_le_add hTiny hH).trans (by linarith only [hLog,hR])

#print axioms pratt_early_short_tilted_rows
end
end Pratt
