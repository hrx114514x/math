import Suite.PrattResumeLabelRootModelTrueBand
import Suite.PrattResumeLabelRootIntegralCompare

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

/-- The reciprocal-log model has the sharp tail main term from the
elementary verified Mertens estimate, with no prime number theorem. -/
theorem pratt_label_root_model_tail_main (Z : ℝ) (hZ : 1≤Z) :
    let T := ∑' q : ℕ,if Real.exp Z<(q:ℝ) then prattLabelRootModel q else 0
    |T-1/Z|≤(1+3*prattLabelMertensError)/Z^2 := by
  dsimp only
  let f (q : ℕ) := if Real.exp Z<(q:ℝ) then prattLabelRootModel q else 0
  let C := 3*prattLabelMertensError
  have hZ₀ : 0<Z := by linarith
  have hC : 0≤C := by unfold C; linarith [pratt_label_mertens_error_nonneg]
  have hf (q : ℕ) : 0≤f q := by
    unfold f
    split
    · exact pratt_label_root_model_nonneg q
    · exact le_rfl
  have hF (q : ℕ) : f q≤prattLabelRootModel q := by
    unfold f
    split
    · exact le_rfl
    · exact pratt_label_root_model_nonneg _
  have hSum : Summable f := Summable.of_nonneg_of_le hf hF pratt_label_root_model_summable
  let S (V : ℝ) := ((Finset.Icc 1 ⌊Real.exp V⌋₊).filter Nat.Prime).filter
    (fun q : ℕ=>Z<Real.log (q:ℝ))
  have hEq (V : ℝ) (q : ℕ) (hq : q∈S V) : f q=prattLabelRootModel q := by
    obtain ⟨hI,hqL⟩:=Finset.mem_filter.mp hq
    have hqP := (Finset.mem_filter.mp hI).2
    have hq₀ : (0:ℝ)<q := by exact_mod_cast hqP.pos
    unfold f
    rw [if_pos ((Real.exp_lt_exp.mpr hqL).trans_eq (Real.exp_log hq₀))]
  have hUpper : (∑' q,f q)≤1/Z+C/Z^2 := by
    apply hSum.tsum_le_of_sum_range_le
    intro n
    let V := Z+∑ q∈Finset.range n,|Real.log (q:ℝ)|
    have hV : Z≤V := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _=>abs_nonneg _))
    have HV (q : ℕ) (hq : q∈Finset.range n) : Real.log (q:ℝ)≤V :=
      (le_abs_self _).trans ((Finset.single_le_sum (s:=Finset.range n) (f:=fun q : ℕ=>|Real.log (q:ℝ)|)
        (fun _ _=>abs_nonneg _) hq).trans (le_add_of_nonneg_left hZ₀.le))
    have HD (q : ℕ) (hq : q∈Finset.range n) (hN : q∉S V) : f q=0 := by
      by_cases hp : q.Prime
      · have hq₀ : (0:ℝ)<q := by exact_mod_cast hp.pos
        by_cases H : Real.exp Z<(q:ℝ)
        · exfalso
          have HQ : (q:ℝ)≤Real.exp V :=
            (Real.exp_log hq₀).symm.le.trans (Real.exp_le_exp.mpr (HV q hq))
          exact hN (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨hp.pos,Nat.le_floor HQ⟩,hp⟩,by simpa only [Real.log_exp] using
              (Real.log_lt_log (Real.exp_pos _) H)⟩)
        · exact if_neg H
      · unfold f prattLabelRootModel
        rw [if_neg hp]
        split <;> rfl
    let R := (Finset.range n).filter (fun q=>q∈S V)
    have HE : (∑ q∈Finset.range n,f q)=∑ q∈R,f q := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hR
      exact HD q hq (fun H=>hR (Finset.mem_filter.mpr ⟨hq,H⟩))
    rw [HE]
    have hRS : R⊆S V := fun q hq=>(Finset.mem_filter.mp hq).2
    have H := Finset.sum_le_sum_of_subset_of_nonneg hRS (fun q _ _=>hf q)
    have HU := (abs_le.mp (pratt_label_root_model_true_band Z V hZ hV)).2
    change (∑ q∈S V,prattLabelRootModel q)-(1/Z-1/V)≤C/Z^2 at HU
    have HP : (∑ q∈S V,f q)=(∑ q∈S V,prattLabelRootModel q) :=
      Finset.sum_congr rfl (hEq V)
    exact H.trans (by rw [HP]; linarith only [HU,div_nonneg (by norm_num : (0:ℝ)≤1) (hZ₀.trans_le hV).le])
  have hV : Z≤Z^2 := by nlinarith only [mul_nonneg hZ₀.le (show 0≤Z-1 by linarith)]
  have H := hSum.sum_le_tsum (S (Z^2)) (fun q _=>hf q)
  have HE : (∑ q∈S (Z^2),f q)=(∑ q∈S (Z^2),prattLabelRootModel q) :=
    Finset.sum_congr rfl (hEq (Z^2))
  rw [HE] at H
  have HL := (abs_le.mp (pratt_label_root_model_true_band Z (Z^2) hZ hV)).1
  change -(C/Z^2)≤(∑ q∈S (Z^2),prattLabelRootModel q)-(1/Z-1/Z^2) at HL
  change |(∑' q,f q)-1/Z|≤(1+C)/Z^2
  apply abs_le.mpr
  rw [add_div]
  have HN : 0≤(1:ℝ)/Z^2 := by positivity
  exact ⟨by linarith only [H,HL],by linarith only [hUpper,HN]⟩

#print axioms pratt_label_root_model_tail_main
end
end Pratt
