import Suite.PrattResumeLabelPrimeIntervalAny
import Suite.PrattResumeLabelCenteredInteriorGeometry
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

def prattLabelPrimePairLogBand (a b : ℝ) : Finset (ℕ×ℕ) :=
  ((prattLabelExpPrimeCut b)×ˢ(prattLabelExpPrimeCut b)).filter
    (fun z=>a<Real.log (z.1:ℝ)+Real.log (z.2:ℝ) ∧ Real.log (z.1:ℝ)+Real.log (z.2:ℝ)≤b)

theorem pratt_label_pair_log_interval :
    ∃ K : ℝ,0<K ∧ ∀ a b : ℝ,0≤b→a≤b →
      (∑ z∈prattLabelPrimePairLogBand a b,
        (Real.log (z.1:ℝ)/((z.1:ℝ)-1))*(Real.log (z.2:ℝ)/((z.2:ℝ)-1)))≤
        K*(1+b)*(1+b-a) := by
  obtain ⟨K,hK,HK⟩:=pratt_label_log_interval_any
  refine ⟨K^2,by positivity,?_⟩
  intro a b hb hab
  let P := prattLabelExpPrimeCut b
  let R (q : ℕ) := P.filter
    (fun r : ℕ=>a<Real.log (q:ℝ)+Real.log (r:ℝ) ∧ Real.log (q:ℝ)+Real.log (r:ℝ)≤b)
  let f (q : ℕ) := Real.log (q:ℝ)/((q:ℝ)-1)
  have hP (q : ℕ) (hq : q∈P) : q.Prime := (Finset.mem_filter.mp hq).2
  have hLog (q : ℕ) (hq : q∈P) :
      0<Real.log (q:ℝ) ∧ Real.log (q:ℝ)≤b := by
    have hp := hP q hq
    have hq₁ : (1:ℝ)<q := by exact_mod_cast hp.one_lt
    have hq₀ : 0<(q:ℝ) := by linarith
    have hU := (Nat.le_floor_iff (Real.exp_pos b).le).mp
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    exact ⟨Real.log_pos hq₁,(Real.log_le_log hq₀ hU).trans_eq (Real.log_exp b)⟩
  have hF (q : ℕ) (hq : q∈P) : 0≤f q := by
    have hq₁ : (1:ℝ)≤q := by exact_mod_cast (hP q hq).one_lt.le
    exact div_nonneg (hLog q hq).1.le (by linarith)
  have hOuter : (∑ q∈P,f q)≤K*(1+b) := by
    simpa only [sub_zero] using HK P 0 b hb (fun q hq=>⟨hP q hq,hLog q hq⟩)
  have hInner (q : ℕ) (hq : q∈P) : (∑ r∈R q,f r)≤K*(1+b-a) := by
    have hL := HK (R q) (a-Real.log (q:ℝ)) (b-Real.log (q:ℝ)) (by linarith)
      (fun r hr=>by
        obtain ⟨hr,h₁,h₂⟩:=Finset.mem_filter.mp hr
        exact ⟨hP r hr,by linarith,by linarith⟩)
    exact hL.trans_eq (by ring)
  change (∑ z∈prattLabelPrimePairLogBand a b,f z.1*f z.2)≤_
  unfold prattLabelPrimePairLogBand
  rw [Finset.sum_filter,Finset.sum_product]
  have hEq : (∑ q∈P,∑ r∈P,
    if a<Real.log (q:ℝ)+Real.log (r:ℝ)∧Real.log (q:ℝ)+Real.log (r:ℝ)≤b
      then f q*f r else 0) = ∑ q∈P,f q*∑ r∈R q,f r := by
    apply Finset.sum_congr rfl
    intro q hq
    unfold R
    rw [Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    split_ifs <;> simp
  rw [hEq]
  calc
    _ ≤ ∑ q∈P,f q*(K*(1+b-a)) := Finset.sum_le_sum
      (fun q hq=>mul_le_mul_of_nonneg_left (hInner q hq) (hF q hq))
    _ = (∑ q∈P,f q)*(K*(1+b-a)) := by rw [Finset.sum_mul]
    _ ≤ (K*(1+b))*(K*(1+b-a)) := mul_le_mul_of_nonneg_right hOuter
      (mul_nonneg hK.le (by linarith))
    _ = _ := by ring

#print axioms pratt_label_pair_log_interval
end
end Pratt
