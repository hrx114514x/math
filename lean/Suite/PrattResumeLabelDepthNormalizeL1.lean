import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem pratt_label_depth_normalize_l1 {ι : Type*}
    (a b : ι→ℝ) (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i)
    (hA : Summable a) (hB : Summable b)
    (hS : 0<∑' i,a i) (hT : 0<∑' i,b i) :
    (∑' i,|a i/(∑' j,a j)-b i/(∑' j,b j)|)≤
      (2/(∑' j,b j))*(∑' i,|a i-b i|) := by
  let S := ∑' i,a i
  let T := ∑' i,b i
  let f (i : ι) := |a i-b i|
  let g (i : ι) := |a i/S-b i/T|
  let K := |1/S-1/T|
  have hf (i : ι) : f i≤a i+b i := by
    simpa only [f,abs_of_nonneg (ha i),abs_of_nonneg (hb i)] using abs_sub (a i) (b i)
  have hF : Summable f := Summable.of_nonneg_of_le (fun _=>abs_nonneg _) hf (hA.add hB)
  have hδ : |S-T|≤∑' i,f i := by
    rw [←hA.tsum_sub hB,←Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm hF
  have hPt (i : ι) : g i≤f i/T+K*a i := by
    have he : a i/S-b i/T=(a i-b i)/T+(1/S-1/T)*a i := by ring
    unfold g
    rw [he]
    refine (abs_add _ _).trans_eq ?_
    rw [abs_div,abs_of_pos hT,abs_mul,abs_of_nonneg (ha i)]
  have hM : Summable (fun i=>f i/T+K*a i) := (hF.div_const T).add (hA.mul_left K)
  have hG : Summable g := Summable.of_nonneg_of_le (fun _=>abs_nonneg _) hPt hM
  change (∑' i,g i)≤(2/T)*(∑' i,f i)
  refine (hG.tsum_le_tsum hPt hM).trans ?_
  rw [(hF.div_const T).tsum_add (hA.mul_left K),tsum_div_const,tsum_mul_left]
  change _+K*S≤_
  have hK : K*S=|S-T|/T := by
    unfold K
    rw [show 1/S-1/T=(T-S)/(S*T) by field_simp [hS.ne',hT.ne'] <;> ring,
      abs_div,abs_of_pos (mul_pos hS hT),abs_sub_comm S]
    field_simp [hS.ne',hT.ne']
    ring
  rw [hK]
  exact (add_le_add_left (div_le_div_of_nonneg_right hδ hT.le) _).trans_eq (by ring)

#print axioms pratt_label_depth_normalize_l1
end
end Pratt
