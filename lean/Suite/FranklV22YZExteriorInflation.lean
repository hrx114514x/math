import Suite.FranklV22YZExteriorGram
import Suite.FranklV22YZFeatureTransfer
open scoped BigOperators
namespace FranklV22YZExteriorInflation
open Finset FranklV22ShiftEntropyConcave FranklV22YZExteriorGram
variable {J : Type*} [Fintype J]
noncomputable def inflateRate (x : J→ℝ) : Option J→ℝ
  | none => 1
  | some i => x i
noncomputable def inflateWeight (p : J→ℝ) (l : ℝ) : Option J→ℝ
  | none => 1-l
  | some i => l*p i
theorem inflate_integral (p x : J→ℝ) (l : ℝ) (f : ℝ→ℝ) :
    (∑ o,inflateWeight p l o * f (inflateRate x o)) =
      (1-l)*f 1+l*(∑ i,p i*f (x i)) := by
  rw [Fintype.sum_option]
  simp only [inflateWeight,inflateRate,Finset.mul_sum,mul_assoc]
theorem debit_one_left (x : ℝ) : D 1 x=0 := by simp [D,h]
theorem debit_one_right (x : ℝ) : D x 1=0 := by simp [D,h]
theorem inflated_debit (p x : J→ℝ) (l : ℝ) :
    (∑ i,∑ j,inflateWeight p l i*inflateWeight p l j*
      D (inflateRate x i) (inflateRate x j)) =
    l^2*(∑ i,∑ j,p i*p j*D (x i) (x j)) := by
  rw [Fintype.sum_option]
  simp only [inflateRate,debit_one_left, mul_zero,Finset.sum_const_zero,zero_add]
  simp_rw [Fintype.sum_option]
  simp only [inflateRate,inflateWeight,debit_one_right,mul_zero,zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring
noncomputable def gateSq (u v a : ℝ) : ℝ := u^2+v^2/(1-a)
theorem fixed_gate_inflation (u v a l : ℝ) (hl : 0≤l) (hl1 : l≤1) :
    gateSq (l*u) (l*v) (1-l+l*a) ≤ l*gateSq u v a := by
  unfold gateSq
  have he : 1-(1-l+l*a)=l*(1-a) := by ring
  rw [he]
  by_cases h0 : l=0
  · simp [h0]
  have HH : (l*v)^2/(l*(1-a))=l*(v^2/(1-a)) := by
    by_cases ha : 1-a=0
    · simp [ha]
    · field_simp [h0,ha]
      ring
  rw [HH]
  have H := mul_nonneg (sq_nonneg u) (mul_nonneg hl (sub_nonneg.mpr hl1))
  nlinarith
theorem transported_gate_bound (p x : J→ℝ) (l c u v a oldGate : ℝ)
    (hl : 0<l) (hl1 : l≤1) (hc : 0≤c)
    (hG : gateSq u v a≤oldGate)
    (hB : (∑ i,∑ j,inflateWeight p l i*inflateWeight p l j*
      D (inflateRate x i) (inflateRate x j)) ≤ c*gateSq (l*u) (l*v) (1-l+l*a)) :
    (∑ i,∑ j,p i*p j*D (x i) (x j)) ≤ (c/l)*oldGate := by
  rw [inflated_debit] at hB
  have HH := (fixed_gate_inflation u v a l hl.le hl1).trans (mul_le_mul_of_nonneg_left hG hl.le)
  have HH' := hB.trans (mul_le_mul_of_nonneg_left HH hc)
  apply (le_of_mul_le_mul_left · (sq_pos_of_pos hl))
  convert HH' using 1
  field_simp [hl.ne']
  ring
open FranklV22YZFeatureTransfer
theorem actual_feature_ratio_after_inflation (p x : J→ℝ) (l : ℝ)
    (hl : 0<l) (hl1 : l≤1) (hw : ∀ i,0≤p i) (hx : ∀ i,x i∈Set.Icc 0 1)
    (hm : 0<∑ i,p i*x i) :
    (∑ i,p i*chi (x i))/(∑ i,p i*x i) ≤
      (∑ o,inflateWeight p l o*chi (inflateRate x o))/(∑ o,inflateWeight p l o*inflateRate x o) := by
  have hz : chi 0 = 0 := by unfold chi; simp [Real.binEntropy_zero]
  have H (y : ℝ) (hy : y∈Set.Icc 0 1) : chi y ≤ y*chi 1 := by
    have h := chi_convex.2 (show (1:ℝ)∈Set.Icc 0 1 by norm_num)
      (show (0:ℝ)∈Set.Icc 0 1 by norm_num) hy.1 (sub_nonneg.mpr hy.2) (by ring)
    simpa [smul_eq_mul,hz] using h
  have E := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (H (x i) (hx i)) (hw i))
  simp_rw [←mul_assoc,←sum_mul] at E
  rw [inflate_integral p x l chi]
  rw [show (∑ o,inflateWeight p l o*inflateRate x o) = (1-l)*1+l*(∑ i,p i*x i) from inflate_integral p x l id]
  rw [mul_one]
  have hpos := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hl1) (mul_pos hl hm)
  apply (div_le_div_iff₀ hm hpos).2
  have H' := mul_le_mul_of_nonneg_left E (sub_nonneg.mpr hl1)
  nlinarith only [H']
theorem actual_gate_moments (p x : J→ℝ) (g : ℝ→ℝ) (l t : ℝ) (ht : t≤1) (hg : g 1=0) :
    (∑ o,inflateWeight p l o*(if t ≤ inflateRate x o then g (inflateRate x o) else 0)) =
      l*(∑ i,p i*(if t ≤ x i then g (x i) else 0)) ∧
    (∑ o,inflateWeight p l o*(if inflateRate x o<t then g (inflateRate x o) else 0)) =
      l*(∑ i,p i*(if x i<t then g (x i) else 0)) ∧
    (∑ o,inflateWeight p l o*(if t ≤ inflateRate x o then inflateRate x o else 0)) =
      1-l+l*(∑ i,p i*(if t ≤ x i then x i else 0)) := by
  refine ⟨?_,?_,?_⟩
  · simpa [ht,hg] using inflate_integral p x l (fun x => if t ≤ x then g x else 0)
  · simpa [hg] using inflate_integral p x l (fun x => if x<t then g x else 0)
  · simpa [ht] using inflate_integral p x l (fun x => if t ≤ x then x else 0)
theorem literal_mean_floor (p x : J→ℝ) (m m₀ : ℝ) (hp : ∑ i,p i=1)
    (hm : ∑ i,p i*x i=m) (hm₀ : m≤m₀) (hm₁ : m₀<1) :
    let l := (1-m₀)/(1-m)
    0<l ∧ l≤1 ∧
    (∑ o,inflateWeight p l o)=1 ∧
    (∑ o,inflateWeight p l o*inflateRate x o)=m₀ ∧
    (∑ o,inflateWeight p l o*h (inflateRate x o))=l*(∑ i,p i*h (x i)) := by
  dsimp only
  let l := (1-m₀)/(1-m)
  have hpos : 0 < 1-m := sub_pos.mpr (hm₀.trans_lt hm₁)
  have hl : 0<l := div_pos (sub_pos.mpr hm₁) hpos
  have hl1 : l≤1 := (div_le_one hpos).mpr (by linarith)
  refine ⟨hl,hl1,?_,?_,?_⟩
  · simpa [hp] using inflate_integral p x l (fun _ => 1)
  · have H := inflate_integral p x l id
    simp only [id_eq,mul_one,hm] at H
    rw [H]
    unfold l
    field_simp [hpos.ne']
    ring
  · simpa [h] using inflate_integral p x l h
theorem original_global_multiplier_2 (m : ℝ) (hm : 0.6112 ≤ m) (hm1 : m < 1) :
    0.21576/((1-0.61135)/(1-m)) < 0.216 := by
  have h : 0.21576/((1-0.61135)/(1-m)) = 0.21576*(1-m)/(1-0.61135) := by
    rw [div_div_eq_mul_div]
  rw [h]
  apply (div_lt_iff₀ (by norm_num)).2
  linarith
theorem original_global_multiplier_F (m : ℝ) (hm : 0.6112 ≤ m) (hm1 : m < 1) :
    0.215668/((1-0.61128)/(1-m)) < 0.216 := by
  have h : 0.215668/((1-0.61128)/(1-m)) = 0.215668*(1-m)/(1-0.61128) := by
    rw [div_div_eq_mul_div]
  rw [h]
  apply (div_lt_iff₀ (by norm_num)).2
  linarith
end FranklV22YZExteriorInflation
#print axioms FranklV22YZExteriorInflation.inflated_debit
#print axioms FranklV22YZExteriorInflation.transported_gate_bound
#print axioms FranklV22YZExteriorInflation.actual_feature_ratio_after_inflation
#print axioms FranklV22YZExteriorInflation.actual_gate_moments
#print axioms FranklV22YZExteriorInflation.literal_mean_floor
#print axioms FranklV22YZExteriorInflation.original_global_multiplier_2
#print axioms FranklV22YZExteriorInflation.original_global_multiplier_F
