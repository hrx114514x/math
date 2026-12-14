import Suite.Pratt

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2100000

def prattLabelModelStart (X d : ℕ) : ℕ := (X-1)/d+1
def prattLabelModelLength (X d : ℕ) : ℕ := (2*X-1)/d-(X-1)/d

/-- The actual strict-left dyadic affine interval, expressed as a shifted range. -/
theorem pratt_label_model_affine_interval (X d : ℕ) (hX : 0<X) (hd : 0<d) :
    ((Finset.Icc 1 (2*X)).filter (fun m=>X<d*m+1 ∧ d*m+1≤2*X)) =
      (Finset.range (prattLabelModelLength X d)).image (fun i=>prattLabelModelStart X d+i) := by
  classical
  let a := (X-1)/d
  let b := (2*X-1)/d
  have hab : a≤b := Nat.div_le_div_right (by omega)
  have hk (m : ℕ) : (X<d*m+1 ∧ d*m+1≤2*X) ↔ a<m ∧ m≤b := by
    have hx : X<d*m+1 ↔ a<m := by
      unfold a
      rw [Nat.div_lt_iff_lt_mul hd,Nat.mul_comm m d]
      omega
    have hy : d*m+1≤2*X ↔ m≤b := by
      unfold b
      rw [Nat.le_div_iff_mul_le hd,Nat.mul_comm m d]
      omega
    exact and_congr hx hy
  ext m
  rw [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨hm,H⟩
    obtain ⟨hl,hu⟩:=(hk m).mp H
    exact ⟨m-(a+1),Finset.mem_range.mpr (by change m-(a+1)<b-a; omega),
      by change a+1+(m-(a+1))=m; omega⟩
  · rintro ⟨i,hi,rfl⟩
    have hi' := Finset.mem_range.mp hi
    change i<b-a at hi'
    change a+1+i∈Finset.Icc 1 (2*X) ∧ _
    have H := (hk (a+1+i)).mpr ⟨by omega,by omega⟩
    have H' : a+1+i≤d*(a+1+i) := Nat.le_mul_of_pos_left _ hd
    have Ha : 1≤a+1+i := (Nat.le_add_left 1 a).trans (Nat.le_add_right _ _)
    have Hb : a+1+i≤2*X := H'.trans (Nat.le_of_lt (Nat.lt_of_succ_le H.2))
    exact ⟨Finset.mem_Icc.mpr ⟨Ha,Hb⟩,H⟩

theorem pratt_label_model_affine_interval_sum (X d : ℕ) (hX : 0<X) (hd : 0<d) (F : ℕ→ℝ) :
    (∑ m∈(Finset.Icc 1 (2*X)).filter (fun m=>X<d*m+1 ∧ d*m+1≤2*X),F m) =
      ∑ i∈Finset.range (prattLabelModelLength X d),F (prattLabelModelStart X d+i) := by
  rw [pratt_label_model_affine_interval X d hX hd,Finset.sum_image]
  intro a _ b _ E
  exact Nat.add_left_cancel E

private theorem pratt_label_nat_div_gap (X d : ℕ) (hd : 0<d) :
    0≤(X:ℝ)/d-(X/d:ℕ) ∧ (X:ℝ)/d-(X/d:ℕ)<1 := by
  have hDr : (0:ℝ)<d := by exact_mod_cast hd
  have hDmod : ((X%d:ℕ):ℝ)<d := by exact_mod_cast Nat.mod_lt X hd
  have E : (X:ℝ)/d-(X/d:ℕ)=((X%d:ℕ):ℝ)/d := by
    have H : (d:ℝ)*(X/d:ℕ)+(X%d:ℕ)=X := by exact_mod_cast Nat.div_add_mod X d
    field_simp [hDr.ne']
    nlinarith only [H]
  rw [E]
  exact ⟨by positivity,(div_lt_one hDr).mpr hDmod⟩

theorem pratt_label_model_affine_length_error (X d : ℕ) (hX : 0<X) (hd : 0<d) :
    |(prattLabelModelLength X d:ℝ)-(X:ℝ)/d|≤1 := by
  have ha := pratt_label_nat_div_gap (X-1) d hd
  have hb := pratt_label_nat_div_gap (2*X-1) d hd
  have hab : (X-1)/d≤(2*X-1)/d := Nat.div_le_div_right (by omega)
  unfold prattLabelModelLength
  rw [Nat.cast_sub hab]
  have E : (((2*X-1:ℕ):ℝ)/(d:ℝ))-((X-1:ℕ):ℝ)/(d:ℝ)=(X:ℝ)/d := by
    rw [Nat.cast_sub (by omega : 1≤2*X),Nat.cast_sub (by omega : 1≤X)]
    push_cast
    ring
  rw [←E]
  exact abs_le.mpr ⟨by linarith only [ha.1,hb.2],by linarith only [ha.2,hb.1]⟩

#print axioms pratt_label_model_affine_interval_sum
#print axioms pratt_label_model_affine_length_error
end
end Pratt
