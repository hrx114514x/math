import Suite.FKSSamplingExecutableWalkGrid
import Suite.FKSSamplingActualMassBits
import Suite.FKSSamplingExecutableCircuitSize

namespace FKS

def samplingDetGridExponent (m v : ℕ) : ℕ := m^2+(v+1)*m

theorem sampling_det_grid_numeric_width (m v : ℕ) :
    (m.factorial:ℤ)*((max 1 v:ℕ):ℤ)^m≤(2:ℤ)^samplingDetGridExponent m v := by
  have hFact : (m.factorial:ℤ)≤(2:ℤ)^(m^2) := by
    have H : m.factorial≤2^(m^2) := calc
      _ ≤ m^m := Nat.factorial_le_pow _
      _ ≤ (2^m)^m := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=m)).le _
      _ = _ := by rw [← pow_mul,pow_two]
    exact_mod_cast H
  have hv : ((max 1 v:ℕ):ℤ)≤(2:ℤ)^(v+1) := by
    have H : max 1 v≤2^(v+1) :=
      (max_le (by omega) (by omega)).trans (Nat.lt_two_pow_self (n:=v+1)).le
    exact_mod_cast H
  unfold samplingDetGridExponent
  rw [pow_add,pow_mul]
  exact mul_le_mul hFact (pow_le_pow_left₀ (by positivity) hv _) (by positivity) (by positivity)

theorem sampling_walk_pivot_numeric_width (I E : Type) [Fintype I] [Fintype E] :
    let m := Fintype.card E
    let v := Fintype.card I
    samplingWalkPivotBound I E≤(2:ℤ)^(m+samplingDetGridExponent m v) := by
  intro m v
  have hM : (m:ℤ)≤(2:ℤ)^m := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le
  unfold samplingWalkPivotBound
  change max 1 ((m:ℤ)*((m.factorial:ℤ)*((max 1 v:ℕ):ℤ)^m))≤_
  apply max_le
  · exact one_le_pow₀ (by norm_num)
  · rw [pow_add]
    exact mul_le_mul hM (sampling_det_grid_numeric_width m v) (by positivity) (by positivity)

/-- Base-2 numeric envelope for the nested face walk and the partial
boundary dot-product bound derived from it. The exponent is a literal
polynomial in the input bit count and the two dimensions. -/
theorem sampling_nested_decomposition_numeric_width (V E : Type) [Fintype V] [Fintype E]
    (D : ℤ) (d : ℕ) (hD : 0<D) (hDw : D≤(2:ℤ)^d) :
    let m := Fintype.card E
    let v := Fintype.card V
    let p := d+m*samplingDetGridExponent m v
    let q := p+m*(m+samplingDetGridExponent m (m+v))
    let P := D*(samplingBasicDenominatorBound V E)^m
    let Q := P*(samplingWalkPivotBound (E⊕V) E)^m
    let T := (2*Q)^(m+1)
    P≤(2:ℤ)^p ∧ Q≤(2:ℤ)^q ∧ T≤(2:ℤ)^((q+1)*(m+1)) ∧
      (2*T)*T≤(2:ℤ)^(1+2*((q+1)*(m+1))) := by
  classical
  intro m v p q P Q T
  have hBasic : samplingBasicDenominatorBound V E≤(2:ℤ)^samplingDetGridExponent m v :=
    sampling_det_grid_numeric_width m v
  have hWalk : samplingWalkPivotBound (E⊕V) E≤(2:ℤ)^(m+samplingDetGridExponent m (m+v)) := by
    simpa only [Fintype.card_sum] using sampling_walk_pivot_numeric_width (E⊕V) E
  have hP : P≤(2:ℤ)^p := by
    unfold P p
    rw [pow_add,mul_comm m (samplingDetGridExponent m v),pow_mul]
    exact mul_le_mul hDw (pow_le_pow_left₀ ((by norm_num : (0:ℤ)≤1).trans
      (sampling_basic_denominator_bound_pos (V:=V) (E:=E))) hBasic _) (pow_nonneg ((by norm_num : (0:ℤ)≤1).trans
      (sampling_basic_denominator_bound_pos (V:=V) (E:=E))) _) (by positivity)
  have hWP : 1≤samplingWalkPivotBound (E⊕V) E := le_max_left _ _
  have hQ : Q≤(2:ℤ)^q := by
    unfold Q q
    rw [pow_add,mul_comm m (m+samplingDetGridExponent m (m+v)),pow_mul]
    exact mul_le_mul hP (pow_le_pow_left₀ ((by norm_num : (0:ℤ)≤1).trans hWP) hWalk _) (by positivity) (by positivity)
  have hQ0 : 0≤Q := by
    have hP0 : 0≤P := mul_nonneg hD.le (pow_nonneg ((by norm_num : (0:ℤ)≤1).trans
      (sampling_basic_denominator_bound_pos (V:=V) (E:=E))) _)
    exact mul_nonneg hP0 (pow_nonneg ((by norm_num : (0:ℤ)≤1).trans hWP) _)
  have hT : T≤(2:ℤ)^((q+1)*(m+1)) := by
    unfold T
    rw [pow_mul]
    apply pow_le_pow_left₀ (mul_nonneg (by norm_num) hQ0)
    rw [pow_succ,mul_comm ((2:ℤ)^q)]
    exact mul_le_mul_of_nonneg_left hQ (by norm_num)
  refine ⟨hP,hQ,hT,?_⟩
  have hT0 : 0≤T := pow_nonneg (mul_nonneg (by norm_num) hQ0) _
  rw [pow_add,pow_one,two_mul ((q+1)*(m+1)),pow_add,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num)) hT hT0 (by positivity)

#print axioms sampling_nested_decomposition_numeric_width
end FKS
