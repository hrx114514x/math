import Suite.FKSSamplingGaussianActualCalls

namespace FKS
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000

/-- A scalar numerator/denominator width (base-two exponent) for all
values in one certified Gaussian call. -/
def samplingGaussianPolynomialWidth (rows cols ambient : ℕ) : ℕ :=
  let b := (cols+1)^2
  let c := ambient^2 + (rows+1)*ambient
  2+3*b+c+(ambient+1)*(1+b+c)

theorem sampling_gaussian_numeric_width (rows cols ambient : ℕ) :
    let B := ((cols+1).factorial:ℤ)
    let C := (ambient.factorial:ℤ)*((max 1 rows:ℕ):ℤ)^ambient
    let S := (2*(B*C))^(ambient+1)
    let W := (2:ℤ)^samplingGaussianPolynomialWidth rows cols ambient
    B≤W ∧ C≤W ∧ B*C≤W ∧ B*B≤W ∧ 2*(B*(B*B))≤W ∧
    S≤W ∧ S*B≤W ∧ 2*(C*(S*B))≤W := by
  intro B C S W
  let b := (cols+1)^2
  let c := ambient^2 + (rows+1)*ambient
  let s := (ambient+1)*(1+b+c)
  let w := 2+3*b+c+s
  have hb0 : 0≤B := by unfold B; positivity
  have hc0 : 0≤C := by unfold C; positivity
  have hs0 : 0≤S := by unfold S; positivity
  have hFactor (m : ℕ) : ((m.factorial:ℕ):ℤ)≤(2:ℤ)^(m^2) := by
    have H : m.factorial≤2^(m^2) := calc
      _ ≤ m^m := Nat.factorial_le_pow _
      _ ≤ (2^m)^m := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=m)).le _
      _ = _ := by rw [← pow_mul,pow_two]
    exact_mod_cast H
  have hb : B≤(2:ℤ)^b := hFactor (cols+1)
  have hRows : ((max 1 rows:ℕ):ℤ)≤(2:ℤ)^(rows+1) := by
    have H : max 1 rows≤2^(rows+1) :=
      (max_le (by omega) (by omega)).trans (Nat.lt_two_pow_self (n:=rows+1)).le
    exact_mod_cast H
  have hc : C≤(2:ℤ)^c := calc
    _ ≤ (2:ℤ)^(ambient^2)*((2:ℤ)^(rows+1))^ambient := by
      unfold C
      exact mul_le_mul (hFactor _) (pow_le_pow_left₀ (by positivity) hRows _) (by positivity) (by positivity)
    _ = _ := by unfold c; rw [← pow_mul,← pow_add]
  have hs : S≤(2:ℤ)^s := by
    unfold S s
    rw [mul_comm (ambient+1),pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [pow_add,pow_add,pow_one]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hb hc hc0 (by positivity)) (by norm_num)
  have hMono (a : ℕ) (h : a≤w) : (2:ℤ)^a≤W :=
    pow_le_pow_right₀ (by norm_num) h
  have hBB : B*B≤(2:ℤ)^(b+b) := by
    rw [pow_add]
    exact mul_le_mul hb hb hb0 (by positivity)
  refine ⟨hb.trans (hMono b (by unfold w; omega)),
    hc.trans (hMono c (by unfold w; omega)),?_,
    hBB.trans (hMono (b+b) (by unfold w; omega)),?_,
    hs.trans (hMono s (by unfold w; omega)),?_,?_⟩
  · apply le_trans _ (hMono (b+c) (by unfold w; omega))
    rw [pow_add]
    exact mul_le_mul hb hc hc0 (by positivity)
  · apply le_trans _ (hMono (1+b+(b+b)) (by unfold w; omega))
    rw [pow_add,pow_add,pow_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hb hBB (by positivity) (by positivity)) (by norm_num)
  · apply le_trans _ (hMono (s+b) (by unfold w; omega))
    rw [pow_add]
    exact mul_le_mul hs hb hb0 (by positivity)
  · apply le_trans _ (hMono (1+c+(s+b)) (by unfold w; omega))
    calc
      _ ≤ 2*((2:ℤ)^c*((2:ℤ)^s*(2:ℤ)^b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hc (mul_le_mul hs hb hb0 (by positivity))
          (by positivity) (by positivity)) (by norm_num)
      _ = _ := by simp only [pow_add,pow_one]; ring

#print axioms sampling_gaussian_numeric_width
end FKS
