import Suite.PrattResumeScaleTilt

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1050000

def prattIndexSum (S : Finset ℕ) : ℕ→(List ℕ→ℝ)→ℝ
  | 0,F => F []
  | n+1,F => ∑ i∈S,prattIndexSum S n (fun is=>F (i::is))

theorem prattIndexSum_mono (S : Finset ℕ) (n : ℕ) (f g : List ℕ→ℝ)
    (h : ∀ is,is.length=n→f is≤g is) :
    prattIndexSum S n f≤prattIndexSum S n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
      rw [prattIndexSum,prattIndexSum]
      exact Finset.sum_le_sum (fun i _=>ih _ _ (fun is hs=>h (i::is) (by simp [hs])))

theorem prattIndexSum_const_mul (S : Finset ℕ) (n : ℕ) (f : List ℕ→ℝ) (C : ℝ) :
    prattIndexSum S n (fun is=>C*f is)=C*prattIndexSum S n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      rw [prattIndexSum,prattIndexSum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      exact ih (fun is=>f (i::is))

theorem prattIndexSum_drop_mass (S : Finset ℕ) (r : ℝ) (n i : ℕ) :
    prattIndexSum S n (fun is=>(r^2)^(adjacentScaleDrop (i::is))) =
      scaleDropWalkMass (fun _=>S) r n i := by
  induction n generalizing i with
  | zero => simp [prattIndexSum,adjacentScaleDrop,scaleDropWalkMass]
  | succ n ih =>
      rw [prattIndexSum,scaleDropWalkMass]
      apply Finset.sum_congr rfl
      intro j _
      simp only [adjacentScaleDrop,pow_add]
      rw [prattIndexSum_const_mul,ih]

theorem pratt_drop_walk_mass_cap_succ (S : ℕ→Finset ℕ) (r : ℝ) (hr : 0<r) (hr1 : r<1)
    (N : ℕ) (hS : ∀ i j,j ∈ S i → j≤N) (n i : ℕ) :
    scaleDropWalkMass S r (n+1) i≤(r^i/r^N)*(2/(1-r))^(n+1) := by
  rw [pratt_drop_walk_tilt S r hr]
  let D := (r^N)⁻¹
  have hD : 0≤D := by unfold D; positivity
  have Hterm : ∀ i,i≤N → (r^i)⁻¹≤D :=
    fun i hi=>inv_anti₀ (pow_pos hr _) (pow_le_pow_of_le_one hr.le hr1.le hi)
  have H :
      scaleWalkMassTerminal S r (fun j=>(r^j)⁻¹) (n+1) i ≤
        D*(2/(1-r))^(n+1) := by
    rw [scaleWalkMassTerminal,pow_succ]
    calc
      _ ≤ ∑ j∈S i,r^scaleJump i j*(D*(2/(1-r))^n) := by
        apply Finset.sum_le_sum
        intro j hj
        have H₁ := scaleWalkMassTerminal_cap S r hr.le (fun j=>(r^j)⁻¹) D hD N hS Hterm n j (hS i j hj)
        have H₂ := mul_le_mul_of_nonneg_left (scaleWalkMass_le S r hr.le hr1 n j) hD
        exact mul_le_mul_of_nonneg_left (H₁.trans H₂) (pow_nonneg hr.le _)
      _ ≤ (2/(1-r))*(D*(2/(1-r))^n) := by
        rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (scaleJump_row_bound (S i) r hr.le hr1 i)
          (mul_nonneg hD (pow_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr hr1.le)) _))
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left H (pow_nonneg hr.le _)).trans_eq (by unfold D; ring)

/-- Sum the actual negative-drop majorant over every permitted index
    sequence, for an arbitrary first scale. This is the key estimate both
    for ordinary tiny paths and those with a very large first multiplier. -/
theorem pratt_path_index_sum_bound
    (B : ℕ→Finset ℕ) (G : ℕ→Prop) [DecidablePred G]
    (W : ℕ→ℝ) (hW : ∀ m,0≤W m) (C : ℝ) (hC : 0≤C)
    (hOne : ∀ i n, G n → (∑ m∈(B i).filter (fun m=>G (m*n+1)),W m)≤C)
    (hTwo : ∀ i j n, G n →
      (∑ m∈(B i).filter (fun m=>G (m*n+1)),
        W m*(∑ h∈(B j).filter (fun h=>G (h*(m*n+1)+1)),W h)) ≤ C^2*((1:ℝ)/2)^(i-j))
    (i n N q : ℕ) (S : Finset ℕ) (hS : ∀ j∈S,j≤N) (hq : G q) :
    let r := Real.sqrt (Real.sqrt (1/2))
    prattIndexSum S (n+1) (fun is=>prattPathMass B G W (i::is) q) ≤
      C^(n+2)*(r^i/r^N)*(2/(1-r))^(n+1) := by
  let r := Real.sqrt (Real.sqrt (1/2))
  have hhalf : 0<(1/2:ℝ) := by norm_num
  have hs : 0<Real.sqrt (1/2) := Real.sqrt_pos.mpr hhalf
  have hr : 0<r := Real.sqrt_pos.mpr hs
  have hrs : r^2=Real.sqrt (1/2) := Real.sq_sqrt hs.le
  have hr₁ : r<1 := by
    have H : Real.sqrt (1/2)<1 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact (Real.sqrt_lt' (by norm_num)).mpr (by simpa using H)
  have HM :
      prattIndexSum S (n+1) (fun is=>prattPathMass B G W (i::is) q) ≤
      prattIndexSum S (n+1) (fun is=>C^(n+2)*(r^2)^(adjacentScaleDrop (i::is))) := by
    apply prattIndexSum_mono
    intro is hi
    have H := pratt_path_descent B G W hW C hC hOne hTwo (i::is) q hq
    simpa only [List.length_cons,hi,hrs,Nat.add_assoc] using H
  rw [prattIndexSum_const_mul,prattIndexSum_drop_mass] at HM
  refine HM.trans ?_
  have H := pratt_drop_walk_mass_cap_succ (fun _=>S) r hr hr₁ N (fun _ j hj=>hS j hj) n i
  exact (mul_le_mul_of_nonneg_left H (pow_nonneg hC _)).trans_eq (by ring)

#print axioms pratt_drop_walk_mass_cap_succ
#print axioms pratt_path_index_sum_bound
end
end Pratt
