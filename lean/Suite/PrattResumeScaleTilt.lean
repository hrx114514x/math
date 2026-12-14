import Suite.PrattResumeScaleKernel
import Suite.PrattResumePathDescent

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def scaleWalkMassTerminal (S : ℕ→Finset ℕ) (r : ℝ) (T : ℕ→ℝ) : ℕ→ℕ→ℝ
  | 0,i => T i
  | n+1,i => ∑ j∈S i,r^scaleJump i j*scaleWalkMassTerminal S r T n j

def scaleDropWalkMass (S : ℕ→Finset ℕ) (r : ℝ) : ℕ→ℕ→ℝ
  | 0,_ => 1
  | n+1,i => ∑ j∈S i,(r^2)^(i-j)*scaleDropWalkMass S r n j

/-- Exact telescoping of the directional descent kernel into an absolute
    jump kernel with only an initial/final scale tilt. -/
theorem pratt_drop_kernel_tilt (r : ℝ) (hr : 0<r) (i j : ℕ) :
    (r^2)^(i-j) = (r^i/r^j)*r^scaleJump i j := by
  by_cases H : j ≤ i
  · have Hi : i=j+(i-j) := by omega
    have HJ : j-i=0 := Nat.sub_eq_zero_of_le H
    unfold scaleJump
    rw [HJ,add_zero]
    have hRP : r^i=r^j*r^(i-j) := by
      conv_lhs => rw [Hi]
      rw [pow_add]
    rw [hRP,mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne'),←pow_add,←pow_mul]
    congr 1
    omega
  · have Hi : i≤j := le_of_not_ge H
    have HJ : i-j=0 := Nat.sub_eq_zero_of_le Hi
    have hJ : j=i+(j-i) := by omega
    unfold scaleJump
    rw [HJ,zero_add,pow_zero,show r^j=r^i*r^(j-i) by
      conv_lhs => rw [hJ]
      rw [pow_add]]
    field_simp [pow_ne_zero _ hr.ne']

theorem pratt_drop_walk_tilt (S : ℕ→Finset ℕ) (r : ℝ) (hr : 0<r) (n i : ℕ) :
    scaleDropWalkMass S r n i =
      r^i*scaleWalkMassTerminal S r (fun j=>(r^j)⁻¹) n i := by
  induction n generalizing i with
  | zero => simp [scaleDropWalkMass,scaleWalkMassTerminal,pow_ne_zero _ hr.ne']
  | succ n ih =>
      rw [scaleDropWalkMass,scaleWalkMassTerminal,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [ih,pratt_drop_kernel_tilt r hr]
      field_simp [pow_ne_zero _ hr.ne']
      <;> ring

theorem scaleWalkMassTerminal_mono_const (S : ℕ→Finset ℕ) (r : ℝ) (hr : 0≤r)
    (T : ℕ→ℝ) (D : ℝ) (hD : ∀ i,T i≤D) (n i : ℕ) :
    scaleWalkMassTerminal S r T n i≤D*scaleWalkMass S r n i := by
  induction n generalizing i with
  | zero => simpa [scaleWalkMassTerminal,scaleWalkMass] using hD i
  | succ n ih =>
      rw [scaleWalkMassTerminal,scaleWalkMass,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      refine (mul_le_mul_of_nonneg_left (ih j) (pow_nonneg hr _)).trans_eq ?_
      ring

theorem scaleWalkMassTerminal_cap (S : ℕ→Finset ℕ) (r : ℝ) (hr : 0≤r)
    (T : ℕ→ℝ) (D : ℝ) (hD : 0≤D) (N : ℕ)
    (hS : ∀ i j,j ∈ S i → j≤N)
    (hTerm : ∀ i,i≤N → T i≤D) (n i : ℕ) (hi : i≤N) :
    scaleWalkMassTerminal S r T n i≤D*scaleWalkMass S r n i := by
  induction n generalizing i with
  | zero => simpa [scaleWalkMassTerminal,scaleWalkMass] using hTerm i hi
  | succ n ih =>
      rw [scaleWalkMassTerminal,scaleWalkMass,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      refine (mul_le_mul_of_nonneg_left (ih j (hS i j hj)) (pow_nonneg hr _)).trans_eq ?_
      ring

/-- Uniform mass for all prescribed-length descending paths whose
    terminal scale is bounded above, with the explicit initial-scale
    advantage used by the big-drop case. -/
theorem pratt_drop_walk_mass_cap (S : ℕ→Finset ℕ) (r : ℝ) (hr : 0<r) (hr1 : r<1)
    (N : ℕ) (hS : ∀ i j,j ∈ S i → j≤N)
    (n i : ℕ) (hi : i≤N) :
    scaleDropWalkMass S r n i≤(r^i/r^N)*(2/(1-r))^n := by
  rw [pratt_drop_walk_tilt S r hr]
  let D := (r^N)⁻¹
  have hD : 0≤D := by unfold D; positivity
  have H := scaleWalkMassTerminal_cap S r hr.le (fun j=>(r^j)⁻¹) D hD N hS
    (fun j hj => inv_anti₀ (pow_pos hr _) (pow_le_pow_of_le_one hr.le hr1.le hj))
    n i hi
  have HH := (mul_le_mul_of_nonneg_left H (pow_nonneg hr.le i)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (scaleWalkMass_le S r hr.le hr1 n i)
      hD) (pow_nonneg hr.le i))
  refine HH.trans_eq ?_
  unfold D
  ring

#print axioms pratt_drop_walk_tilt
#print axioms pratt_drop_walk_mass_cap
end
end Pratt
