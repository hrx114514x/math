import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- An absolute tail of power s gives summability after any
smaller nonnegative power d of the logarithmic coordinate. -/
theorem pratt_label_weighted_summable_of_tail
    {α : Type*} (f x : α→ℝ) (d s K : ℝ)
    (hf₀ : ∀ q,0≤f q) (hf : Summable f) (hx : ∀ q,0≤x q)
    (hd : 0≤d) (hds : d<s) (hK : 0≤K)
    (hTail : ∀ T : ℝ,1≤T → (∑' q,if T<x q then f q else 0)≤K*T^(-s)) :
    Summable (fun q=>f q*(x q)^d) := by
  classical
  let j (q : α) := Nat.log 2 ⌊max 1 (x q)⌋₊
  let S (i : ℕ) := {q : α | j q=i}
  let F (q : α) := f q*(x q)^d
  have hF₀ (q : α) : 0≤F q := mul_nonneg (hf₀ q) (Real.rpow_nonneg (hx q) _)
  have hPart : ∀ q : α,∃! i, q∈S i := by intro q; exact ⟨j q,rfl,fun _ H=>H.symm⟩
  have hBand (i : ℕ) (q : S i) :
      (2:ℝ)^i ≤ max 1 (x q.val) ∧ max 1 (x q.val)< (2:ℝ)^(i+1) := by
    have h := q.property
    change Nat.log 2 ⌊max 1 (x q.val)⌋₊=i at h
    have hp : 0<⌊max 1 (x q.val)⌋₊ := Nat.floor_pos.mpr (le_max_left _ _)
    constructor
    · have H := Nat.pow_log_le_self 2 hp.ne'
      rw [h] at H
      have H' : (2:ℝ)^i≤(⌊max 1 (x q.val)⌋₊:ℝ) := by exact_mod_cast H
      exact H'.trans (Nat.floor_le (by positivity))
    · have H := Nat.lt_pow_succ_log_self (by decide : 1<2) ⌊max 1 (x q.val)⌋₊
      rw [h] at H
      have H' : (⌊max 1 (x q.val)⌋₊:ℝ)+1≤(2:ℝ)^(i+1) := by exact_mod_cast (show _+1≤_ from H)
      exact (Nat.lt_floor_add_one _).trans_le H'
  have hdom (i : ℕ) (q : S i) : F q.val≤f q.val*(((2:ℝ)^(i+1))^d) := by
    unfold F
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx q.val)
      ((le_max_right 1 _).trans (hBand i q).2.le) hd) (hf₀ _)
  have hFi (i : ℕ) : Summable (fun q : S i=>F q.val) :=
    Summable.of_nonneg_of_le (fun q=>hF₀ q.val) (hdom i) ((hf.subtype (S i)).mul_right _)
  apply (summable_partition hF₀ hPart).mpr
  refine ⟨hFi,?_⟩
  let ρ := (2:ℝ)^(d-s)
  let C := K*(2:ℝ)^(2*d)
  have hρ₀ : 0≤ρ := Real.rpow_nonneg (by norm_num) _
  have hρ : ρ<1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : 1<(2:ℝ)) (sub_neg.mpr hds)
  have HG : Summable (fun i : ℕ=>C*ρ^i) := (summable_geometric_of_lt_one hρ₀ hρ).mul_left C
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_nonneg_of_le (g:=fun i : ℕ=>∑' q : S (i+1),F q.val)
    (fun i=>tsum_nonneg (fun q=>hF₀ q.val)) _ HG
  intro i
  let T := (2:ℝ)^i
  let A := ((2:ℝ)^(i+1+1))^d
  have hT : 1≤T := one_le_pow₀ (by norm_num)
  let G (q : α) := if T<x q then f q else 0
  have hG₀ (q : α) : 0≤G q := by unfold G; split <;> first | exact hf₀ _ | exact le_rfl
  have hG : Summable G := Summable.of_nonneg_of_le hG₀ (fun q=>by unfold G; split <;> first | exact hf₀ _ | exact le_rfl) hf
  have hGT (q : S (i+1)) : T<x q.val := by
    have H := (hBand (i+1) q).1
    rw [pow_succ] at H
    change T*2≤max 1 (x q.val) at H
    have HH : T<max 1 (x q.val) := by linarith
    exact (lt_max_iff.mp HH).resolve_left (not_lt_of_ge hT)
  have hDA (q : S (i+1)) : F q.val≤A*G q.val := by
    unfold G
    rw [if_pos (hGT q),mul_comm]
    exact hdom (i+1) q
  calc
    _ ≤ (∑' q : S (i+1), A*G q.val) :=
      (hFi (i+1)).tsum_le_tsum hDA ((hG.subtype _).mul_left _)
    _ = A*(∑' q : S (i+1), G q.val) := tsum_mul_left
    _ ≤ A*(∑' q, G q) := mul_le_mul_of_nonneg_left (Summable.tsum_subtype_le G _ hG₀ hG) (by positivity)
    _ ≤ A*(K*T^(-s)) := mul_le_mul_of_nonneg_left (hTail T hT) (by positivity)
    _ = C*ρ^i := by
      unfold A T C ρ
      rw [← Real.rpow_natCast_mul (by norm_num : 0≤(2:ℝ)) (i+1+1) d,
        ← Real.rpow_natCast_mul (by norm_num : 0≤(2:ℝ)) i (-s),
        ← Real.rpow_natCast ((2:ℝ)^(d-s)) i,
        ← Real.rpow_mul (by norm_num : 0≤(2:ℝ)) (d-s) (i:ℝ)] 
      calc
        _ = K * ((2:ℝ)^((↑(i+1+1):ℝ)*d) * (2:ℝ)^((i:ℝ)*(-s))) := by ring
        _ = K * ((2:ℝ)^(2*d) * (2:ℝ)^((d-s)*(i:ℝ))) := by
          rw [←Real.rpow_add (by norm_num : 0<(2:ℝ)),
            ←Real.rpow_add (by norm_num : 0<(2:ℝ))]
          congr 2
          push_cast
          ring
        _ = _ := by ring

#print axioms pratt_label_weighted_summable_of_tail
end
end Pratt
