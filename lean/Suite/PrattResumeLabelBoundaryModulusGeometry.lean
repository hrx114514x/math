import Mathlib.Tactic
import Mathlib.Data.Nat.Log

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1900000

def prattLabelBoundaryModuli (X i : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 (2*X)+1)).filter
    (fun j=>X≤4*((2:ℕ)^i)*((2:ℕ)^j) ∧ ((2:ℕ)^i)*((2:ℕ)^j)≤2*X)

theorem pratt_label_boundary_moduli_card (X i : ℕ) : (prattLabelBoundaryModuli X i).card≤4 := by
  let J := prattLabelBoundaryModuli X i
  let M := (2:ℕ)^i
  by_cases h : J.Nonempty
  · let j₀ := J.min' h
    have hj₀ : j₀∈J := Finset.min'_mem _ _
    have h₀ : X≤4*M*2^j₀ := (Finset.mem_filter.mp hj₀).2.1
    have hSub : J⊆Finset.Icc j₀ (j₀+3) := by
      intro j hj
      have hh := (Finset.mem_filter.mp hj).2.2
      change M*2^j≤2*X at hh
      have H : M*2^j≤M*2^(j₀+3) := by
        calc
          _ ≤ 2*X := hh
          _ ≤ 2*(4*M*2^j₀) := Nat.mul_le_mul_left _ h₀
          _ = _ := by rw [pow_add]; ring
      have hK : (2:ℕ)^j≤2^(j₀+3) := (Nat.le_of_mul_le_mul_left H (by unfold M; positivity))
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hj,(Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp hK⟩
    exact (Finset.card_le_card hSub).trans_eq (by rw [Nat.card_Icc]; omega)
  · have H : J=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    change J.card≤4
    rw [H,Finset.card_empty]
    omega

theorem pratt_label_actual_shell_bounds (q : ℕ) (hq : 1<q) :
    let i := Nat.log 2 (q-1)
    (2:ℕ)^i<q ∧ q≤2*(2:ℕ)^i := by
  let i := Nat.log 2 (q-1)
  have HL : (2:ℕ)^i≤q-1 := Nat.pow_log_le_self 2 (by omega)
  have HU : q-1<(2:ℕ)^(i+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) (q-1)
  rw [pow_succ, mul_comm _ (2:ℕ)] at HU
  change (2:ℕ)^i<q ∧ q≤2*(2:ℕ)^i
  omega

theorem pratt_label_actual_boundary_modulus (X p q m : ℕ)
    (hp : X<p) (hP : p≤2*X) (hq : 1<q) (hm : 1<m)
    (hEq : m*q=p-1) :
    let i := Nat.log 2 (m-1)
    let j := Nat.log 2 (q-1)
    j∈prattLabelBoundaryModuli X i ∧
      (2:ℕ)^j<q ∧ q≤2*2^j ∧ (2:ℕ)^i<m ∧ m≤2*2^i := by
  let i := Nat.log 2 (m-1)
  let j := Nat.log 2 (q-1)
  obtain ⟨hQ,hQ'⟩:=pratt_label_actual_shell_bounds q hq
  obtain ⟨hM,hM'⟩:=pratt_label_actual_shell_bounds m hm
  have hGeom₁ : X≤4*((2:ℕ)^i)*((2:ℕ)^j) := by
    calc
      _ ≤ m*q := by omega
      _ ≤ (2*(2:ℕ)^i)*(2*(2:ℕ)^j) := Nat.mul_le_mul hM' hQ'
      _ = _ := by ring
  have hGeom₂ : ((2:ℕ)^i)*((2:ℕ)^j)≤2*X := by
    calc
      _ ≤ m*q := Nat.mul_le_mul hM.le hQ.le
      _ ≤ _ := by omega
  have hj : j≤Nat.log 2 (2*X) := by
    apply Nat.le_log_of_pow_le (by decide : 1<2)
    exact (hQ.le.trans (Nat.le_mul_of_pos_left q (by omega : 0<m))).trans (by omega)
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hGeom₁,hGeom₂⟩,
    hQ,hQ',hM,hM'⟩

#print axioms pratt_label_boundary_moduli_card
#print axioms pratt_label_actual_boundary_modulus
end
end Pratt
