import Suite.PrattResumeIteratesSeedWeightedGrid
import Suite.PrattResumeIteratesSeedConeStep

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- True dyadic predecessor cells after rounding the first endpoint. -/
theorem pratt_seed_spread_integer_mesh_positions
    (N : ℕ) (b₀ a : ℝ) (hN : 2≤N) (hb₀ : 0<b₀) (hba : b₀<a) (ha : a<1)
    (hSmall : Real.log 2/Real.log (N:ℝ)≤a-b₀) :
    let V := Real.log (N:ℝ)
    let B := ⌈(N:ℝ)^b₀⌉₊
    let b := Real.log (B:ℝ)/V
    let h := Real.log 2/V
    let n := ⌊(a-b)/h⌋₊
    (N:ℝ)^b₀≤(B:ℝ) ∧
    ∀ i∈Finset.range n, let M := B*2^i
      (N:ℝ)^b₀≤(M:ℝ) ∧ M<N ∧
      b₀≤Real.log (2*(M:ℝ))/V ∧ Real.log (2*(M:ℝ))/V≤a := by
  dsimp only
  let V := Real.log (N:ℝ)
  let B := ⌈(N:ℝ)^b₀⌉₊
  let b := Real.log (B:ℝ)/V
  let h := Real.log 2/V
  let n := ⌊(a-b)/h⌋₊
  have hN' : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN0 := zero_lt_one.trans hN'
  have hV := Real.log_pos hN'
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hh := div_pos hl hV
  have hPow := Real.one_lt_rpow hN' hb₀
  have hC : (N:ℝ)^b₀≤(B:ℝ) := Nat.le_ceil _
  have hB' := hPow.trans_le hC
  have hB0 := zero_lt_one.trans hB'
  have hC2 : (B:ℝ)≤2*(N:ℝ)^b₀ := by
    have H := Nat.ceil_lt_add_one (Real.rpow_nonneg hN0.le b₀)
    linarith only [H,hPow]
  have hLogL := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hC
  have hLogR := Real.log_le_log hB0 hC2
  rw [Real.log_rpow hN0] at hLogL
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hN0 _).ne',Real.log_rpow hN0] at hLogR
  have hBL : b₀≤b := (le_div_iff₀ hV).mpr hLogL
  have hBR : b≤b₀+h := by
    apply (div_le_iff₀ hV).mpr
    dsimp only [h]
    rw [add_mul,div_mul_cancel₀ _ hV.ne']
    linarith only [hLogR]
  have hba' : b≤a := hBR.trans (by linarith only [hSmall])
  have hMesh : b+(n:ℝ)*h≤a := by
    have H := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hba') hh.le))
    change (n:ℝ)*h≤a-b at H
    linarith only [H]
  refine ⟨hC,?_⟩
  intro i hi
  let M := B*2^i
  have hBM : B≤M := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have hLow : (N:ℝ)^b₀≤(M:ℝ) := hC.trans (by exact_mod_cast hBM)
  have hM0 : (0:ℝ)<M := hB0.trans_le (by exact_mod_cast hBM)
  have hE : Real.log (2*(M:ℝ))/V=b+((i:ℝ)+1)*h := by
    dsimp only [M,b,h]
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul hB0.ne' (by positivity),Real.log_pow]
    ring
  have hni : (i:ℝ)+1≤n := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  have hUL : b₀≤Real.log (2*(M:ℝ))/V := by
    rw [hE]
    exact hBL.trans (le_add_of_nonneg_right (by positivity))
  have hUU : Real.log (2*(M:ℝ))/V≤a := by
    rw [hE]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right hni hh.le) _).trans hMesh
  have hMN : M<N := by
    have H : Real.log (2*(M:ℝ))<Real.log (N:ℝ) :=
      ((div_lt_iff₀ hV).mp (hUU.trans_lt ha)).trans_eq (one_mul _)
    have H' := (Real.log_lt_log_iff (by positivity) hN0).mp H
    exact_mod_cast (show (M:ℝ)<N by linarith)
  exact ⟨hLow,hMN,hUL,hUU⟩

theorem pratt_seed_spread_clock_error (Lη P : ℝ) (hη : 0<Lη) (hP : 1<P) :
    let e := Real.log (Real.log (2*P)/Real.log P)
    0≤e ∧ e≤Real.log 2/Real.log P ∧
    prattSeedConeClock Lη (2*P)=prattSeedConeClock Lη P+e := by
  dsimp only
  have hp := zero_lt_one.trans hP
  have hV := Real.log_pos hP
  have hL : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hLog : Real.log (2*P)=Real.log P+Real.log 2 := by
    rw [Real.log_mul (by norm_num) hp.ne',add_comm]
  have hR : 1≤Real.log (2*P)/Real.log P := (le_div_iff₀ hV).mpr (by rw [hLog]; linarith)
  have heq : Real.log (2*P)/Real.log P=1+Real.log 2/Real.log P := by rw [hLog,add_div,div_self hV.ne']
  refine ⟨Real.log_nonneg hR,?_,?_⟩
  · have H := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hR)
    linarith only [H,heq]
  · unfold prattSeedConeClock
    rw [←Real.log_mul (div_pos hV hη).ne' (zero_lt_one.trans_le hR).ne']
    congr 1
    field_simp [hV.ne',hη.ne'] <;> ring

#print axioms pratt_seed_spread_integer_mesh_positions
#print axioms pratt_seed_spread_clock_error
end
end Pratt
