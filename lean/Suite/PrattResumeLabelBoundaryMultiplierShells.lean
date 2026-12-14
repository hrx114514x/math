import Suite.PrattResumeLabelBoundaryAggregateShells

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

def prattLabelBoundaryShellStart (B U : ℝ) : ℕ :=
  ⌈B*Real.log U/Real.log 2⌉₊

def prattLabelBoundaryShellEnd (U : ℝ) : ℕ :=
  ⌊2*Real.sqrt U/Real.log 2⌋₊

theorem pratt_label_boundary_shell_parameters (B U : ℝ) (hU : 2≤U) :
    let N := prattLabelBoundaryShellStart B U
    let M := prattLabelBoundaryShellEnd U
    B*Real.log U≤(N:ℝ)*Real.log 2 ∧
      ((M-N:ℕ):ℝ)≤(2/Real.log 2+1)*Real.sqrt U ∧
      ∀ i∈prattLabelBoundaryShells N M,(i:ℝ)*Real.log 2≤2*Real.sqrt U := by
  dsimp only
  let L := Real.log 2
  let N := prattLabelBoundaryShellStart B U
  let M := prattLabelBoundaryShellEnd U
  have hL : 0<L := Real.log_pos (by norm_num)
  have hSqrt : 0≤Real.sqrt U := Real.sqrt_nonneg _
  have hF : (M:ℝ)≤2*Real.sqrt U/L := Nat.floor_le (by positivity)
  refine ⟨(div_le_iff₀ hL).mp (Nat.le_ceil _),?_,?_⟩
  · have hM : ((M-N:ℕ):ℝ)≤M := by exact_mod_cast Nat.sub_le M N
    exact (hM.trans hF).trans (by
      have HH : 2*Real.sqrt U/L=(2/L)*Real.sqrt U := by ring
      rw [HH]
      nlinarith)
  · intro i hi
    obtain ⟨j,hj,HE⟩:=Finset.mem_image.mp hi
    rw [←HE]
    have H : (j+1:ℕ)≤M := Nat.succ_le_of_lt (Finset.mem_Ico.mp hj).2
    exact (le_div_iff₀ hL).mp ((show ((j+1:ℕ):ℝ)≤M by exact_mod_cast H).trans hF)

theorem pratt_label_boundary_actual_multiplier_in_shells (B U : ℝ) (hU : 2≤U) (hB : 0≤B)
    (m : ℕ) (hm : 1<m) (hmL : U^(B+2)<(m:ℝ)) (hmU : (m:ℝ)≤2*Real.exp (Real.sqrt U)) :
    Nat.log 2 (m-1)∈prattLabelBoundaryShells (prattLabelBoundaryShellStart B U)
      (prattLabelBoundaryShellEnd U) := by
  let L := Real.log 2
  let i := Nat.log 2 (m-1)
  let Q := (2:ℕ)^i
  let N := prattLabelBoundaryShellStart B U
  let M := prattLabelBoundaryShellEnd U
  have hU₀ : 0<U := by linarith
  have hL : 0<L := Real.log_pos (by norm_num)
  have hLogU : L≤Real.log U := Real.log_le_log (by norm_num) hU
  have hL₁ : L≤1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hS : 1≤Real.sqrt U := (Real.le_sqrt (by norm_num) hU₀.le).mpr (by nlinarith)
  have hm₀ : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
  have hQ₀ : (0:ℝ)<Q := by unfold Q; positivity
  have hQLog : Real.log (Q:ℝ)=(i:ℝ)*L := by unfold Q L; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  obtain ⟨hQ,hQ'⟩:=pratt_label_actual_shell_bounds m hm
  change Q<m at hQ
  change m≤2*Q at hQ'
  have HG₁ : (B+2)*Real.log U<Real.log (m:ℝ) := by
    have H := Real.log_lt_log (Real.rpow_pos_of_pos hU₀ _) hmL
    rwa [Real.log_rpow hU₀] at H
  have HG₂ : Real.log (m:ℝ)≤L+(i:ℝ)*L := by
    have H := Real.log_le_log hm₀ (by exact_mod_cast hQ' : (m:ℝ)≤2*(Q:ℝ))
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hQ₀.ne',hQLog] at H
    exact H
  have HG₃ : (i:ℝ)*L≤2*Real.sqrt U := by
    have H := Real.log_le_log hQ₀ (by exact_mod_cast hQ.le : (Q:ℝ)≤m)
    rw [hQLog] at H
    have HH := Real.log_le_log hm₀ hmU
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.exp_pos _).ne',Real.log_exp] at HH
    linarith
  have hN₀ : B*Real.log U+L<(i:ℝ)*L := by nlinarith
  have hi : 0 < i := by
    have hPos : 0<(i:ℝ)*L := (add_pos_of_nonneg_of_pos (mul_nonneg hB (hL.le.trans hLogU)) hL).trans hN₀
    by_contra! hn
    have HI : i=0 := by omega
    simp [HI] at hPos
  have hN : N ≤ i - 1 := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hL).mpr
    rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one]
    linarith
  have hM : i≤M := Nat.le_floor ((le_div_iff₀ hL).mpr HG₃)
  exact Finset.mem_image.mpr ⟨i-1,Finset.mem_Ico.mpr ⟨hN,by omega⟩,Nat.sub_add_cancel (by omega)⟩

#print axioms pratt_label_boundary_actual_multiplier_in_shells
end
end Pratt
