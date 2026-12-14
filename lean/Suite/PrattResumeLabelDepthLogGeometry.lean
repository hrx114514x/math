import Suite.PrattResumeLabelCenteredInteriorModel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace Pratt
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1900000

theorem pratt_label_depth_log_geometry (N₀ : ℕ) :
    ∀ᶠ u : ℝ in atTop, 16≤u ∧ ∀ X : ℕ, ⌈Real.exp u/u^4⌉₊≤X → 2*X≤⌊Real.exp u⌋₊ →
      let U := Real.log (X:ℝ)
      let a := U-Real.sqrt U
      N₀≤X ∧ 0<X ∧ u/2≤U ∧ U≤u ∧ 0≤a ∧ a≤u ∧ u-a≤2*Real.sqrt u ∧
        prattLabelInteriorNatCut X=⌊Real.exp a⌋₊ := by
  have hL := (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).bound (by norm_num : (0:ℝ)<1/4)
  have hE := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 1 (by norm_num)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hL,hE,eventually_ge_atTop (max 16 (N₀:ℝ))] with u hL hE hU
  have h₁ : 16≤u := (le_max_left _ _).trans hU
  have hN₀ : (N₀:ℝ)≤u := (le_max_right _ _).trans hU
  have hu : 0<u := by linarith
  have hLog₀ : 0≤Real.log u := Real.log_nonneg (by linarith)
  have hLg : Real.log u≤(1/4)*Real.sqrt u := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hLog₀,abs_of_nonneg (Real.rpow_nonneg hu.le _),
      Real.sqrt_eq_rpow] using hL
  have hS : Real.sqrt u≤u/2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith,by nlinarith only [mul_nonneg hu.le (show 0≤u-4 by linarith)]⟩
  let y := Real.exp u/u^4
  have hy₀ : 0<y := by unfold y; positivity
  have hy : u≤y := by
    change u^(5:ℝ)*Real.exp (-1*u)<1 at hE
    rw [show u^(5:ℝ)=u^5 by exact Real.rpow_natCast u 5,neg_mul,one_mul,Real.exp_neg] at hE
    unfold y
    apply (le_div_iff₀ (by positivity : 0<u^4)).mpr
    have h := (mul_lt_mul_right (Real.exp_pos u)).mpr hE
    have hE₀ := (Real.exp_pos u).ne'
    rw [mul_assoc,inv_mul_cancel₀ hE₀,mul_one,one_mul] at h
    exact (by simpa [pow_succ,mul_comm] using h.le)
  refine ⟨h₁,?_⟩
  intro X hX hNX U a
  have hX₀ : 0<(X:ℝ) := hy₀.trans_le ((Nat.le_ceil y).trans (Nat.cast_le.mpr hX))
  have hX' : 0<X := by exact_mod_cast hX₀
  have hN : N₀≤X := by
    exact_mod_cast hN₀.trans (hy.trans ((Nat.le_ceil y).trans (Nat.cast_le.mpr hX)))
  have hlog : Real.log y≤U := Real.log_le_log hy₀ ((Nat.le_ceil y).trans (Nat.cast_le.mpr hX))
  have he : Real.log y=u-4*Real.log u := by
    unfold y
    rw [Real.log_div (Real.exp_pos _).ne' (pow_pos hu 4).ne',Real.log_exp,Real.log_pow]
    norm_num
  rw [he] at hlog
  have hUa : u/2≤U := by linarith
  have hUb : U≤u := by
    change Real.log (X:ℝ)≤u
    have h := (Nat.le_floor_iff (Real.exp_pos _).le).mp (show X≤⌊Real.exp u⌋₊ by omega)
    exact (Real.log_le_log hX₀ h).trans_eq (Real.log_exp u)
  have hU₀ : 0<U := by linarith
  have hS₂ : Real.sqrt U≤U := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hU₀.le,?_⟩
    nlinarith only [mul_nonneg hU₀.le (show 0≤U-1 by linarith)]
  have hS₃ : Real.sqrt U≤Real.sqrt u := Real.sqrt_le_sqrt hUb
  refine ⟨hN,hX',hUa,hUb,?_ ,?_ ,?_ ,?_⟩
  · dsimp [a]; linarith
  · dsimp [a]; linarith [Real.sqrt_nonneg U]
  · dsimp [a]; linarith
  · unfold prattLabelInteriorNatCut
    congr 1
    change (X:ℝ)*Real.exp (-Real.sqrt U)=Real.exp (U-Real.sqrt U)
    rw [show U-Real.sqrt U=U+ -Real.sqrt U by ring,Real.exp_add]
    rw [show Real.exp U=(X:ℝ) from Real.exp_log hX₀]

#print axioms pratt_label_depth_log_geometry
end
end Pratt
