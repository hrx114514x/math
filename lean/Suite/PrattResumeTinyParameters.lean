import Suite.PrattResumeTinyMomentArithmetic
import Mathlib.Data.Nat.Factorial.Basic

namespace Pratt
noncomputable section
set_option maxHeartbeats 1000000

theorem pratt_tiny_prefactor (L D : ℝ) (k : ℕ)
    (hL : 0<L) (hk : (k:ℝ)≤L) (hD : 0≤D) (hCap : 4*D^2≤L^2) :
    (4*L)^k*(k.factorial:ℝ)*D^(2*k)≤Real.exp (4*Real.log L*k) := by
  have HF : (k.factorial:ℝ)≤L^k := by
    have H : (k.factorial:ℝ)≤(k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    exact H.trans (pow_le_pow_left₀ (by positivity) hk k)
  calc
    _ ≤ (4*L)^k*L^k*D^(2*k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left HF (by positivity)) (by positivity)
    _ = (L^2*(4*D^2))^k := by
      rw [pow_mul,←mul_pow,←mul_pow]
      congr 1
      ring
    _ ≤ (L^2*L^2)^k := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hCap (sq_nonneg L)) _
    _ = _ := by
      rw [show L^2*L^2=L^4 by ring,←Real.rpow_natCast L 4]
      rw [Real.rpow_def_of_pos hL,←Real.exp_nat_mul]
      congr 1
      norm_num
      ring

theorem pratt_tiny_k_cutoff (L U δ : ℝ) (n : ℕ)
    (hL : 0<L) (hU : 1≤U) (hδ : 0<δ) (hδ₁ : δ≤1)
    (hCut : 2*U^2≤δ*L) (hN : (n:ℝ)≤13*U) :
    let k := ⌊δ*L/U^2⌋₊
    0<k ∧ (k:ℝ)≤L ∧ δ*L/(2*U)≤U*k ∧ ((n*k+1:ℕ):ℝ)*U/L≤14*δ := by
  dsimp only
  let x := δ*L/U^2
  let k := ⌊x⌋₊
  have hUp : 0<U := by linarith
  have hU2 : 0<U^2 := sq_pos_of_pos hUp
  have hx₂ : 2≤x := (le_div_iff₀ hU2).mpr hCut
  have Hk := Nat.floor_le (show 0≤x by linarith)
  have Hk' := Nat.lt_floor_add_one x
  have hHalf : x/2≤(k:ℝ) := by linarith only [hx₂,Hk']
  have hPos : 0<k := by exact_mod_cast (show (0:ℝ)<k by linarith only [hx₂,hHalf])
  have H₁ : 1≤U^2 := by nlinarith only [sq_nonneg (U-1),hU]
  have hUpper : x≤L := by
    unfold x
    apply (div_le_iff₀ hU2).mpr
    exact (mul_le_mul_of_nonneg_right hδ₁ hL.le).trans
      (by simpa only [one_mul,mul_one] using mul_le_mul_of_nonneg_left H₁ hL.le)
  have HXE : x*U^2=δ*L := div_mul_cancel₀ _ hU2.ne'
  have Hlow : δ*L/(2*U)≤U*k := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hUp)).mpr
    have HH := mul_le_mul_of_nonneg_right hHalf (show 0≤2*U^2 by positivity)
    have HE : x/2*(2*U^2)=x*U^2 := by ring
    rw [HE,HXE] at HH
    nlinarith only [HH]
  have Hup : (k:ℝ)*U^2≤δ*L := by
    have HH := mul_le_mul_of_nonneg_right Hk hU2.le
    rwa [HXE] at HH
  have HU : U≤δ*L := by nlinarith only [hCut,sq_nonneg (U-1),hU]
  have Hnu : (n:ℝ)*U*k≤13*δ*L := by
    have H := mul_le_mul_of_nonneg_right hN (show 0≤U*(k:ℝ) by positivity)
    nlinarith only [H,Hup]
  refine ⟨hPos,Hk.trans hUpper,Hlow,?_⟩
  apply (div_le_iff₀ hL).mpr
  change ((n*k+1:ℕ):ℝ)*U ≤ 14*δ*L
  push_cast
  nlinarith only [Hnu,HU]

#print axioms pratt_tiny_prefactor
#print axioms pratt_tiny_k_cutoff
end
end Pratt
