import Suite.PrattResumeGeometricAffineSieve
import Suite.PrattResumeAffineLossBounds
import Suite.PrattResumeAffineFinalArithmetic
import Suite.PrattResumeBaseModulus

namespace Pratt
open scoped BigOperators
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1000000

/-- The actual source lemma for k nonproportional affine prime forms:
    at most 2(Q/P₀)(10000 e^12 k log log Q/log Q)^k simultaneous prime
    values on each prescribed class modulo P₀. All analytic density and
    endpoint comparison steps are supplied by the verified finite sieve. -/
theorem pratt_manuscript_affine_forms (Q : ℕ) (a b : J→ℕ)
    (hQ : Real.exp (10000+Real.exp 2)≤(Q:ℝ))
    (hk : 0<Fintype.card J)
    (hkQ : 100000*(Fintype.card J:ℝ)*Real.log (Real.log (Q:ℝ))≤Real.log (Q:ℝ))
    (ha : ∀ i,0<a i)
    (hd : ∀ i j,i≠j → a i*b j≠a j*b i)
    (hCoeff : ∀ i,(a i:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧
      (b i:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3)) :
    let L := Real.log (Q:ℝ)
    let U := Real.log L
    let R := pratt_base_modulus L
    ∀ r : ZMod R,
      (∑ x ∈ Finset.range Q,
        if ((Q+1+x:ℕ):ZMod R)=r ∧ ∀ j,(a j*(Q+1+x)+b j).Prime then (1:ℤ) else 0 : ℤ) ≤
      2*((Q:ℝ)/(R:ℝ))*(((10000*Real.exp 12)*(Fintype.card J:ℝ)*U)/L)^Fintype.card J := by
  classical
  let L := Real.log (Q:ℝ)
  let U := Real.log L
  let R := pratt_base_modulus L
  let k := Fintype.card J
  let Y := ⌊L^6⌋₊
  let z := Real.exp (L/(32*(30*(k:ℝ)+1)))
  let Z := ⌈Real.exp (L/8)⌉₊
  let D := R*prattAffineDiscriminant a b
  let β := Real.log (D:ℝ)/((Y:ℝ)*Real.log (Y:ℝ))
  let v := Real.log ((⌊z⌋₊+1:ℕ):ℝ)
  let δ := ((10000*Real.exp 12)*(k:ℝ)*U)/L
  dsimp only
  intro r
  have hQp : 0<Q := (pratt_ap_large_Q_log_conditions Q hQ).1
  have hU : 2≤U := (pratt_ap_large_Q_log_conditions Q hQ).2.1
  have hUp : 0<U := by linarith
  have hK : (1:ℝ)≤k := by exact_mod_cast hk
  have hKp : (0:ℝ)≤k := by positivity
  have hkQ' : 100000*(k:ℝ)*U≤L := hkQ
  have hL : 65536≤L := by
    have HK : (2:ℝ)≤(k:ℝ)*U := by
      have H := mul_le_mul (show (1:ℝ)≤k from hK) hU (by norm_num) hKp
      simpa only [one_mul] using H
    nlinarith only [hkQ',HK]
  have hLp : 0<L := by linarith
  have hL1 : 1≤L := by linarith
  have hkL : (k:ℝ)≤L := by
    have H := mul_le_mul_of_nonneg_left (show (1:ℝ)≤100000*U by linarith) hKp
    nlinarith only [hkQ',H]
  have hRp : 0<R := pratt_base_modulus_pos L
  haveI : NeZero R := ⟨hRp.ne'⟩
  have hRreal : (0:ℝ)<R := by exact_mod_cast hRp
  have hRL := pratt_base_modulus_log L hL
  have hD : Real.log (D:ℝ)≤10*L^5 := pratt_affine_discriminant_scale L hL1 hkL R hRp hRL
    a b ha hd hCoeff
  have hβ : β≤1 := pratt_affine_beta_le_one L (by linarith) hU D hD
  obtain ⟨hY,hYk,hYz,hzQ,hZ,hV,hYL,hZE⟩ := pratt_affine_sieve_scales Q k hQ hk hkQ'
  change Real.exp ((4*(30*(k:ℝ))+4)*Real.log z)≤(Z:ℝ) at hZ
  have hDen : Real.exp ((4*((30*Fintype.card J:ℕ):ℝ)+4)*Real.log z)≤(Z:ℝ) := by
    simpa only [k,Nat.cast_mul,Nat.cast_ofNat] using hZ
  have HG := pratt_geometric_affine_sieve Y Z R Q (Q+1) z r a b hY hYk hYz hzQ hDen ha hd
  have hV' : L/(32*(30*(k:ℝ)+1))≤v := hV
  have hMr := pratt_affine_main_rate L U (Y:ℝ) v β k hLp hUp hk
    (show (1:ℝ)≤Y by exact_mod_cast (show 1≤Y from (by decide : 1≤2).trans hY))
    hYL hβ hV'
  have hEr := pratt_affine_endpoint_absorb L U (R:ℝ) k
    (by linarith) rfl hU hk hkQ' hRreal hRL
  rw [show Real.exp L=(Q:ℝ) from Real.exp_log (by exact_mod_cast hQp)] at hEr
  change (∑ x ∈ Finset.range Q,
        if ((Q+1+x:ℕ):ZMod R)=r ∧ ∀ j,(a j*(Q+1+x)+b j).Prime then (1:ℤ) else 0 : ℤ) ≤
      2*((Q:ℝ)/(R:ℝ))*δ^k
  refine HG.trans ?_
  have hMp := mul_le_mul_of_nonneg_left hMr (show 0≤(Q:ℝ)/(R:ℝ) by positivity)
  have hEp := hZE.trans hEr
  change ((Q:ℝ)/(R:ℝ))*Real.exp (4/3)*
      (((1+Real.log (Y:ℝ))*Real.exp (8+2*β))/v)^k+(Z:ℝ)^2 ≤ _
  calc
    _ = ((Q:ℝ)/(R:ℝ))*(Real.exp (4/3)*
      (((1+Real.log (Y:ℝ))*Real.exp (8+2*β))/v)^k)+(Z:ℝ)^2 := by ring
    _ ≤ ((Q:ℝ)/(R:ℝ))*δ^k+((Q:ℝ)/(R:ℝ))*δ^k := add_le_add hMp hEp
    _ = _ := by ring

#print axioms pratt_manuscript_affine_forms
end
end Pratt
