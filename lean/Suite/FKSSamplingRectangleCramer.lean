import Suite.FKSSamplingDeterminantBits
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace FKS
open scoped BigOperators Matrix
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4900000
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

/-- A consistent full-column-rank integer rectangle has an actual common
denominator and numerator bound, using its square Gram system. -/
theorem sampling_rectangle_cramer_bound (A : Matrix I E ℤ) (b : I→ℤ) (x : E→ℚ)
    (hA : ∀ i e, |A i e|≤1) (hb : ∀ i,|b i|≤1)
    (hInj : ∀ y : E→ℚ,(A.map (Int.castRingHom ℚ))*ᵥ y=0→y=0)
    (hx : (A.map (Int.castRingHom ℚ))*ᵥ x=(fun i=>(b i:ℚ))) :
    let B := ((Fintype.card E).factorial:ℤ)*(Fintype.card I:ℤ)^(Fintype.card E)
    ∃ (D : ℤ) (X : E→ℤ),0<D ∧ D≤B ∧
      (∀ e,|X e|≤B) ∧ ∀ e,x e=(X e:ℚ)/(D:ℚ) := by
  classical
  intro B
  let Q := A.map (Int.castRingHom ℚ)
  let M : Matrix E E ℤ := Aᵀ*A
  let N : Matrix E E ℚ := Qᵀ*Q
  let y : E→ℤ := Aᵀ *ᵥ b
  let z : E→ℚ := Qᵀ *ᵥ (fun i=>(b i:ℚ))
  have hN : N=M.map (Int.castRingHom ℚ) := by
    ext i j
    exact (RingHom.map_matrix_mul Aᵀ A i j (Int.castRingHom ℚ)).symm
  have hZ : z=(fun i=>(y i:ℚ)) := by
    funext i
    exact (RingHom.map_mulVec (Int.castRingHom ℚ) Aᵀ b i).symm
  have hKer (u : E→ℚ) (hu : N *ᵥ u=0) : u=0 := by
    have HH := congrArg (dotProduct u) hu
    change dotProduct u ((Qᵀ*Q)*ᵥu)=dotProduct u 0 at HH
    rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,dotProduct_zero] at HH
    apply hInj
    funext i
    change (Q*ᵥu) i=0
    have HH' : ∑ j,(Q*ᵥu) j*(Q*ᵥu) j=0 := HH
    have H := Finset.single_le_sum (fun j _=>mul_self_nonneg ((Q*ᵥu) j)) (Finset.mem_univ i)
    rw [HH'] at H
    exact mul_self_eq_zero.mp (le_antisymm H (mul_self_nonneg _))
  have hInject : Function.Injective N.mulVec := by
    intro u v H
    apply sub_eq_zero.mp
    apply hKer
    rw [Matrix.mulVec_sub,H,sub_self]
  have hDet : N.det≠0 :=
    ((Matrix.isUnit_iff_isUnit_det N).mp (Matrix.mulVec_injective_iff_isUnit.mp hInject)).ne_zero
  have hDetCast : (M.det:ℚ)=N.det := by rw [hN]; exact Int.cast_det M
  have hDetM : M.det≠0 := by
    intro h
    apply hDet
    rw [← hDetCast,h,Int.cast_zero]
  let a (e : E) := Matrix.cramer M y e
  have hC : N*ᵥ (fun e=>(a e:ℚ))=(M.det:ℚ) • z := by
    funext e
    rw [hN,hZ]
    have H := RingHom.map_mulVec (Int.castRingHom ℚ) M a e
    change (↑((M *ᵥ a) e):ℚ)=((M.map (Int.castRingHom ℚ))*ᵥ (fun i=>(a i:ℚ))) e at H
    rw [show M *ᵥ a=M.det • y from Matrix.mulVec_cramer M y] at H
    simpa [Pi.smul_apply,smul_eq_mul] using H.symm
  have hNX : N*ᵥx=z := by unfold N z; rw [← Matrix.mulVec_mulVec]; exact congrArg (Qᵀ *ᵥ ·) hx
  have hEq (e : E) : x e=(a e:ℚ)/(M.det:ℚ) := by
    let u (e : E) : ℚ := (a e:ℚ)/(M.det:ℚ)
    have hNS : N *ᵥ u=z := by
      have H : u=(M.det:ℚ)⁻¹ • (fun e=>(a e:ℚ)) := by
        funext e
        simp [u,div_eq_mul_inv,mul_comm]
      rw [H,Matrix.mulVec_smul,hC,smul_smul,inv_mul_cancel₀ (by exact_mod_cast hDetM),one_smul]
    exact congrFun (hInject (hNX.trans hNS.symm)) e
  have hMB (i j : E) : |M i j|≤(Fintype.card I:ℤ) := calc
    _ ≤ ∑ k : I,|A k i*A k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I,(1:ℤ) := Finset.sum_le_sum (fun k _=>by
      rw [abs_mul]
      simpa using mul_le_mul (hA k i) (hA k j) (abs_nonneg _) (by norm_num : (0:ℤ)≤1))
    _ = _ := by simp
  have hYB (i : E) : |y i|≤(Fintype.card I:ℤ) := calc
    _ ≤ ∑ k : I,|A k i*b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I,(1:ℤ) := Finset.sum_le_sum (fun k _=>by
      rw [abs_mul]
      simpa using mul_le_mul (hA k i) (hb k) (abs_nonneg _) (by norm_num : (0:ℤ)≤1))
    _ = _ := by simp
  obtain ⟨hB,hXB⟩ := sampling_cramer_bound M y (Fintype.card I) hMB hYB
  by_cases hp : 0<M.det
  · exact ⟨M.det,a,hp,(abs_of_pos hp ▸ hB),hXB,hEq⟩
  have hn : M.det<0 := lt_of_le_of_ne (le_of_not_gt hp) hDetM
  exact ⟨-M.det,-a,neg_pos.mpr hn,abs_of_neg hn ▸ hB,
    fun e=>by simpa using hXB e,fun e=>by simpa using hEq e⟩

#print axioms sampling_rectangle_cramer_bound
end FKS
