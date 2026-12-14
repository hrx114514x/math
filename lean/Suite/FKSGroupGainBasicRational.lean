import Suite.FKSSamplingBasicConverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace FKS
open scoped BigOperators Matrix
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Rational normal equations on the actual tight rows extract rational
coordinates for the positive basic fractional solution. -/
theorem gain_positive_basic_rational (ed : E→Finset V) (x : E→ℝ)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hxp : ∀ e,0<x e) :
    ∃ q : E→ℚ, ∀ e,(q e:ℝ)=x e := by
  classical
  let R := activePlaneRow ed x
  letI : Fintype R := by unfold R activePlaneRow; infer_instance
  let A : Matrix R E ℝ := fun v e=>incidence ed v.1 e
  let Q : Matrix R E ℚ := fun v e=>if v.1∈ed e then 1 else 0
  let M : Matrix E E ℝ := Aᴴ*A
  let N : Matrix E E ℚ := Qᵀ*Q
  let a : R→ℝ := fun _=>1
  let b : R→ℚ := fun _=>1
  let c : E→ℝ := Aᴴ *ᵥ a
  let d : E→ℚ := Qᵀ *ᵥ b
  have hI := feasible_active_columns_independent ed x hx hxp
  have hKer (q : E→ℝ) (hq : A *ᵥ q=0) : q=0 := by
    have HE : (∑ e,q e • (fun v : R=>incidence ed v.1 e))=0 := by
      funext v
      have H := congrFun hq v
      simpa only [Matrix.mulVec,dotProduct,A,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,Pi.zero_apply] using H
    exact funext ((Fintype.linearIndependent_iff.mp hI) q HE)
  have hPD : M.PosDef := by
    refine ⟨Matrix.isHermitian_transpose_mul_self _,fun q hq=>?_⟩
    dsimp only [M]
    rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star]
    have HF : A *ᵥ q≠0 := fun H=>hq (hKer q H)
    obtain ⟨r,hr⟩ := Function.ne_iff.mp HF
    unfold dotProduct
    simp only [Pi.star_apply,star_trivial]
    exact Finset.sum_pos' (fun _ _=>mul_self_nonneg _) ⟨r,Finset.mem_univ _,mul_self_pos.mpr hr⟩
  have hdet : M.det≠0 := hPD.det_pos.ne'
  have hA : A=Q.map (Rat.castHom ℝ) := by
    ext i j
    by_cases H : i.1∈ed j <;> simp [A,Q,incidence,H]
  have hQ : Aᴴ=(Qᵀ).map (Rat.castHom ℝ) := by
    rw [hA]
    ext i j
    simp [Matrix.conjTranspose,Matrix.transpose,Matrix.map_apply]
  have hN : M=N.map (Rat.castHom ℝ) := by
    unfold M N
    rw [hQ,hA]
    ext i j
    exact (RingHom.map_matrix_mul Qᵀ Q i j (Rat.castHom ℝ)).symm
  have hD : c=(Rat.castHom ℝ) ∘ d := by
    unfold c d
    rw [hQ]
    funext i
    have ha : a=(Rat.castHom ℝ) ∘ b := by funext i; simp [a,b]
    rw [ha]
    exact (RingHom.map_mulVec (Rat.castHom ℝ) Qᵀ b i).symm
  have hdetN : N.det≠0 := by
    intro H
    apply hdet
    rw [hN]
    have Hmap : (N.map (Rat.castHom ℝ)).det=(N.det:ℝ) := (Rat.cast_det N).symm
    rw [Hmap,H,Rat.cast_zero]
  let q (e : E) : ℚ := Matrix.cramer N d e/N.det
  have hNq : N *ᵥ q=d := by
    have H : q=(N.det)⁻¹ • Matrix.cramer N d := by funext e; simp [q,div_eq_mul_inv,mul_comm]
    rw [H,Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul,inv_mul_cancel₀ hdetN,one_smul]
  have hMq : M *ᵥ (fun e=>(q e:ℝ))=c := by
    rw [hN,hD]
    funext e
    have H := (RingHom.map_mulVec (Rat.castHom ℝ) N q e).symm
    rw [hNq] at H
    exact H
  have hAx : A *ᵥ x=a := by
    funext v
    have H := v.2
    change (∑ e∈vertexRow ed v.1,x e)=1 at H
    unfold vertexRow at H
    rw [Finset.sum_filter] at H
    simpa [Matrix.mulVec,dotProduct,A,a,incidence,ite_mul] using H
  have hMx : M *ᵥ x=c := by unfold M c; rw [← Matrix.mulVec_mulVec,hAx]
  have hDiff : M *ᵥ ((fun e=>(q e:ℝ))-x)=0 := by rw [Matrix.mulVec_sub,hMq,hMx,sub_self]
  have HE : ((fun e=>(q e:ℝ))-x)=0 := by
    by_cases HH : ((fun e=>(q e:ℝ))-x)=0
    · exact HH
    · have H := hPD.2 _ HH
      rw [hDiff,dotProduct_zero] at H
      exact (lt_irrefl _ H).elim
  exact ⟨q,fun e=>sub_eq_zero.mp (congrFun HE e)⟩

#print axioms gain_positive_basic_rational
end
end FKS
