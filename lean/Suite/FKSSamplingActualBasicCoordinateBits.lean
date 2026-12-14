import Suite.FKSSamplingDeterminantBits
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace FKS
open scoped BigOperators Matrix
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Actual basic coordinate witness with a shared positive integer
denominator and explicit numerator and denominator bounds. -/
theorem gain_actual_basic_coordinate_integer_bound (ed : E→Finset V) (x : E→ℝ)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hxp : ∀ e,0<x e) :
    let B := ((Fintype.card E).factorial:ℤ)*(Fintype.card V:ℤ)^(Fintype.card E)
    ∃ (d : ℤ) (a : E→ℤ), 0<d ∧ d≤B ∧
      (∀ e, |a e|≤B) ∧ ∀ e,(a e:ℝ)/(d:ℝ)=x e := by
  classical
  let R := activePlaneRow ed x
  letI : Fintype R := by unfold R activePlaneRow; infer_instance
  let A : Matrix R E ℝ := fun v e=>incidence ed v.1 e
  let Q : Matrix R E ℤ := fun v e=>if v.1∈ed e then 1 else 0
  let M : Matrix E E ℝ := Aᴴ*A
  let N : Matrix E E ℤ := Qᵀ*Q
  let a : R→ℝ := fun _=>1
  let b : R→ℤ := fun _=>1
  let c : E→ℝ := Aᴴ *ᵥ a
  let d : E→ℤ := Qᵀ *ᵥ b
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
  have hA : A=Q.map (Int.castRingHom ℝ) := by
    ext i j
    by_cases H : i.1∈ed j <;> simp [A,Q,incidence,H]
  have hQ : Aᴴ=(Qᵀ).map (Int.castRingHom ℝ) := by
    rw [hA]
    ext i j
    simp [Matrix.conjTranspose,Matrix.transpose,Matrix.map_apply]
  have hN : M=N.map (Int.castRingHom ℝ) := by
    unfold M N
    rw [hQ,hA]
    ext i j
    exact (RingHom.map_matrix_mul Qᵀ Q i j (Int.castRingHom ℝ)).symm
  have hD : c=(Int.castRingHom ℝ) ∘ d := by
    unfold c d
    rw [hQ]
    funext i
    have ha : a=(Int.castRingHom ℝ) ∘ b := by funext i; simp [a,b]
    rw [ha]
    exact (RingHom.map_mulVec (Int.castRingHom ℝ) Qᵀ b i).symm
  have Hdet : (N.det:ℝ)=M.det := by
    rw [hN]
    exact Int.cast_det N
  have hdetN : 0<N.det := by
    have H : (0:ℝ)<(N.det:ℝ) := Hdet.symm ▸ hPD.det_pos
    exact_mod_cast H
  let num (e : E) : ℤ := Matrix.cramer N d e
  let q (e : E) : ℝ := (num e:ℝ)/(N.det:ℝ)
  have HC : M *ᵥ (fun e=>(num e:ℝ))=(N.det:ℝ) • c := by
    funext e
    rw [hN,hD]
    have H := RingHom.map_mulVec (Int.castRingHom ℝ) N num e
    change (↑((N *ᵥ num) e):ℝ)=((N.map (Int.castRingHom ℝ))*ᵥ (fun i=>(num i:ℝ))) e at H
    rw [show N *ᵥ num=N.det • d from Matrix.mulVec_cramer N d] at H
    simpa [Pi.smul_apply,smul_eq_mul,Function.comp_apply] using H.symm
  have hMq : M *ᵥ q=c := by
    have H : q=(N.det:ℝ)⁻¹ • (fun e=>(num e:ℝ)) := by funext e; simp [q,div_eq_mul_inv,mul_comm]
    rw [H,Matrix.mulVec_smul,HC,smul_smul,inv_mul_cancel₀ (by exact_mod_cast hdetN.ne'),one_smul]
  have hAx : A *ᵥ x=a := by
    funext v
    have H := v.2
    change (∑ e∈vertexRow ed v.1,x e)=1 at H
    unfold vertexRow at H
    rw [Finset.sum_filter] at H
    simpa [Matrix.mulVec,dotProduct,A,a,incidence,ite_mul] using H
  have hMx : M *ᵥ x=c := by unfold M c; rw [← Matrix.mulVec_mulVec,hAx]
  have hDiff : M *ᵥ (q-x)=0 := by rw [Matrix.mulVec_sub,hMq,hMx,sub_self]
  have HE : q-x=0 := by
    by_cases HH : q-x=0
    · exact HH
    · have H := hPD.2 _ HH
      rw [hDiff,dotProduct_zero] at H
      exact (lt_irrefl _ H).elim
  have hR : Fintype.card R≤Fintype.card V := Fintype.card_le_of_injective (fun r : R=>r.1) Subtype.val_injective
  have hQi (i : R) (e : E) : 0≤Q i e ∧ Q i e≤1 := by
    unfold Q
    split <;> norm_num
  have hNbound (i j : E) : |N i j|≤(Fintype.card V:ℤ) := by
    change |∑ v : R,Q v i*Q v j|≤_
    rw [abs_of_nonneg (Finset.sum_nonneg (fun v _=>mul_nonneg (hQi v i).1 (hQi v j).1))]
    calc
      _≤∑ _v : R,(1:ℤ) := Finset.sum_le_sum (fun v _=>
        (mul_le_mul (hQi v i).2 (hQi v j).2 (hQi v j).1 (by norm_num)).trans_eq (by norm_num))
      _≤_ := by simpa using (show (Fintype.card R:ℤ)≤Fintype.card V by exact_mod_cast hR)
  have hdbound (i : E) : |d i|≤(Fintype.card V:ℤ) := by
    change |∑ v : R,Q v i*1|≤_
    simp only [mul_one]
    rw [abs_of_nonneg (Finset.sum_nonneg (fun v _=>(hQi v i).1))]
    calc
      _≤∑ _v : R,(1:ℤ) := Finset.sum_le_sum (fun v _=>(hQi v i).2)
      _≤_ := by simpa using (show (Fintype.card R:ℤ)≤Fintype.card V by exact_mod_cast hR)
  obtain ⟨HD,HA⟩ := sampling_cramer_bound N d (Fintype.card V) hNbound hdbound
  rw [abs_of_pos hdetN] at HD
  exact ⟨N.det,num,hdetN,HD,HA,fun e=>sub_eq_zero.mp (congrFun HE e)⟩

#print axioms gain_actual_basic_coordinate_integer_bound
end
end FKS
