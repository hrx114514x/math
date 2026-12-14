import Suite.PPTActivationSchmidtMass
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Rank
namespace PPTActivationSchmidt
open LeanSuite.PPTSlot
open scoped Matrix ComplexOrder BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 4400000
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty B]

def coefficientMatrix (ψ : A×B→ℂ) : Matrix A B ℂ := Matrix.of fun i j=>ψ (i,j)

theorem actual_rank_le_gives_Schmidt_atom (ψ : A×B→ℂ) (k : ℕ)
    (rk : (coefficientMatrix ψ).rank≤k) : SchmidtAtomsAtMost k ψ := by
  classical
  let M := coefficientMatrix ψ
  let P := Submodule.span ℂ (Set.range M.col)
  let E := EuclideanSpace ℂ A
  let home : (A→ℂ) ≃ₗ[ℂ] E := (WithLp.linearEquiv 2 ℂ (A→ℂ)).symm
  let W := P.map home.toLinearMap
  let n := Module.finrank ℂ W
  have nr : n=M.rank :=
    (LinearEquiv.finrank_map_eq home P).trans (Matrix.rank_eq_finrank_span_cols M).symm
  have nk : n≤k := nr ▸ rk
  let basis : OrthonormalBasis (Fin n) ℂ W := stdOrthonormalBasis ℂ W
  let cols (j : B) : W := ⟨home (M.col j),Submodule.mem_map.mpr
    ⟨M.col j,Submodule.subset_span ⟨j,rfl⟩,rfl⟩⟩
  let a (i : Fin n) : A→ℂ := WithLp.equiv 2 _ ((basis i : W):E)
  let raw (i : Fin n) (j : B) : ℂ := basis.repr (cols j) i
  have port (i j : Fin n) :
      slotEvaluation (a i) (a j)=if i=j then (1:ℂ) else 0 := by
    have ortho := (orthonormal_iff_ite.mp basis.orthonormal) i j
    have e : @inner ℂ E _ (basis i).val (basis j).val =
        @inner ℂ W _ (basis i) (basis j) := rfl
    rw [←e,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at ortho
    exact ortho
  have an (i : Fin n) : quadSize (a i)=1 := by
    rw [←quadSize_slotEvaluation,port,if_pos rfl,Complex.one_re]
  have reconstruction : ψ=∑ i,prodVec (a i) (raw i) := by
    funext p
    have e := basis.sum_repr (cols p.2)
    let ev : W→ₗ[ℂ]ℂ := (LinearMap.proj p.1).comp ((WithLp.linearEquiv 2 ℂ (A→ℂ)).toLinearMap.comp W.subtype)
    have h := congrArg ev e
    rw [map_sum] at h
    simp only [map_smul,smul_eq_mul] at h
    change (∑ i,raw i p.2*a i p.1)=ψ p at h
    simpa [Finset.sum_apply,prodVec,mul_comm] using h.symm
  let q (i : Fin n) := quadSize (raw i)
  let j₀ : B := Classical.choice inferInstance
  let fallback : B→ℂ := Pi.single j₀ 1
  let b (i : Fin n) := if raw i=0 then fallback else
    (((Real.sqrt (q i))⁻¹:ℝ):ℂ)•raw i
  have bn (i : Fin n) : quadSize (b i)=1 := by
    by_cases ei : raw i=0
    · simp [b,ei,fallback,quadSize,Pi.single_apply]
    · exact (show quadSize (if raw i=0 then fallback else 
           (((Real.sqrt (q i))⁻¹:ℝ):ℂ)•raw i)=1 from by
        rw [if_neg ei,quadSize_real_smul,inv_pow,Real.sq_sqrt (quadSize_nonneg _),
          inv_mul_cancel₀ (quadSize_pos_of_ne_zero _ ei).ne'])
  have w (i : Fin n) : ((Real.sqrt (q i):ℝ):ℂ)•b i=raw i := by
    by_cases ei : raw i=0
    · rw [show q i=0 from by simp [q,ei,quadSize],Real.sqrt_zero,Complex.ofReal_zero,zero_smul,ei]
    · have p : 0<q i := quadSize_pos_of_ne_zero _ ei
      simp only [b,if_neg ei,smul_smul,←Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.sqrt_pos.2 p).ne',Complex.ofReal_one,one_smul]
  have ee : ψ=∑ i,((Real.sqrt (q i):ℝ):ℂ)•prodVec (a i) (b i) := by
    rw [reconstruction]
    apply Finset.sum_congr rfl
    intro i _
    funext p
    have z := congrFun (w i) p.2
    change ((Real.sqrt (q i):ℝ):ℂ)*b i p.2=raw i p.2 at z
    change a i p.1*raw i p.2=((Real.sqrt (q i):ℝ):ℂ)*(a i p.1*b i p.2)
    rw [←z]
    ring
  rw [ee]
  exact orthogonal_Schmidt_expansion_is_atom n k nk a b q (fun i=>quadSize_nonneg _) an bn
    (fun i j ne=>by rw [port,if_neg ne])

theorem Schmidt_atom_gives_actual_rank_le (ψ : A×B→ℂ) (k : ℕ)
    (h : SchmidtAtomsAtMost k ψ) : (coefficientMatrix ψ).rank≤k := by
  obtain ⟨r,rk,a,b,w,w0,au,bu,e,mass⟩ := h
  have sub : Submodule.span ℂ (Set.range (coefficientMatrix ψ).col) ≤ Submodule.span ℂ (Set.range a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have ee : (coefficientMatrix ψ).col j=∑ i,(((Real.sqrt (w i):ℝ):ℂ)*b i j)•a i := by
      funext z
      change ψ (z,j)=_
      rw [e]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,prodVec]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [ee]
    exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  rw [Matrix.rank_eq_finrank_span_cols]
  exact (Submodule.finrank_mono sub).trans ((finrank_range_le_card a).trans (by simpa))

theorem Schmidt_atom_iff_matrix_rank (ψ : A×B→ℂ) (k : ℕ) :
    SchmidtAtomsAtMost k ψ ↔ (coefficientMatrix ψ).rank≤k :=
  ⟨Schmidt_atom_gives_actual_rank_le ψ k,actual_rank_le_gives_Schmidt_atom ψ k⟩

#print axioms Schmidt_atom_iff_matrix_rank
end
end PPTActivationSchmidt
