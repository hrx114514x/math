import Suite.RankFugledeMatrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

open scoped Matrix BigOperators InnerProductSpace
namespace PPTRank
open Matrix Module.End
set_option maxHeartbeats 2000000

/-- A commuting complex-linear family (possibly infinitely indexed)
has a common eigenvector. A nonzero common invariant subspace of minimum
dimension equals every nonzero restricted eigenspace. -/
theorem exists_joint_eigenvector_commuting
    {ι E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (T : ι → E →ₗ[ℂ] E)
    (comm : ∀ i j, Commute (T i) (T j)) :
    ∃ e : E, e ≠ 0 ∧ ∀ i, ∃ lam : ℂ, T i e = lam • e := by
  classical
  let Inv (S : Submodule ℂ E) := ∀ i v, v ∈ S → T i v ∈ S
  let P (k : ℕ) := ∃ S : Submodule ℂ E, S ≠ ⊥ ∧ Inv S ∧ Module.finrank ℂ S = k
  have hex : ∃ k, P k := ⟨_,⊤,top_ne_bot,fun _ _ _ => Submodule.mem_top,rfl⟩
  obtain ⟨S,hS,hInv,hD⟩ := Nat.find_spec hex
  letI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
  let R (i : ι) := (T i).restrict (hInv i)
  have hComm (i j : ι) (x : S) : R i (R j x) = R j (R i x) := by
    apply Subtype.ext
    exact DFunLike.congr_fun (comm i j).eq (x:E)
  have htop (i : ι) : ∃ lam : ℂ, eigenspace (R i) lam = ⊤ := by
    obtain ⟨lam,hlam⟩ := Module.End.exists_eigenvalue (R i)
    let W := eigenspace (R i) lam
    let U := W.map S.subtype
    have hW : W ≠ ⊥ := hasEigenvalue_iff.mp hlam
    have hU : U ≠ ⊥ := by
      obtain ⟨u,hu,hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      intro hUeq
      have hm : S.subtype u ∈ U := ⟨u,hu,rfl⟩
      have hu' : S.subtype u = 0 := by
        simpa only [hUeq,Submodule.mem_bot] using hm
      exact hu0 (S.subtype_injective (by simpa using hu'))
    have hUI : Inv U := by
      intro j v hv
      obtain ⟨w,hw,rfl⟩ := hv
      refine ⟨R j w, mem_eigenspace_iff.mpr ?_, rfl⟩
      rw [hComm i j w, mem_eigenspace_iff.mp hw, map_smul]
    have hUS : U ≤ S := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := hv
      exact w.2
    have hdim := Nat.find_min' hex (show P (Module.finrank ℂ U) from ⟨U,hU,hUI,rfl⟩)
    have he : U = S := Submodule.eq_of_le_of_finrank_eq hUS
      (le_antisymm (Submodule.finrank_mono hUS) (by simpa only [hD] using hdim))
    refine ⟨lam, top_unique fun w _ => ?_⟩
    have hm : (w:E) ∈ U := he.symm ▸ w.2
    obtain ⟨z,hz,heq⟩ := hm
    exact S.subtype_injective heq ▸ hz
  obtain ⟨e,he,he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  let v : S := ⟨e,he⟩
  refine ⟨e,he0,fun i => ?_⟩
  obtain ⟨lam,hlam⟩ := htop i
  have hv : v ∈ eigenspace (R i) lam := hlam.symm ▸ Submodule.mem_top
  exact ⟨lam, congrArg (fun z : S => z.val) (mem_eigenspace_iff.mp hv)⟩

/-- If every member of a genuinely complex-linear matrix family is normal,
there is a common nonzero eigenvector of the matrices and their adjoints,
with conjugate eigenvalues. This closes the simultaneous normal-block
eigenvector step without a diagonalizing basis assumption. -/
theorem common_eigenvector_of_normal_linear_family
    {H n : Type*} [AddCommGroup H] [Module ℂ H] [Fintype n] [Nonempty n] [DecidableEq n]
    (M : H →ₗ[ℂ] Matrix n n ℂ)
    (hn : ∀ h, (M h)ᴴ * M h = M h * (M h)ᴴ) :
    ∃ v : EuclideanSpace ℂ n, v ≠ 0 ∧
      ∀ h, ∃ lam : ℂ, Matrix.toEuclideanLin (M h) v = lam • v ∧
        Matrix.toEuclideanLin (M h)ᴴ v = star lam • v := by
  classical
  have c₁ (h k : H) : Commute (M h)ᴴ (M k) := commute_star_of_every_block_normal M hn h k
  have c₂ (h k : H) : Commute (M h) (M k) :=
    commute_of_commute_adjoint_of_normal (M h) (M k) (hn h) (c₁ h k)
  have c₃ (h k : H) : Commute (M h) (M k)ᴴ := (c₁ k h).symm
  have c₄ (h k : H) : Commute (M h)ᴴ (M k)ᴴ := by
    change (M h)ᴴ * (M k)ᴴ = (M k)ᴴ * (M h)ᴴ
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, (c₂ k h).eq]
  let G (hb : H × Bool) : Matrix n n ℂ := if hb.2 then (M hb.1)ᴴ else M hb.1
  have hG (hb kb : H × Bool) : Commute (G hb) (G kb) := by
    rcases hb with ⟨h,b⟩
    rcases kb with ⟨k,c⟩
    cases b <;> cases c
    · exact c₂ h k
    · exact c₃ h k
    · exact c₁ h k
    · exact c₄ h k
  let T (i : H × Bool) := Matrix.toEuclideanLin (G i)
  have hTc (i j : H × Bool) : Commute (T i) (T j) := by
    change T i * T j = T j * T i
    apply LinearMap.ext
    intro v
    apply (WithLp.equiv 2 (n → ℂ)).injective
    change (WithLp.equiv 2 (n → ℂ)) (T i (T j v)) =
      (WithLp.equiv 2 (n → ℂ)) (T j (T i v))
    simp only [T, Matrix.piLp_equiv_toEuclideanLin_apply, Matrix.mulVec_mulVec]
    rw [(hG i j).eq]
  obtain ⟨v,hv0,hev⟩ := exists_joint_eigenvector_commuting T hTc
  refine ⟨v,hv0,fun h => ?_⟩
  obtain ⟨lam, hlam⟩ := hev (h,false)
  obtain ⟨mu, hmu⟩ := hev (h,true)
  change Matrix.toEuclideanLin (M h) v = lam • v at hlam
  change Matrix.toEuclideanLin (M h)ᴴ v = mu • v at hmu
  refine ⟨lam,hlam,?_⟩
  have adj : ⟪v, Matrix.toEuclideanLin (M h) v⟫_ℂ =
      ⟪Matrix.toEuclideanLin (M h)ᴴ v, v⟫_ℂ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.piLp_equiv_toEuclideanLin_apply, Matrix.star_mulVec,
      Matrix.dotProduct_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [hlam,hmu,inner_smul_left,inner_smul_right] at adj
  have hvv : ⟪v,v⟫_ℂ ≠ 0 := fun he => hv0 (inner_self_eq_zero.mp he)
  have hEq : lam = star mu := mul_right_cancel₀ hvv adj
  exact hmu.trans (by rw [hEq,star_star])

#print axioms exists_joint_eigenvector_commuting
#print axioms common_eigenvector_of_normal_linear_family
end PPTRank
