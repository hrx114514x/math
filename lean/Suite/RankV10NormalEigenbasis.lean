import Suite.RankV10OperatorQuadratic
import Suite.RankFugledeMatrix
import Suite.RankV10CommonEigen
import Mathlib.Analysis.InnerProductSpace.Spectrum

open scoped Matrix BigOperators InnerProductSpace
namespace PPTRank
open Matrix Module.End
set_option maxHeartbeats 2500000

/-- Joint eigenspaces of commuting self-adjoint maps span the whole
space: otherwise their orthogonal complement is a nonzero invariant
space and carries another actual common eigenvector. -/
private theorem commuting_symmetric_joint_spans
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : ι → E →ₗ[ℂ] E) (symm : ∀ i, (T i).IsSymmetric)
    (comm : ∀ i j, Commute (T i) (T j)) :
    (⨆ a : ι → ℂ, ⨅ j, eigenspace (T j) (a j)) = ⊤ := by
  classical
  let V (a : ι → ℂ) := ⨅ j, eigenspace (T j) (a j)
  let W : Submodule ℂ E := ⨆ a, V a
  have hinv (i : ι) (x : E) (hx : x ∈ W) : T i x ∈ W := by
    have hle : W ≤ W.comap (T i) := by
      apply iSup_le
      intro a x hx
      change T i x ∈ W
      have hv : x ∈ eigenspace (T i) (a i) := ((Submodule.mem_iInf _).mp hx) i
      rw [mem_eigenspace_iff.mp hv]
      exact W.smul_mem _ ((le_iSup V a) hx)
    exact hle hx
  have hperp (i : ι) (x : E) (hx : x ∈ Wᗮ) : T i x ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro y hy
    rw [← symm i y x]
    exact hx _ (hinv _ _ hy)
  change W = ⊤
  apply Classical.byContradiction
  intro hW
  have hp : Wᗮ ≠ ⊥ := fun hp => hW (Submodule.orthogonal_eq_bot_iff.mp hp)
  letI : Nontrivial Wᗮ := Submodule.nontrivial_iff_ne_bot.mpr hp
  let S (i : ι) := (T i).restrict (hperp i)
  have hc (i j : ι) : Commute (S i) (S j) := by
    change S i * S j = S j * S i
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (comm i j).eq (x : E)
  obtain ⟨x,hx,hxE⟩ := exists_joint_eigenvector_commuting S hc
  choose a ha using hxE
  have hxV : (x:E) ∈ V a := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    exact mem_eigenspace_iff.mpr (congrArg Subtype.val (ha i))
  have hxW : (x:E) ∈ W := (le_iSup V a) hxV
  have hz := (Submodule.mem_orthogonal W (x:E)).mp x.2 _ hxW
  exact hx (Subtype.ext ((@inner_self_eq_zero ℂ _ _ _ _).mp hz))

private theorem orthogonal_of_joint_symmetric_eigenspaces
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : ι → E →ₗ[ℂ] E) (hT : ∀ i, (T i).IsSymmetric) :
    OrthogonalFamily ℂ (fun a : ι → ℂ => (⨅ j, eigenspace (T j) (a j) : Submodule ℂ E))
      (fun a => (⨅ j, eigenspace (T j) (a j) : Submodule ℂ E).subtypeₗᵢ) := by
  intro f g hfg Ef Eg
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hfg
  have H := LinearMap.IsSymmetric.orthogonalFamily_eigenspaces (hT a) ha
  simp only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, Subtype.forall] at H
  apply H
  · exact (Submodule.mem_iInf <| fun _ ↦ eigenspace (T _) (f _)).mp Ef.2 _
  · exact (Submodule.mem_iInf <| fun _ ↦ eigenspace (T _) (g _)).mp Eg.2 _

/-- An identically normal complex-linear family has a whole
orthonormal basis of common eigenvectors for the adjointed family.
Polarization and finite Fuglede give commutativity; the symmetric
real and imaginary pieces then have joint orthogonal eigenspaces. -/
theorem orthonormal_eigenbasis_for_normal_linear_family
    {H n : Type*} [AddCommGroup H] [Module ℂ H]
    [Fintype n] [DecidableEq n] (M : H →ₗ[ℂ] Matrix n n ℂ)
    (hn : ∀ h, (M h)ᴴ * M h = M h * (M h)ᴴ) :
    ∃ b : OrthonormalBasis (Fin (Fintype.card n)) ℂ (EuclideanSpace ℂ n),
      ∀ h i, ∃ mu : ℂ, Matrix.toEuclideanLin (M h)ᴴ (b i) = mu • b i := by
  classical
  have c₁ (h k : H) : Commute (M h)ᴴ (M k) := commute_star_of_every_block_normal M hn h k
  have c₂ (h k : H) : Commute (M h) (M k) :=
    commute_of_commute_adjoint_of_normal (M h) (M k) (hn h) (c₁ h k)
  have c₃ (h k : H) : Commute (M h) (M k)ᴴ := (c₁ k h).symm
  have c₄ (h k : H) : Commute (M h)ᴴ (M k)ᴴ := by
    change (M h)ᴴ * (M k)ᴴ = (M k)ᴴ * (M h)ᴴ
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, (c₂ k h).eq]
  let A (hb : H × Bool) : Matrix n n ℂ :=
    if hb.2 then Complex.I • (M hb.1 - (M hb.1)ᴴ) else M hb.1 + (M hb.1)ᴴ
  have hHerm (hb : H × Bool) : (A hb).IsHermitian := by
    rcases hb with ⟨h,b⟩
    cases b
    · change (M h + (M h)ᴴ)ᴴ = M h + (M h)ᴴ
      simp [add_comm]
    · change (Complex.I • (M h - (M h)ᴴ))ᴴ = Complex.I • (M h - (M h)ᴴ)
      simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Complex.star_def,
        Complex.conj_I, neg_smul, smul_sub] <;> abel
  have scl {X Y : Matrix n n ℂ} (h : Commute X Y) (a : ℂ) : Commute (a • X) Y := by
    change (a • X) * Y = Y * (a • X)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h.eq]
  have hc (hb kb : H × Bool) : Commute (A hb) (A kb) := by
    rcases hb with ⟨h,b⟩
    rcases kb with ⟨k,c⟩
    cases b <;> cases c
    · exact ((c₂ h k).add_right (c₃ h k)).add_left ((c₁ h k).add_right (c₄ h k))
    · exact (scl (((c₂ h k).sub_right (c₃ h k)).add_left
        ((c₁ h k).sub_right (c₄ h k))).symm Complex.I).symm
    · exact scl (((c₂ h k).add_right (c₃ h k)).sub_left
        ((c₁ h k).add_right (c₄ h k))) Complex.I
    · exact (scl ((scl (((c₂ h k).sub_right (c₃ h k)).sub_left
        ((c₁ h k).sub_right (c₄ h k))) Complex.I).symm) Complex.I).symm
  let T (i : H × Bool) := Matrix.toEuclideanLin (A i)
  have hT (i : H × Bool) : (T i).IsSymmetric :=
    Matrix.isHermitian_iff_isSymmetric.mp (hHerm i)
  have hTc (i j : H × Bool) : Commute (T i) (T j) := by
    change T i * T j = T j * T i
    apply LinearMap.ext
    intro v
    change T i (T j v) = T j (T i v)
    simp only [T,← euclidean_matrix_composition_apply,(hc i j).eq]
  let V (a : H × Bool → ℂ) := ⨅ j, eigenspace (T j) (a j)
  let I := {a // V a ≠ ⊥}
  have hOr := (orthogonal_of_joint_symmetric_eigenspaces T hT).comp
    (show Function.Injective (Subtype.val : I → H × Bool → ℂ) from Subtype.val_injective)
  have hchoose (i : I) : ∃ v : EuclideanSpace ℂ n, v ∈ V i.1 ∧ v ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot i.2
  choose e he hne using hchoose
  have horth : Pairwise (fun i j : I => ⟪e i,e j⟫_ℂ = 0) := by
    intro i j hij
    exact hOr hij ⟨e i,he i⟩ ⟨e j,he j⟩
  have hlin : LinearIndependent ℂ e := linearIndependent_of_ne_zero_of_inner_eq_zero hne horth
  letI : Finite I := hlin.finite
  letI : Fintype I := Fintype.ofFinite I
  have hAll : (⨆ a : H × Bool → ℂ, V a) = ⊤ := commuting_symmetric_joint_spans T hT hTc
  have hTop : (⨆ i : I, V i.1) = ⊤ := by
    rw [← hAll]
    apply le_antisymm (iSup_le fun i : I => le_iSup V i.1)
    apply iSup_le
    intro a
    by_cases h : V a = ⊥
    · rw [h]; exact bot_le
    · exact le_iSup (fun i : I => V i.1) ⟨a,h⟩
  have hDi : DirectSum.IsInternal (fun a : I => V a.1) :=
    hOr.isInternal_iff.mpr (by rw [hTop,Submodule.top_orthogonal_eq_bot])
  have hF : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  let b := hDi.subordinateOrthonormalBasis hF hOr
  let chi (i : Fin (Fintype.card n)) := (hDi.subordinateOrthonormalBasisIndex hF i hOr).1
  have hev (i : Fin (Fintype.card n)) (j : H × Bool) : T j (b i) = chi i j • b i := by
    have hv : b i ∈ V (chi i) := hDi.subordinateOrthonormalBasis_subordinate hF i hOr
    exact mem_eigenspace_iff.mp (((Submodule.mem_iInf _).mp hv) j)
  refine ⟨b,fun h i => ?_⟩
  let v := b i
  let a := Matrix.toEuclideanLin (M h) v
  let aa := Matrix.toEuclideanLin (M h)ᴴ v
  have h₁ : a + aa = chi i (h,false) • v := by
    simpa only [T, A, Bool.false_eq_true, if_false, map_add, LinearMap.add_apply] using hev i (h,false)
  have h₂ : Complex.I • (a - aa) = chi i (h,true) • v := by
    simpa only [T, A, if_true, map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply]
      using hev i (h,true)
  let mu : ℂ := (chi i (h,false) - (-Complex.I) * chi i (h,true)) / 2
  have hI : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
  have hsub : a - aa = ((-Complex.I) * chi i (h,true)) • v := by
    have q := congrArg (fun u : EuclideanSpace ℂ n => (-Complex.I) • u) h₂
    simpa only [smul_smul,hI,one_smul] using q
  refine ⟨mu,?_⟩
  have he : (2:ℂ) • aa = (2:ℂ) • (mu • v) := by
    rw [two_smul,smul_smul,show (2:ℂ)*mu = chi i (h,false) - (-Complex.I)*chi i (h,true) by
      dsimp [mu]; ring,sub_smul,←h₁,←hsub]
    abel
  exact (smul_right_inj (by norm_num : (2:ℂ) ≠ 0)).mp he

#print axioms orthonormal_eigenbasis_for_normal_linear_family
end PPTRank
