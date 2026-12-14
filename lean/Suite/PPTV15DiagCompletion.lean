import Suite.PPTV15FormBound

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D]
local notation "form" => LeanSuite.GlueV10.form

def realDiagonal (e : D → ℝ) : Matrix D D ℂ := Matrix.diagonal fun j => (e j:ℂ)

theorem form_realDiagonal (e : D → ℝ) (v : D → ℂ) :
    form (realDiagonal e) v v = ((∑ i, e i * Complex.normSq (v i) : ℝ):ℂ) := by
  simp only [LeanSuite.GlueV10.form,realDiagonal,Matrix.mulVec_diagonal,dotProduct,Complex.ofReal_sum,
    Pi.star_apply,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self,Complex.star_def]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem exists_positive_eigen_min (e : D → ℝ) (he : ∀ j, 0 ≤ e j) :
    ∃ m : ℝ, 0 < m ∧ ∀ j, e j ≠ 0 → m ≤ e j := by
  classical
  let s := insert (1:ℝ) ((Finset.univ.filter fun i => e i ≠ 0).image e)
  have hs : s.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨s.min' hs,?_,?_⟩
  · have hh := Finset.min'_mem _ hs
    rcases Finset.mem_insert.mp hh with heq|hmem
    · rw [heq]; norm_num
    · obtain ⟨i,hi,hii⟩ := Finset.mem_image.mp hmem
      rw [← hii]
      exact lt_of_le_of_ne (he i) ((Finset.mem_filter.mp hi).2).symm
  · intro i hi
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩))

theorem small_cube_bound (N t : ℝ) (hn : 0 ≤ N) (ht : 0 < t)
    (h : t ≤ min 1 (1/(N+1))) : N*t^3 ≤ 1 := by
  have t1 := le_trans h (min_le_left _ _)
  have tN := le_trans h (min_le_right _ _)
  have tt : t*t≤t := by simpa using mul_le_mul_of_nonneg_left t1 ht.le
  have ttt : t*t*t≤t*t := mul_le_mul_of_nonneg_right tt ht.le
  have tpow : t^3≤t := by nlinarith
  have him : N*(1/(N+1))≤1 := by
    rw [mul_one_div]
    apply (div_le_one (by linarith)).mpr
    linarith
  exact (mul_le_mul_of_nonneg_left (tpow.trans tN) hn).trans him

/-- Actual finite-dimensional completion after diagonalizing C0. The
bound on the unconstrained Hermitian perturbation is derived from its
entries. The only sign condition on it is positivity on the actual
kernel of C0, including cases where C0 is singular or zero. -/
theorem diagonal_positive_completion (e : D → ℝ) (he : ∀ i, 0 ≤ e i)
    (B : Matrix D D ℂ) (hB : B.IsHermitian)
    (hker : ∀ u, realDiagonal e *ᵥ u = 0 → 0 ≤ form B u u) :
    ∃ M : ℕ, 0 < M ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t≤ε →
      (B+((t^3:ℝ):ℂ) • 1 + (((M:ℝ)/t^3 : ℝ):ℂ) • realDiagonal e).PosSemidef := by
  classical
  let N := entryMass B
  have N0 : 0 ≤ N := entryMass_nonneg _
  obtain ⟨lam,hlam,lamlo⟩ := exists_positive_eigen_min e he
  obtain ⟨M,hM⟩ := exists_nat_ge ((N^2+1)/lam)
  have hM' : N^2+1≤(M:ℝ)*lam := (div_le_iff₀ hlam).mp hM
  have Mpos : 0 < M := by
    by_contra! h
    have hz : M=0 := Nat.eq_zero_of_le_zero h
    rw [hz,Nat.cast_zero,zero_mul] at hM'
    nlinarith [sq_nonneg N]
  refine ⟨M,Mpos,min 1 (1/(N+1)),lt_min (by norm_num) (by positivity),fun t ht hsmall => ?_⟩
  let C := B+((t^3:ℝ):ℂ) • 1 + (((M:ℝ)/t^3 : ℝ):ℂ) • realDiagonal e
  have hC : C.IsHermitian := by
    have diag : (realDiagonal e).PosSemidef := by
      apply Matrix.PosSemidef.diagonal
      intro i
      change (0:ℂ)≤(e i:ℂ)
      exact_mod_cast he i
    exact (hB.add (LeanSuite.GlueV10.real_smul_psd (t^3) (by positivity)
      (Matrix.PosSemidef.one : (1 : Matrix D D ℂ).PosSemidef)).isHermitian).add
      (LeanSuite.GlueV10.real_smul_psd ((M:ℝ)/t^3) (by positivity) diag).isHermitian
  refine ⟨hC,fun z => ?_⟩
  let u : D → ℂ := fun i => if e i=0 then z i else 0
  let v : D → ℂ := fun i => if e i=0 then 0 else z i
  have zu : z=u+v := by ext i; by_cases h : e i=0 <;> simp [u,v,h]
  have Eu : realDiagonal e *ᵥ u=0 := by
    ext i
    rw [realDiagonal,Matrix.mulVec_diagonal]
    by_cases h : e i=0 <;> simp [u,h]
  have qu : 0 ≤ (form B u u).re := (Complex.nonneg_iff.mp (hker _ Eu)).1
  have zv : quadSize z=quadSize u+quadSize v := by
    rw [quadSize,quadSize,quadSize,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : e i=0 <;> simp [u,v,h]
  have Dlo : lam*quadSize v ≤ (form (realDiagonal e) z z).re := by
    rw [form_realDiagonal,Complex.ofReal_re,quadSize,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : e i=0
    · simp [v,hi]
    · simp only [v,hi,if_false]
      exact mul_le_mul_of_nonneg_right (lamlo i hi) (Complex.normSq_nonneg _)
  have hV := form_re_lower B v v
  have hUV := form_re_lower B u v
  have hVU := form_re_lower B v u
  have hsmall' := small_cube_bound N t N0 ht hsmall
  have qB : -(2*N*(quadRoot u*quadRoot v))-N*(quadRoot v)^2 ≤ (form B z z).re := by
    rw [zu,form_add_vectors]
    simp only [Complex.add_re]
    change - (N * (quadRoot v * quadRoot v)) ≤ (form B v v).re at hV
    change - (N * (quadRoot u * quadRoot v)) ≤ (form B u v).re at hUV
    change - (N * (quadRoot v * quadRoot u)) ≤ (form B v u).re at hVU
    nlinarith only [qu,hV,hUV,hVU]
  have addForm (X Y : Matrix D D ℂ) :
      form (X+Y) z z=form X z z+form Y z z := by simp only [LeanSuite.GlueV10.form,Matrix.add_mulVec,dotProduct_add]
  have diagRe : 0 = (form C z z).im := by
    have h := LeanSuite.GlueV10.form_conj hC z z
    exact ((Complex.conj_eq_iff_im.mp h)).symm
  change 0 ≤ form C z z
  apply Complex.nonneg_iff.mpr
  refine ⟨?_,diagRe⟩
  have CRe : (form C z z).re = (form B z z).re+t^3*quadSize z+
      ((M:ℝ)/t^3)*(form (realDiagonal e) z z).re := by
    dsimp only [C]
    simp only [addForm,LeanSuite.GlueV10.form_smulM,form_one_real,Complex.add_re,
      Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
  rw [CRe,zv,← quadRoot_sq u,← quadRoot_sq v]
  have term := mul_le_mul_of_nonneg_left Dlo (by positivity : 0 ≤ (M:ℝ)/t^3)
  rw [← quadRoot_sq v] at term
  have bound := PPTCompletion.scaled_completion t (M:ℝ) lam N (quadRoot u) (quadRoot v)
    ht hM' hsmall'
  have eq : (M:ℝ)*lam / t^3 * (quadRoot v)^2 = ((M:ℝ)/t^3)*(lam*(quadRoot v)^2) := by ring
  calc
    0 ≤ t^3*(quadRoot u)^2 - 2*N*quadRoot u*quadRoot v +
        ((M:ℝ)*lam/t^3-N)*(quadRoot v)^2 := bound
    _ ≤ _ := by
      rw [sub_mul,eq]
      have extra : 0 ≤ t^3 * (quadRoot v)^2 := by positivity
      nlinarith only [qB,term,extra]

#print axioms diagonal_positive_completion
end
end LeanSuite.PPTSlot
