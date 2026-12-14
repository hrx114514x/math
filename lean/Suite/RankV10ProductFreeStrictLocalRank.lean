import Suite.RankV10FiniteGramKernels
import Suite.RankV10InnerGramIncrement
import Suite.RankV10CommonImageProductRange

namespace PPTRank

/-- A finite family of proper complex linear subspaces has a common
outside point. Each new affine line hits each old space at most once. -/
theorem exists_avoiding_finset_proper_complex_submodules
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Finset (Submodule ℂ V)) (hs : ∀ P ∈ s, P ≠ ⊤) :
    ∃ x : V, ∀ P ∈ s, x ∉ P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert P s hP ih =>
    obtain ⟨x,hx⟩ := ih (fun Q hQ => hs Q (Finset.mem_insert_of_mem hQ))
    have hp : P ≠ ⊤ := hs P (Finset.mem_insert_self _ _)
    obtain ⟨y,hy⟩ : ∃ y, y ∉ P := by
      by_contra! H
      exact hp (top_unique fun w _ => H w)
    have hf (Q : Submodule ℂ V) (hQ : Q ∈ insert P s) :
        ({t : ℂ | x + t • y ∈ Q} : Set ℂ).Subsingleton := by
      intro a ha b hb
      by_contra hab
      change x+a • y ∈ Q at ha
      change x+b • y ∈ Q at hb
      have he : (x+a • y)-(x+b • y)=(a-b) • y := by rw [sub_smul]; abel
      have hh : (a-b) • y ∈ Q := he ▸ Q.sub_mem ha hb
      have hyQ : y ∈ Q := (Q.smul_mem_iff (sub_ne_zero.mpr hab)).mp hh
      have hxQ : x ∈ Q := by simpa using Q.sub_mem ha (Q.smul_mem a hyQ)
      rcases Finset.mem_insert.mp hQ with rfl|hQ
      · exact hy hyQ
      · exact hx Q hQ hxQ
    have hfin : (⋃ (Q ∈ insert P s), {t : ℂ | x+t • y∈Q}).Finite :=
      (insert P s).finite_toSet.biUnion fun Q hQ => (hf Q hQ).finite
    obtain ⟨t,ht⟩ := hfin.exists_not_mem
    exact ⟨x+t • y,fun Q hQ H => ht (Set.mem_iUnion.mpr ⟨Q,Set.mem_iUnion.mpr ⟨hQ,H⟩⟩)⟩

/-- Actual crossed Gram gives an injective second-input slice on
the entire first space, using finite true first kernels instead of
introducing independent transpose Gram coordinates. -/
theorem exists_injective_crossed_gram_second_slice_of_full_first
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (full : ∀ a, (∀ b, C a b=0) → a=0) :
    ∃ b, Function.Injective (C.flip b) := by
  classical
  let k (b : B) := LinearMap.ker (C.flip b)
  obtain ⟨s,hs⟩ := (crossed_gram_first_kernels_finite C Cp g).exists_finset
  let t := s.erase (⊥ : Submodule ℂ A)
  have hV (P : t) : ∃ v : A, v ∈ P.1 ∧ v ≠ 0 :=
    (Submodule.ne_bot_iff _).mp (Finset.ne_of_mem_erase P.2)
  choose v hvm hv0 using hV
  let S := Finset.univ.image (fun P : t => LinearMap.ker (C (v P)))
  have hS : ∀ P ∈ S, P ≠ ⊤ := by
    intro P HP HPtop
    obtain ⟨Q,_,rfl⟩ := Finset.mem_image.mp HP
    exact hv0 Q (full (v Q) fun b => by
      have h : b ∈ LinearMap.ker (C (v Q)) := HPtop.symm ▸ Submodule.mem_top
      exact h)
  obtain ⟨b,hb⟩ := exists_avoiding_finset_proper_complex_submodules S hS
  refine ⟨b,LinearMap.ker_eq_bot.mp ?_⟩
  by_contra hn
  have hk : k b ∈ t := Finset.mem_erase.mpr ⟨hn,(hs _).mpr ⟨b,rfl⟩⟩
  let Q : t := ⟨k b,hk⟩
  have hq : LinearMap.ker (C (v Q)) ∈ S :=
    Finset.mem_image.mpr ⟨Q,Finset.mem_univ _,rfl⟩
  exact hb _ hq (hvm Q)

#print axioms exists_avoiding_finset_proper_complex_submodules
#print axioms exists_injective_crossed_gram_second_slice_of_full_first
open scoped InnerProductSpace

/-- A product-free crossed Gram matrix cannot attain equality with
its full first local rank. No low-rank classification is an input. -/
theorem actual_product_free_crossed_gram_rank_gt_first_dimension
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A] [Nontrivial A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun x y => C x y) Cp)
    (full : ∀ a, (∀ b, C a b=0) → a=0)
    (e : Basis I ℂ A) (f : Basis J ℂ B) (M : Matrix (I × J) (I × J) ℂ)
    (hM : M=actualGramMatrix (fun p : I × J => C (e p.1) (f p.2)))
    (hspan : Submodule.span ℂ (Set.range (fun p : I × J => C (e p.1) (f p.2))) = ⊤)
    (productFree : ∀ (q : I → ℂ) (r : J → ℂ),
      (fun p : I × J => q p.1*r p.2) ≠ 0 →
      (fun p : I × J => q p.1*r p.2) ∉ LinearMap.range M.mulVecLin) :
    Module.finrank ℂ A < Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
  have hE : Module.finrank ℂ (LinearMap.range M.mulVecLin) = Module.finrank ℂ E := by
    rw [hM,matrix_gram_range_finrank_eq_column_span,hspan,finrank_top]
  obtain ⟨b,hb⟩ := exists_injective_crossed_gram_second_slice_of_full_first C Cp g full
  have hDim := LinearMap.finrank_range_of_inj hb
  rw [hE]
  have hle : Module.finrank ℂ A ≤ Module.finrank ℂ E := hDim ▸ Submodule.finrank_le _
  by_contra! H
  have hTop : LinearMap.range (C.flip b) = ⊤ := Submodule.eq_top_of_finrank_eq
    (hDim.trans (le_antisymm hle H))
  have hContain (y : B) (a : A) : C a y ∈ LinearMap.range (C.flip b) :=
    hTop.symm ▸ Submodule.mem_top
  obtain ⟨q,r,hqr,hmem⟩ := crossed_gram_common_image_forces_product_in_matrix_range C Cp g
    b hb hContain e f M hM
  exact productFree q r hqr hmem

#print axioms actual_product_free_crossed_gram_rank_gt_first_dimension

/-- The input-side interchange is internal to actual crossed Gram
systems: conjugate orthonormal coordinates of the primed outputs. -/
theorem actual_crossed_gram_swap_inputs
    {A B E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A → B → E) (Cp : A → B → E')
    (g : CrossGram C Cp) :
    ∃ D : B → A → EuclideanSpace ℂ (Fin (Module.finrank ℂ E')),
      CrossGram (fun b a => C a b) D := by
  let e := stdOrthonormalBasis ℂ E'
  let cc (v : E') : EuclideanSpace ℂ (Fin (Module.finrank ℂ E')) :=
    (EuclideanSpace.equiv _ ℂ).symm (fun i => star (e.repr v i))
  have hc (v w : E') : inner (𝕜:=ℂ) (cc v) (cc w)=inner (𝕜:=ℂ) w v := by
    rw [← e.repr.inner_map_map w v,PiLp.inner_apply,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [cc,RCLike.inner_apply,mul_comm]
  refine ⟨fun b a => cc (Cp a b),fun y w x z => ?_⟩
  rw [hc]
  exact g z x w y

#print axioms actual_crossed_gram_swap_inputs

/-- The stronger elementary rank exclusion, simultaneously in both
actual local ranks. Unlike a statement about two Gram factors, the
product-free hypothesis is checked only on the original matrix. -/
theorem actual_product_free_crossed_gram_rank_gt_both_local_dimensions
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A] [Nontrivial A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] [Nontrivial B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun x y => C x y) Cp)
    (fullA : ∀ a, (∀ b, C a b=0) → a=0) (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (e : Basis I ℂ A) (f : Basis J ℂ B) (M : Matrix (I × J) (I × J) ℂ)
    (hM : M=actualGramMatrix (fun p : I × J => C (e p.1) (f p.2)))
    (hspan : Submodule.span ℂ (Set.range (fun p : I × J => C (e p.1) (f p.2))) = ⊤)
    (productFree : ∀ (q : I → ℂ) (r : J → ℂ),
      (fun p : I × J => q p.1*r p.2) ≠ 0 →
      (fun p : I × J => q p.1*r p.2) ∉ LinearMap.range M.mulVecLin) :
    max (Module.finrank ℂ A) (Module.finrank ℂ B) <
      Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
  refine max_lt_iff.mpr ⟨actual_product_free_crossed_gram_rank_gt_first_dimension C Cp g
      fullA e f M hM hspan productFree,?_⟩
  have hE : Module.finrank ℂ (LinearMap.range M.mulVecLin) = Module.finrank ℂ E := by
    rw [hM,matrix_gram_range_finrank_eq_column_span,hspan,finrank_top]
  obtain ⟨D,gd⟩ := actual_crossed_gram_swap_inputs (fun a b => C a b) Cp g
  obtain ⟨a,ha⟩ := exists_injective_crossed_gram_second_slice_of_full_first C.flip D gd fullB
  have ha' : Function.Injective (C a) := ha
  have hDim := LinearMap.finrank_range_of_inj ha'
  rw [hE]
  have hle : Module.finrank ℂ B ≤ Module.finrank ℂ E := hDim ▸ Submodule.finrank_le _
  by_contra! H
  have hTop : LinearMap.range (C a) = ⊤ := Submodule.eq_top_of_finrank_eq
    (hDim.trans (le_antisymm hle H))
  have hContain : ∀ (x : A) (b : B), C x b ∈ LinearMap.range (C a) := fun _ _ => hTop.symm ▸ Submodule.mem_top
  obtain ⟨u,r,l,hu,hr,hl,hrow⟩ :=
    crossed_gram_common_image_yields_unit_product_row C.flip D gd a ha hContain
  classical
  have hbi : ∃ i, l (e i) ≠ 0 := by
    by_contra! h
    have he : l=0 := e.ext fun i => by simpa only [LinearMap.zero_apply] using h i
    rw [he,LinearMap.zero_apply] at hl
    exact zero_ne_one hl
  have hbj : ∃ j, r (f j) ≠ 0 := by
    by_contra! h
    exact hr (f.ext fun j => by simpa only [LinearMap.zero_apply] using h j)
  obtain ⟨i,hi⟩ := hbi
  obtain ⟨j,hj⟩ := hbj
  have he (i : I) (j : J) : inner (𝕜:=ℂ) u (C (e i) (f j))=l (e i)*r (f j) :=
    (hrow (f j) (e i)).trans (mul_comm _ _)
  have ⟨hnz,hm⟩ := abstract_product_row_forces_product_in_range
    (fun i j => C (e i) (f j)) M hM u hu (fun i => l (e i)) (fun j => r (f j))
    he ⟨i,j,mul_ne_zero hi hj⟩
  exact productFree (fun i => star (l (e i))) (fun j => star (r (f j))) hnz hm

#print axioms actual_product_free_crossed_gram_rank_gt_both_local_dimensions
end PPTRank
