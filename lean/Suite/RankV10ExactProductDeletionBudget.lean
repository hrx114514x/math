import Suite.RankV10FiniteDescentLiteralTranspose
import Suite.RankV10ProductRangeRow

open scoped Matrix BigOperators InnerProductSpace
namespace PPTRank

/-- A genuine nonzero tensor-product vector in the actual Gram matrix range is
represented by a nonzero Gram vector whose scalar row factors on all inputs. -/
theorem product_in_gram_range_gives_spanned_nonzero_row
    {A B E I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (U : Submodule ℂ A) (e : Basis I ℂ U) (f : Basis J ℂ B)
    (x : I → ℂ) (y : J → ℂ)
    (hn : (fun ij : I × J => x ij.1 * y ij.2) ≠ 0)
    (hr : (fun ij : I × J => x ij.1 * y ij.2) ∈
      LinearMap.range (actualGramMatrix (fun ij : I × J => C (e ij.1) (f ij.2))).mulVecLin) :
    ∃ (u : E) (lam : U →ₗ[ℂ] ℂ) (beta : B →ₗ[ℂ] ℂ),
      u ≠ 0 ∧ u ∈ gramSpan C U ⊤ ∧ lam ≠ 0 ∧ ∀ (a : U) b, ⟪u,C a b⟫_ℂ = lam a * beta b := by
  classical
  obtain ⟨z,hz⟩ := hr
  let u : E := ∑ ij : I × J, z ij • C (e ij.1) (f ij.2)
  have hurow (ij : I × J) : ⟪C (e ij.1) (f ij.2),u⟫_ℂ = x ij.1 * y ij.2 := by
    have hh := congrFun hz ij
    simp only [u, inner_sum, inner_smul_right, actualGramMatrix, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Matrix.of_apply] at *
    simpa only [mul_comm] using hh
  have hu : u ≠ 0 := by
    intro h
    apply hn
    funext ij
    simpa only [h,inner_zero_right] using (hurow ij).symm
  let lam : U →ₗ[ℂ] ℂ := e.constr ℂ (fun i => star (x i))
  let beta : B →ₗ[ℂ] ℂ := f.constr ℂ (fun j => star (y j))
  have hb (i : I) (j : J) : ⟪u,C (e i) (f j)⟫_ℂ = lam (e i) * beta (f j) := by
    rw [← inner_conj_symm u,hurow (i,j)]
    simp only [lam,beta,Basis.constr_basis,starRingEnd_apply,star_mul]
    exact mul_comm _ _
  have huSpan : u ∈ gramSpan C U ⊤ := by
    apply Submodule.sum_mem
    intro p _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e p.1,(e p.1).2,f p.2,Submodule.mem_top,rfl⟩)
  have hne : lam ≠ 0 := by
    intro h0
    apply hn
    funext p
    have hh : star (x p.1) = 0 := by
      simpa [lam,Basis.constr_basis] using (DFunLike.congr_fun h0 (e p.1))
    simp [star_eq_zero.mp hh]
  refine ⟨u,lam,beta,hu,huSpan,hne,fun a b => ?_⟩
  have hb' (i : I) : ((innerSL ℂ u).toLinearMap.comp (C (e i))) = lam (e i) • beta :=
    f.ext fun j => hb i j
  have ha' : ((innerSL ℂ u).toLinearMap.comp ((C.comp U.subtype).flip b)) = beta b • lam := by
    apply e.ext
    intro i
    have hh := DFunLike.congr_fun (hb' i) b
    change ⟪u,C (e i) b⟫_ℂ = lam (e i) * beta b at hh
    change ⟪u,C (e i) b⟫_ℂ = beta b * lam (e i)
    simpa only [mul_comm] using hh
  have hh := DFunLike.congr_fun ha' a
  change ⟪u,C a b⟫_ℂ = beta b * lam a at hh
  simpa only [mul_comm] using hh

#print axioms product_in_gram_range_gives_spanned_nonzero_row

/-- Literal product-row deletion on any compressed first subspace.
It costs exactly one first dimension, lowers Gram rank and surplus at
least one, and preserves the full second local support. The original
ambient Gram space need not be equal to the compressed Gram span. -/
theorem product_in_compression_range_exact_dimension_surplus_step
    {A B E E' I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (U : Submodule ℂ A) (e : Basis I ℂ U) (f : Basis J ℂ B)
    (x : I → ℂ) (y : J → ℂ)
    (hn : (fun ij : I × J => x ij.1 * y ij.2) ≠ 0)
    (hr : (fun ij : I × J => x ij.1 * y ij.2) ∈
      LinearMap.range (actualGramMatrix (fun ij : I × J => C (e ij.1) (f ij.2))).mulVecLin)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range ((C.comp U.subtype).flip b))) :
    ∃ W : Submodule ℂ A, W ≤ U ∧ Module.finrank ℂ W + 1 = Module.finrank ℂ U ∧
      zeroFiber C W = ⊥ ∧
      Module.finrank ℂ (gramSpan C W ⊤) + 1 ≤ Module.finrank ℂ (gramSpan C U ⊤) ∧
      surplus C W + 1 ≤ surplus C U := by
  obtain ⟨u,l,r,hu,huU,hl,hrow⟩ := product_in_gram_range_gives_spanned_nonzero_row C U e f x y hn hr
  let W := Submodule.map U.subtype (LinearMap.ker l)
  have hW : W ≤ U := fun _ ⟨a,_,h⟩ => h ▸ a.2
  have hlSurj : Function.Surjective l := by
    obtain ⟨a,ha⟩ : ∃ a : U, l a ≠ 0 := by
      by_contra! H
      exact hl (LinearMap.ext fun a => H a)
    intro c
    refine ⟨(c*(l a)⁻¹) • a,?_⟩
    rw [map_smul,smul_eq_mul,mul_assoc,inv_mul_cancel₀ ha,mul_one]
  have hlRank : Module.finrank ℂ (LinearMap.range l) = 1 := by
    rw [LinearMap.range_eq_top.mpr hlSurj,finrank_top,Module.finrank_self]
  have hDimension : Module.finrank ℂ W+1=Module.finrank ℂ U := by
    dsimp only [W]
    rw [Submodule.finrank_map_subtype_eq,←hlRank,add_comm]
    exact l.finrank_range_add_finrank_ker
  have hFiber : zeroFiber C W = ⊥ := by
    refine le_antisymm (fun b hb => ?_) bot_le
    by_contra h
    have hb0 : b ≠ 0 := fun he => h (he.symm ▸ Submodule.zero_mem _)
    have hk : LinearMap.ker l ≤ LinearMap.ker ((C.comp U.subtype).flip b) := by
      intro a ha
      exact mem_zeroFiber.mp hb a (show (a:A) ∈ W from ⟨a,ha,rfl⟩)
    have hmono := Submodule.finrank_mono hk
    have hnk := ((C.comp U.subtype).flip b).finrank_range_add_finrank_ker
    have hlk := l.finrank_range_add_finrank_ker
    rw [hlRank] at hlk
    have htwo' := htwo b hb0
    omega
  let L := (innerSL ℂ u).toLinearMap
  have hWperp : gramSpan C W ⊤ ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro z ⟨a,⟨v,hv,rfl⟩,b,_,rfl⟩
    change inner (𝕜:=ℂ) u (C v b)=0
    rw [hrow,LinearMap.mem_ker.mp hv,zero_mul]
  have hproper : gramSpan C W ⊤ < gramSpan C U ⊤ := by
    refine lt_of_le_of_ne (gramSpan_mono C hW le_rfl) fun h => hu ?_
    have H : u ∈ LinearMap.ker L := hWperp (h.symm ▸ huU)
    exact inner_self_eq_zero.mp (LinearMap.mem_ker.mp H)
  have hrank := Submodule.finrank_lt_finrank_of_lt hproper
  have hF0 : zeroFiber C U = ⊥ := le_antisymm (hFiber ▸ zeroFiber_antitone C hW) bot_le
  have hlocal := local_rank_le_gram_rank (compressed_local_rank_bound_from_crossgram C Cp g) W
  have hEq : localRankB C W = localRankB C U := by
    unfold localRankB
    rw [hFiber,hF0]
  refine ⟨W,hW,hDimension,hFiber,by omega,?_⟩
  unfold surplus
  rw [hEq] at hlocal ⊢
  omega

#print axioms product_in_compression_range_exact_dimension_surplus_step

section ExactProductDescent

variable {A B E E' J : Type*} [Fintype J]
variable [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
variable [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

/-- Literal nonzero products in a current compression, not an assumed
product row or equality in a relaxed anonymous representation. -/
def CompressionRangeHasProduct (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (f : Basis J ℂ B) (U : Submodule ℂ A) : Prop :=
  ∃ (x : Fin (Module.finrank ℂ U) → ℂ) (y : J → ℂ),
    (fun ij : Fin (Module.finrank ℂ U) × J => x ij.1*y ij.2) ≠ 0 ∧
    (fun ij : Fin (Module.finrank ℂ U) × J => x ij.1*y ij.2) ∈
      LinearMap.range (actualGramMatrix (fun ij : Fin (Module.finrank ℂ U) × J =>
        C ((Module.finBasis ℂ U) ij.1) (f ij.2))).mulVecLin

def CompressionHasSmallSecondSlice (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (U : Submodule ℂ A) : Prop :=
  ∃ b : B, b ≠ 0 ∧ Module.finrank ℂ (LinearMap.range ((C.comp U.subtype).flip b)) ≤ 1

/-- Repeated literal product-row deletion always either reaches a
product-free compression or exhibits a nonzero second slice of rank
at most one. The number of deletions is exactly the loss in first
dimension, and is bounded by each of rank and surplus loss. -/
theorem literal_product_deletion_terminal_dimension_budget
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) (f : Basis J ℂ B)
    (U : Submodule ℂ A) (hU : zeroFiber C U = ⊥) :
    ∃ (k : ℕ) (W : Submodule ℂ A), ActualCompressionChain C k U W ∧ W ≤ U ∧
      Module.finrank ℂ W + k = Module.finrank ℂ U ∧ zeroFiber C W = ⊥ ∧
      Module.finrank ℂ (gramSpan C W ⊤) + k ≤ Module.finrank ℂ (gramSpan C U ⊤) ∧
      surplus C W + k ≤ surplus C U ∧
      (¬ CompressionRangeHasProduct C f W ∨ CompressionHasSmallSecondSlice C W) := by
  classical
  generalize hs : surplus C U = s
  induction s using Nat.strong_induction_on generalizing U with
  | h s ih =>
    by_cases hP : CompressionRangeHasProduct C f U
    · by_cases hsmall : CompressionHasSmallSecondSlice C U
      · exact ⟨0,U,ActualCompressionChain.nil _,le_rfl,by simp,hU,by simp,by simpa [hs],Or.inr hsmall⟩
      · have ht (b : B) (hb : b ≠ 0) : 2 ≤ Module.finrank ℂ (LinearMap.range ((C.comp U.subtype).flip b)) := by
          by_cases H : Module.finrank ℂ (LinearMap.range ((C.comp U.subtype).flip b)) ≤ 1
          · exact False.elim (hsmall ⟨b,hb,H⟩)
          · omega
        obtain ⟨x,y,hn,hr⟩ := hP
        obtain ⟨V,hVU,hd,hv,hrank,hstep⟩ :=
          product_in_compression_range_exact_dimension_surplus_step C Cp g U (Module.finBasis ℂ U) f x y hn hr ht
        have hlt : surplus C V < s := by omega
        obtain ⟨k,W,hchain,hWV,hwd,hwf,hwr,hws,hterm⟩ := ih _ hlt V hv rfl
        have hproper : V < U := lt_of_le_of_ne hVU (fun H => by rw [H] at hd; omega)
        exact ⟨k+1,W,ActualCompressionChain.cons ⟨hproper,hv,hstep⟩ hchain,
          hWV.trans hVU,by omega,hwf,by omega,by omega,hterm⟩
    · exact ⟨0,U,ActualCompressionChain.nil _,le_rfl,by simp,hU,by simp,by simpa [hs],Or.inl hP⟩

/-- In the source descent regime m ≥ D−1+2s, a run of product-row
deletions keeps enough first dimension to rule out stopping at
surplus zero or one under the source's smaller-surplus bound. -/
theorem literal_product_deletion_invariant_reaches_high_surplus
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) (f : Basis J ℂ B)
    (U : Submodule ℂ A) (hU : zeroFiber C U = ⊥) (D : ℕ)
    (hD : 1 ≤ D) (hs : 2 ≤ surplus C U)
    (hstart : D-1+2*surplus C U ≤ Module.finrank ℂ U)
    (hstop : ∀ W ≤ U, zeroFiber C W = ⊥ → surplus C W ≤ 1 → Module.finrank ℂ W ≤ D) :
    ∃ (k : ℕ) (W : Submodule ℂ A), ActualCompressionChain C k U W ∧ W ≤ U ∧
      2 ≤ surplus C W ∧ D-1+2*surplus C W+k ≤ Module.finrank ℂ W ∧
      (¬ CompressionRangeHasProduct C f W ∨ CompressionHasSmallSecondSlice C W) := by
  obtain ⟨k,W,hchain,hWU,hd,hzero,hr,hbudget,hterminal⟩ :=
    literal_product_deletion_terminal_dimension_budget C Cp g f U hU
  have hhigh : 2 ≤ surplus C W := by
    by_contra! hlo
    have hsmall := hstop W hWU hzero (by omega)
    omega
  exact ⟨k,W,hchain,hWU,hhigh,by omega,hterminal⟩

#print axioms literal_product_deletion_terminal_dimension_budget
#print axioms literal_product_deletion_invariant_reaches_high_surplus

end ExactProductDescent
end PPTRank

