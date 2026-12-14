import Suite.RankV10LiteralEdgeBoundBase
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 2500000

/-- A product-free range is disjoint from every nonzero fixed-first
tensor slice. This yields the exact elementary dimension obstruction
needed for a two-dimensional first core at surplus one. -/
theorem product_free_range_rank_plus_second_le_ambient
    {I J : Type} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ) (i₀ : I)
    (free : ∀ (x : I → ℂ) (y : J → ℂ),
      (fun q : I×J => x q.1*y q.2)≠0 →
      (fun q : I×J => x q.1*y q.2) ∉ LinearMap.range X.mulVecLin) :
    Module.finrank ℂ (LinearMap.range X.mulVecLin)+Fintype.card J≤
      Fintype.card I*Fintype.card J := by
  classical
  let a : I → ℂ := Pi.single i₀ 1
  let T : (J → ℂ) →ₗ[ℂ] (I×J → ℂ) :=
    { toFun := fun y q => a q.1*y q.2
      map_add' := fun y z => by ext q; simp only [Pi.add_apply,mul_add]
      map_smul' := fun s y => by ext q; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  have hinj : Function.Injective T := by
    intro x y h
    funext j
    have H := congrFun h (i₀,j)
    change a i₀*x j=a i₀*y j at H
    simpa [a] using H
  have hd : Disjoint (LinearMap.range X.mulVecLin) (LinearMap.range T) := by
    rw [Submodule.disjoint_def]
    rintro q hq ⟨y,rfl⟩
    by_cases H : T y=0
    · exact H
    · exact (free a y H hq).elim
  have hdims := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range X.mulVecLin) (LinearMap.range T)
  rw [hd.eq_bot,finrank_bot,add_zero,←(LinearEquiv.ofInjective T hinj).finrank_eq,
    Module.finrank_fintype_fun_eq_card] at hdims
  have hs := Submodule.finrank_le ((LinearMap.range X.mulVecLin) ⊔ (LinearMap.range T))
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_prod] at hs
  omega

/-- A literal two-by-n range of rank n+1 is never product-free. -/
theorem two_first_surplus_one_core_has_literal_product_in_range
    {I J : Type} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ) (hI : Fintype.card I=2)
    (hr : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J+1) :
    ∃ (x : I → ℂ) (y : J → ℂ),
      (fun q : I×J => x q.1*y q.2)≠0 ∧
      (fun q : I×J => x q.1*y q.2) ∈ LinearMap.range X.mulVecLin := by
  classical
  by_contra! H
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have h := product_free_range_rank_plus_second_le_ambient X (Classical.arbitrary I) H
  rw [hr,hI] at h
  omega

#print axioms product_free_range_rank_plus_second_le_ambient
#print axioms two_first_surplus_one_core_has_literal_product_in_range

/-- A genuine full-local-rank product-free surplus-one core has first
local rank exactly three. The lower bound comes from the elementary
fixed-first tensor-slice obstruction; the upper is the verified edge
count, not an assumed low-rank classification. -/
theorem actual_product_free_surplus_one_core_first_rank_three
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C a b=0) → a=0)
    (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (a : Basis I ℂ A) (b : Basis J ℂ B) (X : Matrix (I×J) (I×J) ℂ)
    (hX : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)))
    (hr : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J+1)
    (hE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (free : ∀ (x : I → ℂ) (y : J → ℂ), (fun p : I×J => x p.1*y p.2)≠0 →
      (fun p : I×J => x p.1*y p.2) ∉ LinearMap.range X.mulVecLin) :
    Module.finrank ℂ A=3 := by
  classical
  have edge : LiteralPPTEdge X := fun x y h hx => (free x y h hx).elim
  have noRows := literal_ppt_edge_excludes_matched_product_rows C Cp g a b X hX edge
  have upper := row_exclusion_first_dimension_le_three_surplus C Cp g fullA fullB noRows 1 hE
  have hA : Module.finrank ℂ A=Fintype.card I := Module.finrank_eq_card_basis a
  have hpos : 0<Fintype.card I := by
    by_contra! H
    have hi : Fintype.card I=0 := by omega
    have hg := Submodule.finrank_le (LinearMap.range X.mulVecLin)
    rw [hr,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,hi,zero_mul] at hg
    omega
  letI : Nonempty I := Fintype.card_pos_iff.mp hpos
  have lower := product_free_range_rank_plus_second_le_ambient X (Classical.arbitrary I) free
  rw [hr] at lower
  rw [hA] at upper ⊢
  by_contra! h
  have hi : Fintype.card I≤2 := by omega
  have hh := Nat.mul_le_mul_right (Fintype.card J) hi
  omega

#print axioms actual_product_free_surplus_one_core_first_rank_three

end PPTRank
