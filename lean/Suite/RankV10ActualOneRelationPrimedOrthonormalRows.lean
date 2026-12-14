import Suite.RankV10ActualOneRelationPrimedSpans
import Suite.RankV10ActualArbitraryGramSpanTransport
import Suite.RankV10ActualPrimedProductCoordinates
namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2400000

/-- Produce the primed old orthonormal basis from the actual crossed
Gram identity on all old inputs, once the unprimed second chart is
one-relation and has a nonproportional core pair. -/
theorem actual_one_relation_has_primed_orthonormal_product_rows
    {A B E E' ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→B→E) (Cp : A→B→E') (g : CrossGram C Cp)
    (v : OrthonormalBasis ι ℂ E)
    (l : ι→A→ₗ[ℂ]ℂ) (F : B→ₗ[ℂ](ι→ℂ))
    (old : ∀ i a b,⟪v i,C a b⟫_ℂ=l i a*F b i)
    (I : Finset ι) (rangeEq : LinearMap.range F=actualPureOneRelationSpace I)
    (hnz : ∀ i,l i≠0)
    (i k : ι) (hi : i∈I) (hk : k∈I) (sep : ¬∃ c:ℂ,l i=c • l k) :
    ∃ vp : OrthonormalBasis ι ℂ (Submodule.span ℂ {z | ∃ a b,Cp a b=z}),
      ∀ j a b,⟪(vp j:E'),Cp a b⟫_ℂ=star (l j a)*F b j := by
  classical
  let r (j : ι) := (LinearMap.proj j).comp F
  let x : A×B→EuclideanSpace ℂ ι := fun p=>primedProductCoordinates l r p.1 p.2
  let y : A×B→E' := fun p=>Cp p.1 p.2
  have ht : ∀ p q,⟪x p,x q⟫_ℂ=⟪y p,y q⟫_ℂ := fun p q=>
    actual_primed_product_coordinates_preserve_gram C Cp g v l r old p.1 q.1 p.2 q.2
  obtain ⟨φ,act⟩ := arbitrary_equal_gram_actual_span_transport x y ht
  have hX : Submodule.span ℂ (Set.range x)=⊤ := by
    convert actual_one_relation_conjugate_first_rows_span_virtual_primed_space I l hnz i k hi hk sep using 1
    congr 1
    ext z
    constructor
    · rintro ⟨⟨a,b⟩,rfl⟩
      have H : F b∈actualPureOneRelationSpace I := by
        rw [←rangeEq]
        exact LinearMap.mem_range_self F b
      exact ⟨a,⟨F b,H⟩,rfl⟩
    · rintro ⟨a,w,rfl⟩
      have H : (w:ι→ℂ)∈LinearMap.range F := by rw [rangeEq]; exact w.property
      obtain ⟨b,hb⟩ := H
      refine ⟨(a,b),?_⟩
      change (WithLp.equiv 2 _).symm (fun j=>star (l j a)*F b j)=_
      rw [hb]
  have hY : Set.range y={z | ∃ a b,Cp a b=z} := by
    ext z
    constructor
    · rintro ⟨⟨a,b⟩,rfl⟩; exact ⟨a,b,rfl⟩
    · rintro ⟨a,b,rfl⟩; exact ⟨(a,b),rfl⟩
  let V := Submodule.span ℂ {z | ∃ a b,Cp a b=z}
  let Φ : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] V :=
    (LinearIsometryEquiv.ofTop (EuclideanSpace ℂ ι) _ hX).symm.trans
      (φ.trans (LinearIsometryEquiv.ofEq _ _ (congrArg (Submodule.span ℂ) hY)))
  let v0 := EuclideanSpace.basisFun ι ℂ
  let vp := v0.map Φ
  refine ⟨vp,?_⟩
  intro j a b
  have H : (Φ (x (a,b)):E')=Cp a b := by exact act (a,b)
  rw [← H]
  change ⟪Φ (v0 j),Φ (x (a,b))⟫_ℂ=_
  rw [Φ.inner_map_map,←v0.repr_apply_apply]
  rfl

#print axioms actual_one_relation_has_primed_orthonormal_product_rows
end PPTRank
