import Suite.RankV10ActualSharedAxisHyperplane
namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2500000
/-- Orthogonality to the literal projected neighbor line implies
orthogonality to the whole neighboring normal space. -/
theorem projected_incidence_orthogonality_extends_to_neighbor
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (K L : Submodule ℂ E) (a b : E) (ha : a∈K)
    (hImage : projectedGramSubspace K L≤Submodule.span ℂ ({b}:Set E))
    (hOrth : ⟪a,b⟫_ℂ=0) :
    ∀ y∈L, ⟪a,y⟫_ℂ=0 := by
  intro y hy
  have hZ := (Submodule.mem_orthogonal K _).mp (K.sub_orthogonalProjection_mem_orthogonal y) a ha
  change ⟪a,y-(K.orthogonalProjection y:E)⟫_ℂ=0 at hZ
  rw [inner_sub_right,sub_eq_zero] at hZ
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (hImage ⟨y,hy,rfl⟩)
  change t • b=(K.orthogonalProjection y:E) at ht
  rw [hZ,←ht,inner_smul_right,hOrth,mul_zero]

/-- Off-diagonal connector incidence orthogonality follows from the
actual endpoint alternatives and the corresponding actual projection
lines in the source's skew proof. -/
theorem actual_skew_connector_cross_orthogonality
    {E K P Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : K → Submodule ℂ E) (p : K → P) (q : K → Q)
    (a b aHat bHat : K → E)
    (hA : ∀ k,aHat k∈L k) (hB : ∀ k,bHat k∈L k)
    (hOA : ∀ k,⟪aHat k,b k⟫_ℂ=0) (hOB : ∀ k,⟪bHat k,a k⟫_ℂ=0)
    (hGeometry : ∀ k l, k≠l →
      (L l ≤ (L k)ᗮ) ∨
      (p k=p l ∧ projectedGramSubspace (L k) (L l)≤Submodule.span ℂ ({b k}:Set E)) ∨
      (q k=q l ∧ projectedGramSubspace (L l) (L k)≤Submodule.span ℂ ({a l}:Set E))) :
    ∀ k l, k≠l → ⟪aHat k,bHat l⟫_ℂ=0 := by
  intro k l hkl
  rcases hGeometry k l hkl with h|⟨_,h⟩|⟨_,h⟩
  · exact (Submodule.mem_orthogonal _ _).mp (h (hB l)) _ (hA k)
  · exact projected_incidence_orthogonality_extends_to_neighbor _ _ _ _ (hA k) h (hOA k) _ (hB l)
  · rw [←inner_conj_symm,projected_incidence_orthogonality_extends_to_neighbor _ _ _ _ (hB l) h
      (hOB l) _ (hA k),map_zero]

/-- Once the two actual incidences at each connector are orthogonal,
distinct endpoint groups are orthogonal in the old output space. -/
theorem actual_skew_connector_distinct_endpoint_groups_orthogonal
    {E K P Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : K → Submodule ℂ E) (p : K → P) (q : K → Q) (a b : K → E)
    (hA : ∀ k,a k∈L k) (hB : ∀ k,b k∈L k)
    (hAB : ∀ k,⟪a k,b k⟫_ℂ=0)
    (hGeometry : ∀ k l, k≠l →
      (L l ≤ (L k)ᗮ) ∨
      (p k=p l ∧ projectedGramSubspace (L k) (L l)≤Submodule.span ℂ ({b k}:Set E)) ∨
      (q k=q l ∧ projectedGramSubspace (L l) (L k)≤Submodule.span ℂ ({a l}:Set E))) :
    (∀ k l, q k≠q l → ⟪a k,a l⟫_ℂ=0) ∧
    (∀ k l, p k≠p l → ⟪b k,b l⟫_ℂ=0) := by
  constructor
  · intro k l h
    have hkl : k≠l := fun H => h (congrArg q H)
    rcases hGeometry k l hkl with hn|⟨_,hn⟩|⟨hc,_⟩
    · exact (Submodule.mem_orthogonal _ _).mp (hn (hA l)) _ (hA k)
    · exact projected_incidence_orthogonality_extends_to_neighbor _ _ _ _ (hA k) hn (hAB k) _ (hA l)
    · exact (h hc).elim
  · intro k l h
    have hkl : k≠l := fun H => h (congrArg p H)
    rcases hGeometry k l hkl with hn|⟨hc,_⟩|⟨_,hn⟩
    · exact (Submodule.mem_orthogonal _ _).mp (hn (hB l)) _ (hB k)
    · exact (h hc).elim
    · have hz : ⟪b l,a l⟫_ℂ=0 := by rw [←inner_conj_symm,hAB l,map_zero]
      rw [←inner_conj_symm,projected_incidence_orthogonality_extends_to_neighbor _ _ _ _ (hB l) hn hz _ (hB k),
        map_zero]
#print axioms projected_incidence_orthogonality_extends_to_neighbor
#print axioms actual_skew_connector_cross_orthogonality
#print axioms actual_skew_connector_distinct_endpoint_groups_orthogonal
end PPTRank
