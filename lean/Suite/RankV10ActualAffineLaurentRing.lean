import Suite.RankV10ActualLaurentChartDehomogenization
namespace PPTRank
open scoped BigOperators

/-- The actual affine chart coefficient subalgebra inside the common
Segre Laurent ring, with exactly the selected coordinate inversions. -/
noncomputable def actualSegreAffineLaurentRing {I J R : Type*}
    [Fintype I] [Fintype J] [CommRing R]
    (s : Finset I) (t : Finset J) (i : I) (j : J) : Subalgebra R (SegreLaurentRing I J R) := by
  classical
  refine
    { carrier := {f | segreAffineLaurentCoefficients s t i j f}
      algebraMap_mem' := ?hMap
      add_mem' := ?hAdd
      mul_mem' := ?hMul }
  case hMap =>
    intro r a ha
    change a∈(AddMonoidAlgebra.single (0:SegreLaurentExponent I J) r).support at ha
    have H : a=0 := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
    subst a
    simp [cechLaurentNegativeSupport]
  case hAdd =>
    intro f g hf hg a ha
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with ha|ha
    · exact hf a ha
    · exact hg a ha
  case hMul =>
    intro f g hf hg a ha
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_mul f g ha)
    obtain ⟨hb₁,hb₂,hb₃,hb₄⟩ := hf b hb
    obtain ⟨hc₁,hc₂,hc₃,hc₄⟩ := hg c hc
    refine ⟨by change b.1 i+c.1 i=0; rw [hb₁,hc₁,add_zero],
      by change b.2 j+c.2 j=0; rw [hb₂,hc₂,add_zero],?_,?_⟩
    · intro x hx
      have h : b.1 x+c.1 x < 0 := by simpa [cechLaurentNegativeSupport] using hx
      have ho : b.1 x < 0 ∨ c.1 x < 0 := by omega
      rcases ho with H|H
      · exact hb₃ (by simp [cechLaurentNegativeSupport,H])
      · exact hc₃ (by simp [cechLaurentNegativeSupport,H])
    · intro x hx
      have h : b.2 x+c.2 x < 0 := by simpa [cechLaurentNegativeSupport] using hx
      have ho : b.2 x < 0 ∨ c.2 x < 0 := by omega
      rcases ho with H|H
      · exact hb₄ (by simp [cechLaurentNegativeSupport,H])
      · exact hc₄ (by simp [cechLaurentNegativeSupport,H])

/-- Dehomogenization of a genuine cell gives an element of the exact
affine ring, not only a Laurent rational expression. -/
noncomputable def actualSegreLaurentToAffineRing {I J R : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R]
    (s : Finset I) (t : Finset J) (i : I) (j : J) (u v : ℤ)
    (f : SegreLaurentRing I J R) (hf : segreLaurentCell s t u v f) :
    actualSegreAffineLaurentRing s t i j (R:=R) :=
  ⟨segreLaurentDehomogenize i j f,
    segre_laurent_dehomogenize_preserves_actual_chart_support s t i j u v f hf⟩

#print axioms actualSegreAffineLaurentRing
#print axioms actualSegreLaurentToAffineRing
end PPTRank
