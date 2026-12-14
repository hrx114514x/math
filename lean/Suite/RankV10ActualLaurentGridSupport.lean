import Suite.RankV10ProductCechSupportedMonomial
import Suite.RankV10ActualCechLaurentCochains
import Mathlib.Algebra.MonoidAlgebra.Support
namespace PPTRank
open scoped BigOperators

abbrev SegreLaurentExponent (I J : Type*) := (I→ℤ)×(J→ℤ)
abbrev SegreLaurentRing (I J R : Type*) [CommRing R] := AddMonoidAlgebra R (SegreLaurentExponent I J)

/-- A true Laurent section on an actual product coordinate intersection,
with precise bidegree and no poles outside that intersection. -/
def segreLaurentCell {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]
    (s : Finset I) (t : Finset J) (u v : ℤ) (f : SegreLaurentRing I J R) : Prop :=
  ∀ a∈f.support, productCechMonomialAllowed (cechLaurentNegativeSupport a.1)
    (cechLaurentNegativeSupport a.2) s t ∧ (∑ i,a.1 i)=u ∧ (∑ i,a.2 i)=v

theorem segre_laurent_cell_zero {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]
    (s : Finset I) (t : Finset J) (u v : ℤ) :
    segreLaurentCell (R:=R) s t u v 0 := by
  intro a ha
  simp at ha

theorem segre_laurent_cell_add {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]
    {s : Finset I} {t : Finset J} {u v : ℤ} {f g : SegreLaurentRing I J R}
    (hf : segreLaurentCell s t u v f) (hg : segreLaurentCell s t u v g) :
    segreLaurentCell s t u v (f+g) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (Finsupp.support_add ha) with ha|ha
  · exact hf a ha
  · exact hg a ha

theorem segre_laurent_cell_neg {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]
    {s : Finset I} {t : Finset J} {u v : ℤ} {f : SegreLaurentRing I J R}
    (hf : segreLaurentCell s t u v f) : segreLaurentCell s t u v (-f) := by
  intro a ha
  apply hf a
  change a∈((-(f : SegreLaurentExponent I J→₀R))).support at ha
  rwa [Finsupp.support_neg] at ha

theorem segre_laurent_cell_signed {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]
    {s : Finset I} {t : Finset J} {u v : ℤ} {f : SegreLaurentRing I J R}
    (hf : segreLaurentCell s t u v f) (n : ℕ) :
    segreLaurentCell s t u v ((-1:SegreLaurentRing I J R)^n*f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ,mul_neg_one,neg_mul]
    exact segre_laurent_cell_neg ih

theorem segre_laurent_cell_restrict {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]
    {s s' : Finset I} {t t' : Finset J} {u v : ℤ} {f : SegreLaurentRing I J R}
    (hs : s⊆s') (ht : t⊆t') (hf : segreLaurentCell s t u v f) :
    segreLaurentCell s' t' u v f := by
  intro a ha
  obtain ⟨⟨ha₁,ha₂,hs₁,hs₂⟩,hu,hv⟩ := hf a ha
  exact ⟨⟨ha₁.trans hs,ha₂.trans ht,hs₁.mono hs,hs₂.mono ht⟩,hu,hv⟩

/-- Multiplying by actual nonnegative-coordinate polynomials only shifts
the bidegree.  It cannot create poles on any chosen affine patch. -/
theorem segre_laurent_cell_mul_nonnegative {I J R : Type*}
    [Fintype I] [Fintype J] [CommRing R]
    {s : Finset I} {t : Finset J} {u v r q : ℤ} {f g : SegreLaurentRing I J R}
    (hf : segreLaurentCell s t u v f)
    (hg : ∀ a∈g.support,(∀ i,0≤a.1 i) ∧ (∀ i,0≤a.2 i) ∧ (∑ i,a.1 i)=r ∧ (∑ i,a.2 i)=q) :
    segreLaurentCell s t (r+u) (q+v) (g*f) := by
  classical
  intro a ha
  obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_mul g f ha)
  obtain ⟨hb₁,hb₂,hr,hq⟩ := hg b hb
  obtain ⟨⟨hc₁,hc₂,hs,ht⟩,hu,hv⟩ := hf c hc
  have H₁ : cechLaurentNegativeSupport (b+c).1⊆s := by
    intro i hi
    apply hc₁
    have h : b.1 i+c.1 i<0 := by simpa [cechLaurentNegativeSupport] using hi
    have h' : c.1 i<0 := by have H := hb₁ i; omega
    simpa [cechLaurentNegativeSupport] using h'
  have H₂ : cechLaurentNegativeSupport (b+c).2⊆t := by
    intro i hi
    apply hc₂
    have h : b.2 i+c.2 i<0 := by simpa [cechLaurentNegativeSupport] using hi
    have h' : c.2 i<0 := by have H := hb₂ i; omega
    simpa [cechLaurentNegativeSupport] using h'
  refine ⟨⟨H₁,H₂,hs,ht⟩,?_,?_⟩
  · change (∑ i,(b.1 i+c.1 i))=r+u
    rw [Finset.sum_add_distrib,hr,hu]
  · change (∑ i,(b.2 i+c.2 i))=q+v
    rw [Finset.sum_add_distrib,hq,hv]

#print axioms segre_laurent_cell_mul_nonnegative
end PPTRank
