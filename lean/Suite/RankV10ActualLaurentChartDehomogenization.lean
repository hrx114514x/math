import Suite.RankV10ActualLaurentGridSupport
import Mathlib.Algebra.MonoidAlgebra.MapDomain
namespace PPTRank
open scoped BigOperators

/-- Forget the exponent of the inverted pivot coordinate. -/
def segreErasePivotExponent {I : Type*} [DecidableEq I] (i : I) (a : I→ℤ) : I→ℤ :=
  fun j => if j=i then 0 else a j

/-- Recover the pivot exponent from the prescribed homogeneous total. -/
def segreRestorePivotExponent {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (d : ℤ) (a : I→ℤ) : I→ℤ :=
  fun j => if j=i then d-(∑ h∈Finset.univ.erase i,a h) else a j

theorem segre_restore_erase_pivot_of_degree
    {I : Type*} [Fintype I] [DecidableEq I] (i : I) (a : I→ℤ) (d : ℤ)
    (h : ∑ j,a j=d) :
    segreRestorePivotExponent i d (segreErasePivotExponent i a)=a := by
  classical
  funext j
  by_cases H : j=i
  · subst j
    have he : (∑ h∈Finset.univ.erase i,segreErasePivotExponent i a h)=∑ h∈Finset.univ.erase i,a h := by
      apply Finset.sum_congr rfl
      intro z hz
      simp [segreErasePivotExponent,(Finset.mem_erase.mp hz).1]
    rw [show segreRestorePivotExponent i d (segreErasePivotExponent i a) i=d-(∑ h∈Finset.univ.erase i,segreErasePivotExponent i a h) by simp [segreRestorePivotExponent],he]
    have H := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
    rw [h] at H
    omega
  · simp [segreRestorePivotExponent,segreErasePivotExponent,H]

theorem segre_erase_restore_pivot_of_zero
    {I : Type*} [Fintype I] [DecidableEq I] (i : I) (a : I→ℤ) (d : ℤ)
    (h : a i=0) :
    segreErasePivotExponent i (segreRestorePivotExponent i d a)=a := by
  funext j
  by_cases H : j=i
  · subst j
    simp [segreErasePivotExponent,h]
  · simp [segreErasePivotExponent,segreRestorePivotExponent,H]

/-- Actual dehomogenization on the common Laurent ring: forget the two
chosen inverted pivot exponents, retaining all affine coordinate
exponents. The map is multiplicative, unlike homogenization at one fixed twist. -/
def segreDehomogenizationExponent
    {I J : Type*} [DecidableEq I] [DecidableEq J] (i : I) (j : J) :
    SegreLaurentExponent I J→+SegreLaurentExponent I J where
  toFun a := (segreErasePivotExponent i a.1,segreErasePivotExponent j a.2)
  map_zero' := by
    apply Prod.ext <;> funext x <;> simp [segreErasePivotExponent]
  map_add' a b := by
    apply Prod.ext <;> funext x <;> simp [segreErasePivotExponent] <;> split_ifs <;> simp

noncomputable def segreLaurentDehomogenize {I J R : Type*}
    [DecidableEq I] [DecidableEq J] [CommRing R] (i : I) (j : J) :
    SegreLaurentRing I J R→+*SegreLaurentRing I J R :=
  AddMonoidAlgebra.mapDomainRingHom R (segreDehomogenizationExponent i j)

noncomputable def segreLaurentRehomogenize {I J R : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R]
    (i : I) (j : J) (u v : ℤ) (f : SegreLaurentRing I J R) : SegreLaurentRing I J R :=
  Finsupp.mapDomain (fun a : SegreLaurentExponent I J =>
    (segreRestorePivotExponent i u a.1,segreRestorePivotExponent j v a.2)) f

/-- The true Laurent chart operation loses no information on a
homogeneous cell; rehomogenization is a literal left inverse. -/
theorem segre_laurent_rehom_dehom_eq_of_cell
    {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R]
    (s : Finset I) (t : Finset J) (i : I) (j : J) (u v : ℤ) (f : SegreLaurentRing I J R)
    (hf : segreLaurentCell s t u v f) :
    segreLaurentRehomogenize i j u v (segreLaurentDehomogenize i j f)=f := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain (segreDehomogenizationExponent i j) f)=f
  rw [←Finsupp.mapDomain_comp]
  conv_rhs => rw [←Finsupp.mapDomain_id (v:=f)]
  apply Finsupp.mapDomain_congr
  intro a ha
  obtain ⟨_,hu,hv⟩ := hf a ha
  change (segreRestorePivotExponent i u (segreErasePivotExponent i a.1),
    segreRestorePivotExponent j v (segreErasePivotExponent j a.2))=a
  rw [segre_restore_erase_pivot_of_degree i a.1 u hu,segre_restore_erase_pivot_of_degree j a.2 v hv]

theorem segre_restore_pivot_has_prescribed_degree
    {I : Type*} [Fintype I] [DecidableEq I] (i : I) (a : I→ℤ) (d : ℤ) :
    (∑ j,segreRestorePivotExponent i d a j)=d := by
  classical
  have H := Finset.sum_erase_add Finset.univ (segreRestorePivotExponent i d a) (Finset.mem_univ i)
  rw [←H]
  have he : (∑ h∈Finset.univ.erase i,segreRestorePivotExponent i d a h)=∑ h∈Finset.univ.erase i,a h := by
      apply Finset.sum_congr rfl
      intro z hz
      simp [segreRestorePivotExponent,(Finset.mem_erase.mp hz).1]
  rw [he]
  simp [segreRestorePivotExponent]

/-- Actual affine Laurent coefficients in the chosen pivot chart. -/
def segreAffineLaurentCoefficients {I J R : Type*}
    [Fintype I] [Fintype J] [CommRing R]
    (s : Finset I) (t : Finset J) (i : I) (j : J) (f : SegreLaurentRing I J R) : Prop :=
  ∀ a∈f.support, a.1 i=0 ∧ a.2 j=0 ∧
    cechLaurentNegativeSupport a.1⊆s ∧ cechLaurentNegativeSupport a.2⊆t

theorem segre_laurent_dehomogenize_preserves_actual_chart_support
    {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R]
    (s : Finset I) (t : Finset J) (i : I) (j : J) (u v : ℤ) (f : SegreLaurentRing I J R)
    (hf : segreLaurentCell s t u v f) :
    segreAffineLaurentCoefficients s t i j (segreLaurentDehomogenize i j f) := by
  classical
  intro a ha
  change a∈(Finsupp.mapDomain (segreDehomogenizationExponent i j) f).support at ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
  rcases hf b hb with ⟨⟨h₁,h₂,_,_⟩,_,_⟩
  refine ⟨by simp [segreDehomogenizationExponent,segreErasePivotExponent],
    by simp [segreDehomogenizationExponent,segreErasePivotExponent],?_,?_⟩
  · intro x hx
    apply h₁
    by_cases H : x=i <;> simpa [segreDehomogenizationExponent,segreErasePivotExponent,cechLaurentNegativeSupport,H] using hx
  · intro x hx
    apply h₂
    by_cases H : x=j <;> simpa [segreDehomogenizationExponent,segreErasePivotExponent,cechLaurentNegativeSupport,H] using hx

/-- Rehomogenizing a true affine Laurent coefficient family stays
inside its coordinate intersection and gives the prescribed twists. -/
theorem segre_laurent_rehomogenize_valid_of_affine_chart
    {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R]
    (s : Finset I) (t : Finset J) (i : I) (j : J) (hi : i∈s) (hj : j∈t) (u v : ℤ)
    (f : SegreLaurentRing I J R) (hf : segreAffineLaurentCoefficients s t i j f) :
    segreLaurentCell s t u v (segreLaurentRehomogenize i j u v f) := by
  classical
  intro a ha
  unfold segreLaurentRehomogenize at ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
  obtain ⟨_,_,h₁,h₂⟩ := hf b hb
  refine ⟨⟨?_,?_,⟨i,hi⟩,⟨j,hj⟩⟩,segre_restore_pivot_has_prescribed_degree i b.1 u,
    segre_restore_pivot_has_prescribed_degree j b.2 v⟩
  · intro x hx
    by_cases h : x=i
    · exact h.symm ▸ hi
    · exact h₁ (by simpa [cechLaurentNegativeSupport,segreRestorePivotExponent,h] using hx)
  · intro x hx
    by_cases h : x=j
    · exact h.symm ▸ hj
    · exact h₂ (by simpa [cechLaurentNegativeSupport,segreRestorePivotExponent,h] using hx)

theorem segre_laurent_dehom_rehom_eq_of_affine_chart
    {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R]
    (s : Finset I) (t : Finset J) (i : I) (j : J) (u v : ℤ) (f : SegreLaurentRing I J R)
    (hf : segreAffineLaurentCoefficients s t i j f) :
    segreLaurentDehomogenize i j (segreLaurentRehomogenize i j u v f)=f := by
  change Finsupp.mapDomain (segreDehomogenizationExponent i j) (Finsupp.mapDomain _ f)=f
  rw [←Finsupp.mapDomain_comp]
  conv_rhs => rw [←Finsupp.mapDomain_id (v:=f)]
  apply Finsupp.mapDomain_congr
  intro a ha
  obtain ⟨h₁,h₂,_,_⟩ := hf a ha
  change (segreErasePivotExponent i (segreRestorePivotExponent i u a.1),
    segreErasePivotExponent j (segreRestorePivotExponent j v a.2))=a
  rw [segre_erase_restore_pivot_of_zero i a.1 u h₁,segre_erase_restore_pivot_of_zero j a.2 v h₂]

#print axioms segre_laurent_dehomogenize_preserves_actual_chart_support
#print axioms segre_laurent_rehomogenize_valid_of_affine_chart
#print axioms segre_laurent_dehom_rehom_eq_of_affine_chart
#print axioms segre_laurent_rehom_dehom_eq_of_cell
end PPTRank
