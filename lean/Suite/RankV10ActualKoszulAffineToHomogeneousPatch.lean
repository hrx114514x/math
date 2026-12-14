import Suite.RankV10ActualLaurentChartDehomogenization
import Suite.RankV10ActualLaurentGridValidity
import Suite.RankV10CoordinateKoszulLocalizesExact
namespace PPTRank
open scoped BigOperators

/-- A verified affine primitive rehomogenizes to a true primitive of
the original bihomogeneous local Koszul cycle. The result preserves
negative-coordinate supports and the exact exterior degree. -/
theorem actual_koszul_affine_to_homogeneous_patch_primitive
    {I J K R : Type*} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    [LinearOrder K] [CommRing R]
    (s : Finset I) (t : Finset J) (i : I) (j : J) (hi : i∈s) (hj : j∈t)
    (w : K→SegreLaurentRing I J R)
    (hw : ∀ k,∀ a∈(w k).support,
      (∀ q,0≤a.1 q) ∧ (∀ q,0≤a.2 q) ∧ (∑ q,a.1 q)=1 ∧ (∑ q,a.2 q)=1)
    (ell : SegreLaurentRing I J R) (r : ℤ)
    (hell : ∀ a∈ell.support,
      (∀ q,0≤a.1 q) ∧ (∀ q,0≤a.2 q) ∧ (∑ q,a.1 q)=r ∧ (∑ q,a.2 q)=0)
    (p : ℕ) (u v : ℤ) (c : Finset K→SegreLaurentRing I J R)
    (hc : ∀ k,segreLaurentCell s t u v (c k))
    (hcDegree : ∀ k,k.card≠p→c k=0)
    (a : Finset K→SegreLaurentRing I J R)
    (ha : ∀ k,segreAffineLaurentCoefficients s t i j (a k))
    (haDegree : ∀ k,k.card+1≠p→a k=0)
    (hEq : ∀ k,weightedKoszulDifferential (fun z => segreLaurentDehomogenize i j (w z)) a k=
      segreLaurentDehomogenize i j (ell*c k)) :
    ∃ e : Finset K→SegreLaurentRing I J R,
      (∀ k,segreLaurentCell s t (r+u-1) (v-1) (e k)) ∧
      (∀ k,k.card+1≠p→e k=0) ∧ ∀ k,weightedKoszulDifferential w e k=ell*c k := by
  classical
  let h := segreLaurentDehomogenize (R:=R) i j
  let e (k : Finset K) := segreLaurentRehomogenize i j (r+u-1) (v-1) (a k)
  have hE (k : Finset K) : segreLaurentCell s t (r+u-1) (v-1) (e k) :=
    segre_laurent_rehomogenize_valid_of_affine_chart s t i j hi hj _ _ (a k) (ha k)
  have hEvalE (k : Finset K) : h (e k)=a k :=
    segre_laurent_dehom_rehom_eq_of_affine_chart s t i j _ _ (a k) (ha k)
  refine ⟨e,hE,?_,?_⟩
  · intro k hk
    dsimp [e,segreLaurentRehomogenize]
    rw [haDegree k hk,Finsupp.mapDomain_zero]
  · intro k
    have hL : segreLaurentCell s t (r+u) v (weightedKoszulDifferential w e k) := by
      unfold weightedKoszulDifferential
      apply segreLaurentCell_sum
      intro z hz
      rw [mul_assoc]
      apply segre_laurent_cell_signed
      have H := segre_laurent_cell_mul_nonnegative (hE (k.erase z)) (hw z)
      have h₁ : (1:ℤ)+(r+u-1)=r+u := by omega
      have h₂ : (1:ℤ)+(v-1)=v := by omega
      rwa [h₁,h₂] at H
    have hR : segreLaurentCell s t (r+u) v (ell*c k) := by
      have H := segre_laurent_cell_mul_nonnegative (hc k) hell
      simpa only [zero_add] using H
    have H : h (weightedKoszulDifferential w e k)=h (ell*c k) := by
      rw [weighted_koszul_differential_ring_map]
      change weightedKoszulDifferential (fun z => h (w z)) (fun z => h (e z)) k=h (ell*c k)
      simp_rw [hEvalE]
      exact hEq k
    have H' := congrArg (segreLaurentRehomogenize i j (r+u) v) H
    exact (segre_laurent_rehom_dehom_eq_of_cell s t i j _ _ _ hL).symm.trans
      (H'.trans (segre_laurent_rehom_dehom_eq_of_cell s t i j _ _ _ hR))

#print axioms actual_koszul_affine_to_homogeneous_patch_primitive
end PPTRank
