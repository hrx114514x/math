import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Polynomial.UniqueFactorization
open Polynomial
namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 500000
theorem appendix_irreducible_dvd_frobenius {q : ℕ} [Fact q.Prime]
    (g : (ZMod q)[X]) (irr : Irreducible g) : g ∣ X^(q^g.natDegree)-X := by
  classical
  letI : Fact (Irreducible g) := ⟨irr⟩
  let Q := AdjoinRoot g
  let bb := (AdjoinRoot.powerBasis irr.ne_zero)
  letI : FiniteDimensional (ZMod q) Q := bb.finite
  letI : Finite Q := FiniteDimensional.fintypeOfFintype (ZMod q) (M := Q)
  letI : Fintype Q := Fintype.ofFinite Q
  have hcard : Fintype.card Q = q^g.natDegree := by
    rw [Module.card_eq_pow_finrank (K:=ZMod q), ZMod.card, PowerBasis.finrank bb]
    rfl
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub, map_pow, AdjoinRoot.mk_X, ← hcard, FiniteField.pow_card, sub_self]

theorem appendix_irreducible_of_small_frobenius_coprime {q : ℕ} [Fact q.Prime]
    (f : (ZMod q)[X]) (hp : 0 < f.natDegree)
    (test : ∀ n, 0 < n → n ≤ f.natDegree/2 → IsCoprime f (X^(q^n)-X)) : Irreducible f := by
  classical
  refine ⟨fun h => (Nat.ne_of_gt hp) (natDegree_eq_zero_of_isUnit h),?_⟩
  intro a b hab
  have fn : f ≠ 0 := fun e => (Nat.ne_of_gt hp) (by simp [e])
  have an : a ≠ 0 := fun e => fn (by simp [hab,e])
  have bn : b ≠ 0 := fun e => fn (by simp [hab,e])
  have dd : f.natDegree = a.natDegree+b.natDegree := by rw [hab, natDegree_mul an bn]
  by_contra! h
  have hg (v : (ZMod q)[X]) (vd : v ∣ f) (vn : v≠0) (vu : ¬ IsUnit v)
      (vl : v.natDegree ≤ f.natDegree/2) : False := by
    obtain ⟨g,gi,gd⟩ := WfDvdMonoid.exists_irreducible_factor vu vn
    have gn : 0 < g.natDegree := by
      by_contra! h
      have e := eq_C_of_natDegree_eq_zero (p:=g) (Nat.eq_zero_of_le_zero h)
      have gn0 : g.coeff 0 ≠ 0 := by
        intro z
        exact gi.ne_zero (by simpa [z] using e)
      exact gi.not_isUnit (e ▸ (isUnit_iff_ne_zero.mpr gn0).map C)
    have gl : g.natDegree ≤ f.natDegree/2 := (natDegree_le_of_dvd gd vn).trans vl
    obtain ⟨u,w,hw⟩ := test _ gn gl
    have d1 : g ∣ u*f := dvd_mul_of_dvd_right (gd.trans vd) u
    have d2 : g ∣ w*(X^(q^g.natDegree)-X) :=
      dvd_mul_of_dvd_right (appendix_irreducible_dvd_frobenius g gi) w
    exact gi.not_isUnit (isUnit_of_dvd_one (hw ▸ dvd_add d1 d2))
  by_cases hle : a.natDegree ≤ b.natDegree
  · exact hg a ⟨b,hab⟩ an h.1 (by omega)
  · exact hg b ⟨a,hab.trans (mul_comm _ _)⟩ bn h.2 (by omega)

#print axioms appendix_irreducible_dvd_frobenius
#print axioms appendix_irreducible_of_small_frobenius_coprime
end
end LeanSuite.PPTSlot

