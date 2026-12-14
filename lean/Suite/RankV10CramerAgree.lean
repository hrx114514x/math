import Suite.RankV10CramerCancel

open scoped Matrix
namespace PPTRank
set_option maxHeartbeats 1000000

/-- Actual consistency of square-minor Cramer polynomials comes from a
single common solution over an injective coefficient-ring extension,
such as the rational function field. No equality of ratios or
separate agreement premise is needed. -/
theorem cramer_cross_products_of_shared_solution {R K n I : Type*}
    [CommRing R] [CommRing K] [Fintype n] [DecidableEq n]
    (f : R →+* K) (hf : Function.Injective f)
    (A : I → Matrix n n R) (b : I → n → R) (x : n → K)
    (sol : ∀ i, (f.mapMatrix (A i)) *ᵥ x = f ∘ b i)
    (i j : I) (k : n) :
    (A i).det * (A j).cramer (b j) k = (A i).cramer (b i) k * (A j).det := by
  have hnum (s : I) : f ((A s).cramer (b s) k) = f ((A s).det) * x k := by
    rw [Matrix.cramer_apply, RingHom.map_det]
    have hm : f.mapMatrix ((A s).updateCol k (b s)) =
        (f.mapMatrix (A s)).updateCol k (f ∘ b s) := by
      exact Matrix.map_updateCol f
    rw [hm, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec,
      cramer_num_eq_minor_times_coordinate _ x _ (sol s), ← RingHom.map_det]
  apply hf
  rw [map_mul, map_mul, hnum i, hnum j]
  ring

#print axioms cramer_cross_products_of_shared_solution
end PPTRank
