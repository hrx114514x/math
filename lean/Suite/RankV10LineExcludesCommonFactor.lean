import Suite.RankV10HomogeneousFactor
import Suite.RankV10HomogeneousBinaryRoot

namespace PPTRank
set_option maxHeartbeats 1200000

/-- A family of homogeneous polynomials jointly nonzero everywhere on
a projective line has no common irreducible factor. -/
theorem homogeneous_family_nonvanishing_on_projective_line_is_coprime
    {σ J : Type*} (P : J → MvPolynomial σ ℂ) (d : J → ℕ)
    (hHom : ∀ j, (P j).IsHomogeneous (d j))
    (u v : σ → ℂ) (hu : ∀ t : ℂ, u + t • v ≠ 0) (hv : ∀ t : ℂ, t • u + v ≠ 0)
    (hLine : ∀ (r s : ℂ), r • u + s • v ≠ 0 →
      ∃ j, MvPolynomial.eval (r • u + s • v) (P j) ≠ 0) :
    ∀ g : MvPolynomial σ ℂ, Irreducible g → ¬ ∀ j, g ∣ P j := by
  intro g hg hdiv
  obtain ⟨i,hi⟩ := hLine 1 0 (by simpa using hu 0)
  have hn : P i ≠ 0 := fun h => hi (by rw [h,map_zero])
  obtain ⟨k,hk⟩ := homogeneous_of_dvd_nonzero_homogeneous hn (hHom i) (hdiv i)
  have hpos : 0 < k := by
    by_contra! hh
    have hk0 : k = 0 := by omega
    rw [hk0,← MvPolynomial.totalDegree_zero_iff_isHomogeneous] at hk
    have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hk
    apply hg.not_isUnit
    rw [he]
    apply IsUnit.map
    exact isUnit_iff_ne_zero.mpr (fun hz => hg.ne_zero (by rw [he,hz,map_zero]))
  obtain ⟨w,hw,hzero,r,s,rfl⟩ := positive_homogeneous_has_zero_on_projective_line hk hpos u v hu hv
  obtain ⟨j,hj⟩ := hLine r s hw
  obtain ⟨q,hq⟩ := hdiv j
  exact hj (by rw [hq,map_mul,hzero,zero_mul])

#print axioms homogeneous_family_nonvanishing_on_projective_line_is_coprime
end PPTRank
