import Suite.RankV10CrossedGramOldConservationAndDifferential
import Suite.RankV10ConjugateAffineChart

namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators
set_option maxHeartbeats 2700000

/-- The original exact determinantal count transfers to a
conjugate-related crossed Gram family. Its affine derivatives
therefore have rank at most n+1 without assuming conservation. -/
theorem conjugate_paired_gram_global_differential_bound
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (D : A →ₗ[ℂ] B →ₗ[ℂ] E') (Dp : A → B → E)
    (g : CrossGram (fun a b => C a b) Cp) (gD : CrossGram (fun a b => D a b) Dp)
    (hA : Module.finrank ℂ A = 3) (hE : Module.finrank ℂ E = Module.finrank ℂ B+1)
    (hC : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (hD : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (D.flip b)))
    (hn : 0 < Module.finrank ℂ B)
    (cc : A → A) (cadd : ∀ a b, cc (a+b)=cc a+cc b)
    (cs : ∀ (r : ℂ) a, cc (r • a)=star r • cc a)
    (ci : Function.Involutive cc) (pair : ∀ a b, D (cc a) b = 0 ↔ C a b = 0) :
    ∀ (a : A) (b : B), Module.finrank ℂ (LinearMap.range (productBilinearDifferential D a b)) ≤
      Module.finrank ℂ B+1 := by
  classical
  obtain ⟨L,a₀,d,t,hL,hInf,hOld,hSum⟩ := actual_old_crossed_gram_chart_has_exact_multiplicity C Cp g hA hE hC
  obtain ⟨M,e,hM,hM₀,he⟩ := conjugate_affine_chart_transfer cc cadd cs ci L a₀ hL d
  let cj (x : Fin 2 → ℂ) : Fin 2 → ℂ := fun i => star (x i)
  have hcj : Function.Involutive cj := by intro x; funext i; simp [cj]
  let t' := t.image cj
  let eqT : t ≃ t' := Equiv.ofBijective (fun x => ⟨cj x,Finset.mem_image.mpr ⟨x,x.2,rfl⟩⟩)
    ⟨fun x y h => Subtype.ext (hcj.injective (congrArg Subtype.val h)),
      fun y => by
        obtain ⟨x,hx,h⟩ := Finset.mem_image.mp y.2
        exact ⟨⟨x,hx⟩,Subtype.ext h⟩⟩
  have cc0 : cc 0 = 0 := by simpa only [zero_smul,star_zero] using cs 0 (0:A)
  have hInfD (a : A) (b : B) (ha : a ≠ 0) (hb : b ≠ 0) (hMa : M a = 0) : D a b ≠ 0 := by
    intro h
    have hc : cc a ≠ 0 := fun H => ha (ci.injective (H.trans cc0.symm))
    have hl : L (cc a) = 0 := by
      rw [hM] at hMa
      simpa only [star_star,star_zero] using congrArg star hMa
    exact hInf (cc a) b hc hb hl ((pair (cc a) b).mp (by rw [ci a]; exact h))
  have hOldD (x : Fin 2 → ℂ) (hx : x ∈ t') : ∃ y, y ≠ 0 ∧ D (cc a₀ +(e x : A)) y = 0 := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w,hw,hwy⟩ := (hOld y).mp hy
    exact ⟨w,hw,by rw [he y]; exact (pair _ _).mpr hwy⟩
  have hK (x : t) :
      LinearMap.ker (D (cc a₀+(e ((eqT x).1) : A))) = LinearMap.ker (C (a₀+(d x.1 : A))) := by
    change LinearMap.ker (D (cc a₀+(e (cj x) : A))) = _
    rw [he x]
    ext y
    exact pair _ _
  have hSumD : (∑ x : t', (Module.finrank ℂ (LinearMap.ker (D (cc a₀ +(e x.1 : A))))+1).choose 2) =
      (Module.finrank ℂ B+1).choose 2 := by
    rw [← hSum]
    symm
    apply Fintype.sum_equiv eqT
    intro x
    rw [hK]
  intro a b
  exact actual_crossed_gram_differential_le_of_saturated_chart D Dp gD hA hD hn M (cc a₀) hM₀ e
    t' hInfD hOldD hSumD (a,b)

#print axioms conjugate_paired_gram_global_differential_bound
end PPTRank
