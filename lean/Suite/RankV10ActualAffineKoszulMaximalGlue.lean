import Suite.RankV10ExteriorKoszulFockRepresentation
import Suite.RankV10CoordinateKoszulLocalizesExact
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.AtPrime
namespace PPTRank
open scoped BigOperators

/-- Affine local-to-global for the *literal weighted polynomial
cochains*: actual homogeneous primitives in all maximal stalk rings
give a homogeneous primitive in the original coordinate ring. -/
theorem actual_affine_koszul_homogeneous_primitives_glue_at_maximals
    {K S : Type*} [Fintype K] [LinearOrder K] [CommRing S] [IsDomain S]
    (w : K→S) (n : ℕ) (z : Finset K→S)
    (hLocal : ∀ (P : Ideal S) [P.IsMaximal],
      ∃ a : Finset K→Localization.AtPrime P,
        (∀ k,k.card+1≠n→a k=0) ∧
        ∀ k,weightedKoszulDifferential (fun i => algebraMap S (Localization.AtPrime P) (w i)) a k=
          algebraMap S (Localization.AtPrime P) (z k)) :
    ∃ a : Finset K→S,(∀ k,k.card+1≠n→a k=0) ∧
      ∀ k,weightedKoszulDifferential w a k=z k := by
  classical
  let Y : Submodule S (Finset K→S) :=
    { carrier := {a | ∀ k,k.card+1≠n→a k=0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb k h
        change a k+b k=0
        rw [ha k h,hb k h,add_zero]
      smul_mem' := by
        intro r a ha k h
        change r*a k=0
        rw [ha k h,mul_zero] }
  let D := (koszulCreation w).comp Y.subtype
  let I : Ideal S := (LinearMap.range D).comap (LinearMap.toSpanSingleton S (Finset K→S) z)
  have hTop : I=⊤ := by
    by_contra H
    obtain ⟨P,hP,hIP⟩ := I.exists_le_maximal H
    letI : P.IsMaximal := hP
    let L := Localization.AtPrime P
    let f := algebraMap S L
    have hInj : Function.Injective f := by
      apply IsLocalization.injective (M:=P.primeCompl) L
      intro a ha
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun H => ha (H ▸ P.zero_mem))
    obtain ⟨a,haDegree,ha⟩ := hLocal P
    obtain ⟨u,hu⟩ := IsLocalization.exist_integer_multiples_of_finite P.primeCompl a
    choose b hb using hu
    have hB (k : Finset K) : f (b k)=f (u:S)*a k := by
      simpa [f,Algebra.smul_def] using hb k
    have hY : b∈Y := by
      intro k h
      apply hInj
      change f (b k)=f 0
      rw [hB,haDegree k h,mul_zero,map_zero]
    have hD (k : Finset K) : weightedKoszulDifferential w b k=(u:S)*z k := by
      apply hInj
      change f (weightedKoszulDifferential w b k)=f ((u:S)*z k)
      rw [weighted_koszul_differential_ring_map,map_mul]
      change weightedKoszulDifferential (fun i => f (w i)) (fun k => f (b k)) k=f (u:S)*f (z k)
      simp_rw [hB,weighted_koszul_differential_globally_scales]
      rw [ha k]
    have hMem : (u:S)∈I := by
      change (u:S) • z∈LinearMap.range D
      exact ⟨⟨b,hY⟩,funext hD⟩
    exact u.2 (hIP hMem)
  have hz : z∈LinearMap.range D := by
    have h : (1:S)∈I := hTop.symm ▸ Submodule.mem_top
    change (1:S) • z∈LinearMap.range D at h
    rwa [one_smul] at h
  obtain ⟨a,ha⟩ := hz
  exact ⟨a.1,a.2,congrFun ha⟩

#print axioms actual_affine_koszul_homogeneous_primitives_glue_at_maximals
end PPTRank
