import Suite.RankV10ExteriorCoordinateDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2400000

private noncomputable def pairingRightMap {I : Type*} [Fintype I] (u : I → ℂ) :
    (I → ℂ) →ₗ[ℂ] ℂ where
  toFun v := coordinateHermitianPairing u v
  map_add' v w := by
    simp only [coordinateHermitianPairing,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [coordinateHermitianPairing,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Actual exterior-square partition in skew coordinates. If cross
pairings have vanishing 2×2 determinants and the exact triangular
count is saturated, the wedge vectors of the actual component bases
form a basis of the entire exterior square. -/
theorem actual_exterior_coordinate_partition
    {I J : Type*} [Fintype I] [LinearOrder I] [Fintype J]
    (n : J → ℕ) (v : ∀ j, Fin (n j) → I → ℂ)
    (hON : ∀ j a b, coordinateHermitianPairing (v j a) (v j b) = if a=b then 1 else 0)
    (hCross : ∀ i j, i ≠ j → ∀ a b : Fin (n i), ∀ c d : Fin (n j),
      coordinateHermitianPairing (v i a) (v j c) * coordinateHermitianPairing (v i b) (v j d) =
      coordinateHermitianPairing (v i a) (v j d) * coordinateHermitianPairing (v i b) (v j c))
    (hCount : (∑ j, (n j).choose 2) = (Fintype.card I).choose 2) :
    let P := Σ j, UpperPair (Fin (n j))
    let w (p : P) : skewCoordinateSubspace I :=
      ⟨coordinateWedge (v p.1 p.2.1.1) (v p.1 p.2.1.2),
        coordinate_wedge_mem_skew _ _⟩
    LinearIndependent ℂ w ∧ Submodule.span ℂ (Set.range w) = ⊤ := by
  classical
  let P := Σ j, UpperPair (Fin (n j))
  let w (p : P) : skewCoordinateSubspace I :=
    ⟨coordinateWedge (v p.1 p.2.1.1) (v p.1 p.2.1.2),coordinate_wedge_mem_skew _ _⟩
  have hW (p q : P) : coordinateHermitianPairing (w p : I × I → ℂ) (w q : I × I → ℂ) =
      (if p=q then 2 else 0) := by
    obtain ⟨i,⟨⟨a,b⟩,hab⟩⟩ := p
    obtain ⟨j,⟨⟨c,d⟩,hcd⟩⟩ := q
    change coordinateHermitianPairing (coordinateWedge (v i a) (v i b))
      (coordinateWedge (v j c) (v j d)) = _
    rw [coordinate_wedge_pairing_is_twice_cross_determinant]
    by_cases hij : i=j
    · subst j
      simp only [hON]
      have hswap : ¬(a=d ∧ b=c) := by
        rintro ⟨rfl,rfl⟩
        exact lt_asymm hab hcd
      have fswap : (if a=d then (1:ℂ) else 0) * (if b=c then 1 else 0) = 0 := by
        by_cases H : a=d
        · have H' : b ≠ c := fun h => hswap ⟨H,h⟩
          simp [H,H']
        · simp [H]
      rw [fswap,sub_zero]
      by_cases H : a=c ∧ b=d
      · obtain ⟨rfl,rfl⟩ := H
        simp
      · have hneq : (⟨i,⟨(a,b),hab⟩⟩ : P) ≠ ⟨i,⟨(c,d),hcd⟩⟩ := by
          intro h
          have he := eq_of_heq (Sigma.mk.inj_iff.mp h).2
          exact H (Prod.mk.inj (congrArg Subtype.val he))
        rw [if_neg hneq]
        by_cases H' : a=c
        · have hb : b ≠ d := fun h => H ⟨H',h⟩
          simp [H',hb]
        · simp [H']
    · have hn : (⟨i,⟨(a,b),hab⟩⟩ : P) ≠ ⟨j,⟨(c,d),hcd⟩⟩ :=
        fun h => hij (congrArg Sigma.fst h)
      simp [hCross i j hij,hn]
  have hi : LinearIndependent ℂ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hC p
    let f := (pairingRightMap (w p : I × I → ℂ)).comp (skewCoordinateSubspace I).subtype
    have hh := congrArg f hC
    change f (∑ j, c j • w j) = f 0 at hh
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hh
    have hv (j : P) : f (w j) = if p=j then (2:ℂ) else 0 := hW p j
    simp only [hv,mul_ite,mul_zero] at hh
    have he := Finset.sum_eq_single p (s := (Finset.univ : Finset P))
      (f := fun j => if p=j then c j*(2:ℂ) else 0)
      (fun j _ hj => if_neg (Ne.symm hj)) (by simp)
    rw [he] at hh
    have hh' : c p * (2:ℂ) = 0 := by simpa using hh
    exact (mul_eq_zero.mp hh').resolve_right (by norm_num)
  have hcard : Fintype.card P = Module.finrank ℂ (skewCoordinateSubspace I) := by
    simp only [P,Fintype.card_sigma,card_upper_pair_eq_choose,Fintype.card_fin,
      skew_coordinate_finrank_eq_choose]
    exact hCount
  have hs (h : Fintype.card I ≥ 2) : FiniteDimensional ℂ (skewCoordinateSubspace I) :=
    Module.finite_of_finrank_pos (by rw [skew_coordinate_finrank_eq_choose]; exact Nat.choose_pos h)
  by_cases H : Fintype.card I ≥ 2
  · letI := hs H
    exact ⟨hi,hi.span_eq_top_of_card_eq_finrank' hcard⟩
  · have he : ∀ u : skewCoordinateSubspace I, u=0 := by
      intro u
      apply Subtype.ext
      funext p
      have hp : p.1 = p.2 := by
        letI : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact Subsingleton.elim _ _
      have hy := u.2 p.1 p.2
      obtain ⟨a,b⟩ := p
      change a=b at hp
      subst b
      have h0 : 2 * u.1 (a,a) = 0 := by linear_combination hy
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    exact ⟨hi,eq_top_iff.mpr (fun u _ => he u ▸ Submodule.zero_mem _)⟩

#print axioms actual_exterior_coordinate_partition
end PPTRank
