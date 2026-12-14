import Suite.PrattV14FrequencyCongruence
import Mathlib.Data.Fintype.BigOperators

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Canonical squarefree CRT coordinates, with projections being
    the ordinary ring reductions, not arbitrary residue bijections. -/
def squarefreeCRTMap (D : ℕ) : ZMod D → ((p : ↥D.primeFactors) → ZMod p.val) :=
  fun a p => ZMod.castHom (Nat.dvd_of_mem_primeFactors p.prop) (ZMod p.val) a

theorem squarefreeCRTMap_injective (D : ℕ) (hD : Squarefree D) :
    Function.Injective (squarefreeCRTMap D) := by
  haveI : NeZero D := ⟨hD.ne_zero⟩
  intro a b Hab
  let z := a-b
  suffices H : z=0 by exact sub_eq_zero.mp H
  have Hd : D ∣ z.val := (squarefree_dvd_iff_all_primeFactors hD).mpr (fun p hp => by
    have hd : p ∣ D := Nat.dvd_of_mem_primeFactors hp
    have HE := congrFun Hab ⟨p,hp⟩
    change ZMod.castHom hd (ZMod p) a = ZMod.castHom hd (ZMod p) b at HE
    have HH : ZMod.castHom hd (ZMod p) z=0 := by
      change ZMod.castHom hd (ZMod p) (a-b) = 0
      rw [map_sub,HE,sub_self]
    have Hnat : ((z.val : ℕ) : ZMod p)=0 := by
      calc
        _ = ZMod.castHom hd (ZMod p) ((z.val : ℕ) : ZMod D) := (map_natCast _ _).symm
        _ = 0 := by rw [ZMod.natCast_zmod_val]; exact HH
    exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp Hnat)
  have HH := (ZMod.natCast_zmod_eq_zero_iff_dvd z.val D).mpr Hd
  simpa only [ZMod.natCast_zmod_val] using HH

theorem squarefreeCRTMap_bijective (D : ℕ) (hD : Squarefree D) :
    Function.Bijective (squarefreeCRTMap D) := by
  classical
  letI : NeZero D := ⟨hD.ne_zero⟩
  letI (p : ↥D.primeFactors) : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.prop).ne_zero⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨squarefreeCRTMap_injective D hD,?_⟩
  rw [ZMod.card,Fintype.card_pi]
  simp only [ZMod.card]
  exact ((Finset.prod_coe_sort D.primeFactors (fun p => p)).trans (Nat.prod_primeFactors_of_squarefree hD)).symm

def squarefreeCRT (D : ℕ) (hD : Squarefree D) : ZMod D ≃ ((p : ↥D.primeFactors) → ZMod p.val) :=
  Equiv.ofBijective (squarefreeCRTMap D) (squarefreeCRTMap_bijective D hD)

@[simp] theorem squarefreeCRT_apply (D : ℕ) (hD : Squarefree D) (a : ZMod D) (p : ↥D.primeFactors) :
    squarefreeCRT D hD a p = ZMod.castHom (Nat.dvd_of_mem_primeFactors p.prop) (ZMod p.val) a := rfl

#print axioms squarefreeCRTMap_bijective
end
end Pratt
