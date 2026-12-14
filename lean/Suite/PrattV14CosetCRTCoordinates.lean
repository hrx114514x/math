import Suite.PrattV14CosetUniform
import Suite.PrattV14PrimeCRT

namespace Pratt
noncomputable section
set_option maxHeartbeats 650000

def residueReductionLeft (d c : ℕ) : ZMod (d*c) →+* ZMod d :=
  ZMod.castHom (dvd_mul_right d c) (ZMod d)

def residueReductionRight (d c : ℕ) : ZMod (d*c) →+* ZMod c :=
  ZMod.castHom (dvd_mul_left c d) (ZMod c)

/-- Fixing the complementary residue class leaves precisely the free
    CRT modulus; the equivalence is the ordinary reduction modulo d. -/
def fixedComplementCRTFiber (d c : ℕ) (h : d.Coprime c) (a₀ : ZMod c) :
    {a : ZMod (d*c) // residueReductionRight d c a=a₀} ≃ ZMod d := by
  let C := ZMod.chineseRemainder h
  have hL (a : ZMod (d*c)) : (C a).1 = residueReductionLeft d c a :=
    Prod.fst_zmod_cast a
  have hR (a : ZMod (d*c)) : (C a).2 = residueReductionRight d c a :=
    Prod.snd_zmod_cast a
  refine
    { toFun := fun a => residueReductionLeft d c a.val
      invFun := fun b => ⟨C.symm (b,a₀),?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · simpa only [hR] using (congrArg Prod.snd (C.apply_symm_apply (b,a₀)))
  · intro a
    apply Subtype.ext
    apply C.injective
    rw [C.apply_symm_apply]
    exact Prod.ext (hL a.val).symm (a.prop.symm.trans (hR a.val).symm)
  · intro b
    simpa only [hL] using (congrArg Prod.fst (C.apply_symm_apply (b,a₀)))

theorem fixedComplement_reduction_val (d c : ℕ) [NeZero d] [NeZero c]
    (a : ZMod (d*c)) (k : ℕ) (hk : k<c) :
    residueReductionRight d c a = (k:ZMod c) ↔ a.val%c=k := by
  have he : residueReductionRight d c a = (a.val:ZMod c) := by
    calc
      _ = residueReductionRight d c ((a.val:ℕ):ZMod (d*c)) :=
        congrArg (residueReductionRight d c) a.natCast_zmod_val.symm
      _ = _ := map_natCast _ _
  rw [he,ZMod.eq_iff_modEq_nat]
  change a.val%c=k%c ↔ _
  rw [Nat.mod_eq_of_lt hk]

/-- Free prime coordinates inside the literal coset modulo c are
    exactly the coordinates of squarefree d. This is a verified
    conditional-transport step, not a heuristic independence claim. -/
def literalCosetFreePrimeEquiv (d c k : ℕ) [NeZero d] [NeZero c]
    (hk : k<c) (hD : Squarefree d) (h : d.Coprime c) :
    {a : ZMod (d*c) // a.val%c=k} ≃ ((p : ↥d.primeFactors)→ZMod p.val) :=
  ((Equiv.refl (ZMod (d*c))).subtypeEquiv
      (fun a => (fixedComplement_reduction_val d c a k hk).symm)).trans
    ((fixedComplementCRTFiber d c h (k:ZMod c)).trans (squarefreeCRT d hD))

theorem literalCosetFreePrimeEquiv_apply (d c k : ℕ) [NeZero d] [NeZero c]
    (hk : k<c) (hD : Squarefree d) (h : d.Coprime c)
    (a : {a : ZMod (d*c) // a.val%c=k}) (p : ↥d.primeFactors) :
    literalCosetFreePrimeEquiv d c k hk hD h a p =
      ZMod.castHom ((Nat.dvd_of_mem_primeFactors p.prop).trans (dvd_mul_right d c))
        (ZMod p.val) a.val := by
  change ZMod.castHom (Nat.dvd_of_mem_primeFactors p.prop) (ZMod p.val)
    (residueReductionLeft d c a.val) = _
  exact DFunLike.congr_fun (ZMod.castHom_comp (Nat.dvd_of_mem_primeFactors p.prop) (dvd_mul_right d c)) a.val

#print axioms fixedComplementCRTFiber
#print axioms literalCosetFreePrimeEquiv_apply
end
end Pratt
