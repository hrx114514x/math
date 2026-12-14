import Suite.PrattV14PrimeCRT

namespace Pratt
noncomputable section
set_option maxHeartbeats 650000

/-- The true extension of −q⁻¹ to all CRT residues (zero mapped to zero
    separately at each prime). It is a permutation on the entire residue
    space, not only the invertible labels. -/
def squarefreeNegInvPerm (D : ℕ) (hD : Squarefree D) : ZMod D ≃ ZMod D := by
  letI (p : ↥D.primeFactors) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.prop⟩
  exact (squarefreeCRT D hD).trans ((coordinatePerm (fun p : ↥D.primeFactors=>p.val)).trans (squarefreeCRT D hD).symm)

theorem squarefreeNegInv_coordinate (D : ℕ) (hD : Squarefree D) (q : ZMod D)
    (p : ↥D.primeFactors) :
    squarefreeCRT D hD (squarefreeNegInvPerm D hD q) p =
      @negInvPerm p.val ⟨Nat.prime_of_mem_primeFactors p.prop⟩ (squarefreeCRT D hD q p) := by
  simp only [squarefreeNegInvPerm,Equiv.trans_apply,Equiv.apply_symm_apply,coordinate_equation]

theorem squarefreeNegInv_restrict {D d : ℕ} (hD : Squarefree D) (hd : d∣D) (q : ZMod D) :
    ZMod.castHom hd (ZMod d) (squarefreeNegInvPerm D hD q) =
      squarefreeNegInvPerm d (hD.squarefree_of_dvd hd) (ZMod.castHom hd (ZMod d) q) := by
  let hs := hD.squarefree_of_dvd hd
  apply (squarefreeCRT d hs).injective
  funext p
  let p' : ↥D.primeFactors := ⟨p.val,Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors p.prop,(Nat.dvd_of_mem_primeFactors p.prop).trans hd,hD.ne_zero⟩⟩
  have HC (x : ZMod D) :
      squarefreeCRT d hs (ZMod.castHom hd (ZMod d) x) p = squarefreeCRT D hD x p' :=
    DFunLike.congr_fun (ZMod.castHom_comp (Nat.dvd_of_mem_primeFactors p.prop) hd) x
  rw [HC,squarefreeNegInv_coordinate,squarefreeNegInv_coordinate,HC]

/-- At a coprime integer q, the global extended permutation satisfies
    precisely the required divisibility event at every multiplier m. -/
theorem squarefreeNegInv_characterization (D : ℕ) (hD : Squarefree D) (m q : ℕ)
    (h : Nat.Coprime q D) :
    D ∣ m*q+1 ↔ (m:ZMod D)=squarefreeNegInvPerm D hD (q:ZMod D) := by
  classical
  have hLocal (p : ↥D.primeFactors) :
      squarefreeCRT D hD (((m*q+1:ℕ)):ZMod D) p=0 ↔
        squarefreeCRT D hD (m:ZMod D) p =
          squarefreeCRT D hD (squarefreeNegInvPerm D hD (q:ZMod D)) p := by
    letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.prop⟩
    have hqp : ¬ p.val∣q :=
      (Fact.out : p.val.Prime).coprime_iff_not_dvd.mp (h.coprime_dvd_right (Nat.dvd_of_mem_primeFactors p.prop)).symm
    have hn : (q:ZMod p.val)≠0 := fun H =>
      hqp ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp H)
    rw [squarefreeNegInv_coordinate]
    simp only [squarefreeCRT_apply,map_natCast]
    push_cast
    exact negInvPerm_solves p.val hn
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro H
    apply (squarefreeCRT D hD).injective
    funext p
    apply (hLocal p).mp
    rw [H, squarefreeCRT_apply,map_zero]
  · intro H
    apply (squarefreeCRT D hD).injective
    funext p
    rw [show squarefreeCRT D hD (0:ZMod D) p=0 by simp [squarefreeCRT_apply]]
    apply (hLocal p).mpr
    rw [H]

#print axioms squarefreeNegInv_restrict
#print axioms squarefreeNegInv_characterization
end
end Pratt
