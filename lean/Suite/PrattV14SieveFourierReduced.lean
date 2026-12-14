import Suite.PrattV14SieveFourierRaw
import Suite.PrattV14PrimitiveFraction
import Suite.PrattV14FourierCRTProduct

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

def reducedFrequencyFintype (s : ℕ) (hs : s≠0) : Fintype (ReducedSieveFrequency s) :=
  Fintype.ofEquiv (Fin s) (sieveFrequencyReduction s hs)

def reducedSieveFourierTerm (M : Finset ℕ) (q s : ℕ) (hS : Squarefree s)
    (x : ReducedSieveFrequency s) : ℂ :=
  let r := x.val.1
  let a := x.val.2
  letI : NeZero r := ⟨(hS.squarefree_of_dvd x.prop.1).ne_zero⟩
  (∑ m∈M, (ZMod.stdAddChar ((a:ZMod r)*(m:ZMod r)):ℂ)) *
      (ZMod.stdAddChar (-(a:ZMod r)*
        squarefreeNegInvPerm r (hS.squarefree_of_dvd x.prop.1) (q:ZMod r)):ℂ)

theorem reducedSieveFourierTerm_scaled (M : Finset ℕ) (q s : ℕ)
    (hS : Squarefree s) [NeZero s] (x : ReducedSieveFrequency s) :
    reducedSieveFourierTerm M q s hS x =
      (∑ m∈M, (ZMod.stdAddChar
        (((x.val.2*(s/x.val.1):ℕ):ZMod s)*(m:ZMod s)):ℂ)) *
      (ZMod.stdAddChar (-((x.val.2*(s/x.val.1):ℕ):ZMod s)*
        squarefreeNegInvPerm s hS (q:ZMod s)):ℂ) := by
  let r := x.val.1
  let a := x.val.2
  letI : NeZero r := ⟨(hS.squarefree_of_dvd x.prop.1).ne_zero⟩
  let pi := ZMod.castHom x.prop.1 (ZMod r)
  have H (z : ZMod s) : ZMod.stdAddChar (N:=r) (pi z) =
      ZMod.stdAddChar (N:=s) (((s/r:ℕ):ZMod s)*z) := stdChar_modulus_divisor x.prop.1 z
  unfold reducedSieveFourierTerm
  dsimp only
  congr 1
  · apply Finset.sum_congr rfl
    intro m _
    have HH := H ((a:ZMod s)*(m:ZMod s))
    simp only [pi, map_mul, map_natCast] at HH
    have E : ((s/r:ℕ):ZMod s)*((a:ZMod s)*(m:ZMod s)) =
      (((a*(s/r):ℕ):ZMod s)*(m:ZMod s)) := by push_cast; ring
    rw [E] at HH
    simpa only [r,a] using HH
  · have HH := H (-(a:ZMod s)*squarefreeNegInvPerm s hS (q:ZMod s))
    simp only [pi,map_mul,map_neg,map_natCast,squarefreeNegInv_restrict hS x.prop.1] at HH
    have E : ((s/r:ℕ):ZMod s)*(-(a:ZMod s)*squarefreeNegInvPerm s hS (q:ZMod s)) =
      -((a*(s/r):ℕ):ZMod s)*squarefreeNegInvPerm s hS (q:ZMod s) := by push_cast; ring
    rw [E] at HH
    rw [squarefreeNegInv_restrict hS x.prop.1] at HH
    rw [map_natCast] at HH
    simpa only [r,a] using HH

/-- Exact numerator reduction for the actual negative-inverse upper sieve,
    valid for all q (not just prime or invertible q). -/
theorem sieve_congruence_count_reduced (M : Finset ℕ) (q s : ℕ) (hS : Squarefree s) :
    (∑ m∈M, if (m:ZMod s)=squarefreeNegInvPerm s hS (q:ZMod s) then (1:ℂ) else 0) =
      letI := reducedFrequencyFintype s hS.ne_zero
      (s:ℂ)⁻¹ * ∑ x : ReducedSieveFrequency s, reducedSieveFourierTerm M q s hS x := by
  classical
  letI : NeZero s := ⟨hS.ne_zero⟩
  letI := reducedFrequencyFintype s hS.ne_zero
  rw [stdChar_interval_indicator_fourier]
  congr 1
  let E := (ZMod.finEquiv s).toEquiv.symm.trans (sieveFrequencyReduction s hS.ne_zero)
  refine (Fintype.sum_equiv E.symm _ _ ?_).symm
  intro x
  have hh : E.symm x = ((x.val.2*(s/x.val.1):ℕ):ZMod s) := by
    apply ZMod.val_injective s
    rw [ZMod.val_cast_of_lt (reducedSieveFrequency_scaled_lt s hS.ne_zero x)]
    change (ZMod.finEquiv s (reducedToRawSieveFrequency s hS.ne_zero x)).val=_
    cases s with
    | zero => exact False.elim (hS.ne_zero rfl)
    | succ n => rfl
  rw [hh,← neg_mul]
  exact reducedSieveFourierTerm_scaled M q s hS x

#print axioms reducedSieveFourierTerm_scaled
#print axioms sieve_congruence_count_reduced
end
end Pratt
