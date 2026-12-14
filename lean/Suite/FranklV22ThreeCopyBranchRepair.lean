import Suite.FranklV22ThreeCopyContinuity
import Suite.FranklV22ThreeCopyTensorKL
import Mathlib.Analysis.Convex.Jensen

namespace FranklV22ThreeCopyBranchRepair
open Finset Set Real FranklV10Coupling FranklV22ThreeCopyTensorKL
open FranklV22ThreeCopyContinuity
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

def dmass (P : A×A→ℝ) :=
  ∑ z,if z.1≠z.2 then P z else 0

/-- A complete row-by-row entropy bound for any actual word law paired
with repaired output laws. Its only arity-specific premise is the
definition of C: all repaired one-row union entropies are at most C. -/
theorem repaired_branch_entropy {k : ℕ} (hk : 0<k)
    (P : (Fin k→A)→ℝ) (K : Fin k→A×A→ℝ) (C : ℝ)
    (hP : ∀ x,0≤P x) (hPT : ∑ x,P x=1)
    (hK : ∀ i z,0≤K i z) (hKT : ∀ i,∑ z,K i z=1)
    (hOld : ∀ i a,∑ b,K i (a,b)=marginal P i a)
    (hNew : ∀ i,(∑ b,entropyTerm (∑ a,K i (a,b)))≤C) :
    let avg := (∑ i,dmass (K i))/(k:ℝ)
    (∑ x,entropyTerm (P x))≤(k:ℝ)*(C+binEntropy avg+avg*log (Fintype.card A)) := by
  let avg := (∑ i,dmass (K i))/(k:ℝ)
  change (∑ x,entropyTerm (P x))≤(k:ℝ)*(C+binEntropy avg+avg*log (Fintype.card A))
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hδ (i : Fin k) : dmass (K i)∈Set.Icc (0:ℝ) 1 := by
    constructor
    · exact sum_nonneg (fun z _ => by split_ifs <;> first | exact hK i z | exact le_rfl)
    · rw [←hKT i]
      exact sum_le_sum (fun z _ => by split_ifs <;> first | exact hK i z | exact le_rfl)
  have Hrow (i : Fin k) : (∑ a,entropyTerm (marginal P i a)) ≤
      C+binEntropy (dmass (K i))+dmass (K i)*log (Fintype.card A) := by
    have hh := one_sided (K i) (hK i) (hKT i)
    dsimp only at hh
    simp_rw [hOld i] at hh
    exact hh.trans (add_le_add_right (add_le_add_right (hNew i) _) _)
  apply (tensor_entropy_subadditive P hP hPT).trans
  apply (sum_le_sum (fun i _ => Hrow i)).trans
  have hWeight : (∑ _i : Fin k,(1/(k:ℝ)))=1 := by
    simp [nsmul_eq_mul,hk'.ne']
  have hAvg : (∑ i : Fin k,(1/(k:ℝ))*dmass (K i))=avg := by
    unfold avg
    rw [←mul_sum,mul_comm,one_div,div_eq_mul_inv]
  have hJ := strictConcave_binEntropy.concaveOn.le_map_sum (t:=univ)
      (w:=fun _ : Fin k => 1/(k:ℝ)) (p:=fun i => dmass (K i))
      (fun _ _ => div_nonneg zero_le_one hk'.le) hWeight (fun i _ => hδ i)
  change (∑ i : Fin k,(1/(k:ℝ))*binEntropy (dmass (K i)))≤
      binEntropy (∑ i : Fin k,(1/(k:ℝ))*dmass (K i)) at hJ
  rw [hAvg,←mul_sum] at hJ
  have hJ' := mul_le_mul_of_nonneg_left hJ hk'.le
  rw [←mul_assoc,one_div,mul_inv_cancel₀ hk'.ne',one_mul] at hJ'
  have hSum : (∑ i,dmass (K i))=(k:ℝ)*avg := by
    unfold avg
    field_simp [hk'.ne']
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←sum_mul]
  rw [hSum]
  linarith only [hJ']

end
end FranklV22ThreeCopyBranchRepair
#print axioms FranklV22ThreeCopyBranchRepair.repaired_branch_entropy
