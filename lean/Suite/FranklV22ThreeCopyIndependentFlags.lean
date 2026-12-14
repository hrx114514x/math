import Suite.FranklV22ThreeCopyFlagEntropy
import Suite.FranklV10ShiftTensor
import Suite.FranklV10ThreeCopySupport

namespace FranklV22ThreeCopyIndependentFlags
open Real Finset FranklV22ThreeCopyFlagEntropy FranklV10ShiftTensor FranklV10Coupling
open FranklV10ThreeCopySupport
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

def flagMass (a : ℝ) (v : Bool×Bool) :=
  (if v.1 then a else 1-a)*(if v.2 then a else 1-a)

def conditionalRow (p u : A→ℝ) (empty : A) (v : Bool×Bool) : A→ℝ :=
  if v.1 && v.2 then u
  else if v.1 || v.2 then p
  else fun x => if x=empty then 1 else 0

def independentDecoded (p u : A→ℝ) (empty : A) (a : ℝ) (k : ℕ) (x : Fin k→A) : ℝ :=
  ∑ v : Bool×Bool,flagMass a v*tensorMass (conditionalRow p u empty v) k x

/-- Exact independent-output flag upper bound for the decoded row
unions; p is the input row law and u is the union of two independent
rows. Inactive branches are a genuine empty state. -/
theorem independent_flag_entropy (p u : A→ℝ) (empty : A) (a : ℝ) (k : ℕ)
    (ha : 0≤a) (ha1 : a≤1) (hp : ∀ x,0≤p x) (hu : ∀ x,0≤u x)
    (hpT : ∑ x,p x=1) (huT : ∑ x,u x=1) :
    categoricalEntropy (independentDecoded p u empty a k) ≤
      log 4+(k:ℝ)*(a^2*categoricalEntropy u+2*a*(1-a)*categoricalEntropy p) := by
  have hw (v : Bool×Bool) : 0≤flagMass a v := by
    unfold flagMass
    split_ifs <;> exact mul_nonneg (by first | exact ha | exact sub_nonneg.mpr ha1) (by first | exact ha | exact sub_nonneg.mpr ha1)
  have hwT : ∑ v,flagMass a v=1 := by
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_bool,flagMass]
    ring
  have hr (v : Bool×Bool) (x : A) : 0≤conditionalRow p u empty v x := by
    unfold conditionalRow
    split_ifs <;> first | exact hp _ | exact hu _ | positivity
  have hrT (v : Bool×Bool) : ∑ x,conditionalRow p u empty v x=1 := by
    unfold conditionalRow
    split_ifs
    · exact huT
    · exact hpT
    · simp
  have hmix := mixture_entropy_upper (flagMass a)
    (fun v => tensorMass (conditionalRow p u empty v) k) hw
    (fun v x => prod_nonneg (fun i _ => hr v (x i)))
    (fun v => tensor_normalized _ (hrT v) k)
  have hCard : (Fintype.card (Bool×Bool):ℝ)=4 := by norm_num [Fintype.card_prod]
  have hFlag := entropy_le_log_card (univ : Finset (Bool×Bool)) (flagMass a)
    (fun v _ => hw v) hwT
  rw [card_univ,hCard] at hFlag
  have hE (v) : (∑ x,entropyTerm (tensorMass (conditionalRow p u empty v) k x))=
      (k:ℝ)*categoricalEntropy (conditionalRow p u empty v) :=
    tensor_entropy_additive _ (hrT v) k
  simp_rw [hE] at hmix
  apply hmix.trans
  apply add_le_add hFlag
  rw [Fintype.sum_prod_type]
  have he : categoricalEntropy (fun x : A => if x=empty then 1 else 0)=0 := by
    unfold categoricalEntropy
    exact sum_eq_zero (fun x _ => by dsimp only; split_ifs <;> simp [entropyTerm])
  simp [Fintype.sum_bool,flagMass,conditionalRow,he]
  ring_nf
  exact le_rfl

end
end FranklV22ThreeCopyIndependentFlags
#print axioms FranklV22ThreeCopyIndependentFlags.independent_flag_entropy
