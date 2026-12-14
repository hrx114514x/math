import Suite.FranklV10ShiftRegularization

namespace FranklV10ShiftDilutionLaw
open Finset Real FranklV10ShiftRegularization FranklV10ShiftDilution FranklV10ShiftRows
open FranklV10ShiftSmoothedLaw FranklV10ShiftSmoothing FranklV10ShiftSmoothRates
open FranklV10ShiftTensor FranklV10Coupling
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

theorem entropy_uniformOn {A : Type*} [Fintype A] [DecidableEq A]
    (S : Finset A) (hS : S.Nonempty) : categoricalEntropy (uniformOn S)=log (S.card:ℝ) := by
  unfold categoricalEntropy
  have hp : ∀ x, entropyTerm (uniformOn S x)=if x∈S then entropyTerm (1/(S.card:ℝ)) else 0 := by
    intro x
    by_cases hx : x∈S <;> simp [uniformOn,hx,entropyTerm]
  simp_rw [hp]
  rw [←sum_filter,show univ.filter (fun x => x∈S)=S by ext x; simp]
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : (S.card:ℝ)≠0 := by exact_mod_cast hS.card_ne_zero
  unfold entropyTerm
  rw [one_div,log_inv]
  field_simp

def rowEquiv (k : ℕ) : (Fin k→Word I) ≃ Word (Fin k×I) :=
  { toFun := fun x z => x z.1 z.2
    invFun := fun x r i => x (r,i)
    left_inv := fun _ => rfl
    right_inv := by intro x; funext z; cases z; rfl }

theorem weighted_rows_bound (F : Finset (Word I)) (p : (Fin k→Word I)→ℝ) (c g : ℝ)
    (hF : ∀ ⦃x y : Word I⦄,x∈F→y∈F→(fun i => x i || y i)∈F)
    (hp : ∀ x,0≤p x) (hP : ∑ x,p x=1)
    (hS : ∀ x,x∉smoothedSupport F k→p x=0)
    (hcap : ∀ r i,rate p (fun x => x r i)≤c)
    (hc : 0<c) (hc' : c<1/2) (hg : 0≤1+g)
    (hregular : EqualFrequencyEstimate (Fin k×I) c g) :
    (1+g)*categoricalEntropy p≤log ((F.card:ℝ)^k+1) := by
  let E := rowEquiv (I := I) k
  let S := smoothedSupport F k
  let T := S.map E.toEmbedding
  let P := p ∘ E.symm
  have hTp (x : Word (Fin k×I)) : x∈T ↔ E.symm x∈S := by
    constructor
    · rintro hx
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
      simpa using hw
    · intro hx
      exact mem_map.mpr ⟨E.symm x,hx,by simp⟩
  have hT : ∀ ⦃x y : Word (Fin k×I)⦄, x∈T→y∈T→(fun i => x i || y i)∈T := by
    intro x y hx hy
    exact (hTp _).2 (smoothedSupport_union_closed F k hF ((hTp x).1 hx) ((hTp y).1 hy))
  have hTN : T.Nonempty := ⟨E (zeroRows I k), (hTp _).2 (by simpa [S,smoothedSupport] using
    (mem_insert_self (zeroRows I k) (baseRows F k)))⟩
  have hPm : ∑ x,P x=1 := (Equiv.sum_comp E.symm p).trans hP
  have hTR (i : Fin k×I) : rate P (fun x => x i)≤c := by
    unfold rate
    rw [←Equiv.sum_comp E]
    exact hcap i.1 i.2
  have h := weighted_regularization T P c g hT hTN (fun x => hp (E.symm x)) hPm
    (fun x hx => hS _ (fun he => hx ((hTp x).2 he))) hTR hc hc' hg hregular
  have he : categoricalEntropy P=categoricalEntropy p :=
    Equiv.sum_comp E.symm (fun x => entropyTerm (p x))
  rw [he] at h
  apply h.trans
  have hTcard : T.card = S.card := Finset.card_map E.toEmbedding
  rw [hTcard]
  have hN : 0<(S.card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show S.Nonempty from ⟨_,mem_insert_self _ _⟩)
  exact log_le_log hN (by exact_mod_cast smoothedSupport_card F k)

end
end FranklV10ShiftDilutionLaw
#print axioms FranklV10ShiftDilutionLaw.entropy_uniformOn
#print axioms FranklV10ShiftDilutionLaw.weighted_rows_bound
