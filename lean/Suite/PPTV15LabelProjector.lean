import Suite.PPTV15BlockForm

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {L D : Type} [Fintype L] [Fintype D] [DecidableEq L]
local notation "W" => D→ℂ
local notation "Z" => L×D→ℂ
local notation "M" => Matrix (L×D) (L×D) ℂ

def labelProjector (P : L→Matrix D D ℂ) : M :=
  Matrix.of fun i j => if i.1=j.1 then P i.1 i.2 j.2 else 0

theorem labelProjector_mulVec (P : L→Matrix D D ℂ) (z : Z) (a : L) (i : D) :
    (labelProjector P*ᵥz) (a,i)=(P a*ᵥ (fun j => z (a,j))) i := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,labelProjector,Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ h
    simp [Ne.symm h]
  · simp

theorem labelProjector_hermitian (P : L→Matrix D D ℂ) (h : ∀ a, (P a).IsHermitian) :
    (labelProjector P).IsHermitian := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases e : a=b
  · subst b
    simpa [labelProjector,Matrix.conjTranspose_apply] using congrFun (congrFun (h a) i) j
  · simp [labelProjector,Matrix.conjTranspose_apply,e,Ne.symm e]

theorem labelProjector_idempotent (P : L→Matrix D D ℂ) (h : ∀ a, P a*P a=P a) :
    labelProjector P*labelProjector P=labelProjector P := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,labelProjector,Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · by_cases e : a=b
    · subst b
      simpa [Matrix.mul_apply] using congrFun (congrFun (h a) i) j
    · simp [e]
  · intro b' _ e
    simp [Ne.symm e]
  · simp

theorem labelProjector_place (P : L→Matrix D D ℂ) (a : L) (u : W) :
    labelProjector P*ᵥplaceLabel a u = placeLabel a (P a*ᵥu) := by
  ext ⟨b,i⟩
  rw [labelProjector_mulVec]
  by_cases h : b=a
  · subst b; simp [placeLabel]
  · simp [placeLabel,h,Matrix.mulVec,dotProduct]

#print axioms labelProjector_idempotent
#print axioms labelProjector_place
end
end LeanSuite.PPTSlot
