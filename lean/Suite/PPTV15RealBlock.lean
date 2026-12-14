import Suite.PPTV15BlockForm

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {L D : Type}
local notation "M" => Matrix (L×D) (L×D) ℂ
local notation "W" => D→ℂ

def ptLabel (X : M) : M := fun i j => X (j.1,i.2) (i.1,j.2)
def ptWord (X : M) : M := fun i j => X (i.1,j.2) (j.1,i.2)

theorem ptLabel_of_symmetric_ptWord (X : M) (hs : Xᵀ=X) (hw : ptWord X=X) :
    ptLabel X=X := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have e := congrFun (congrFun hs (a,j)) (b,i)
  have f := congrFun (congrFun hw (a,i)) (b,j)
  exact e.trans f

variable [DecidableEq L]

theorem actualSymBlock_real_ptWord (a b : L) (u v : W)
    (hu : ∀ i, star (u i)=u i) (hv : ∀ i, star (v i)=v i) :
    ptWord (actualSymBlock a b u v)=actualSymBlock a b u v := by
  ext ⟨c,i⟩ ⟨d,j⟩
  by_cases h₁ : c=a <;> by_cases h₂ : d=b <;>
    simp [ptWord,actualSymBlock,placeLabel,pairOuter,h₁,h₂,hu,hv,smul_eq_mul] <;> ring

theorem actualSymBlock_entries_real (a b : L) (u v : W)
    (hu : ∀ i, star (u i)=u i) (hv : ∀ i, star (v i)=v i) :
    ∀ i j, star (actualSymBlock a b u v i j)=actualSymBlock a b u v i j := by
  rintro ⟨c,i⟩ ⟨d,j⟩
  have hh : star (2:ℂ)=2 := by norm_num
  by_cases h₁ : c=a <;> by_cases h₂ : d=b <;>
    simp [actualSymBlock,placeLabel,pairOuter,h₁,h₂,star_mul',star_add,star_div₀,star_one,
      hh,hu,hv,smul_eq_mul] <;> ring

#print axioms actualSymBlock_real_ptWord
#print axioms ptLabel_of_symmetric_ptWord
end
end LeanSuite.PPTSlot
