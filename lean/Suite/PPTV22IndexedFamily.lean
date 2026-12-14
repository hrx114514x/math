import Suite.PPTV22LinkNormalize
import Suite.PPTV22ReverseRecurrence

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section

def prependTypes {n : ℕ} (A : Type) (T : Fin (n+1)→Type) : Fin (n+2)→Type :=
  Fin.cases A T

def prependFintype {n : ℕ} (A : Type) (T : Fin (n+1)→Type)
    [a : Fintype A] [b : ∀ i,Fintype (T i)] :
    ∀ i,Fintype (prependTypes A T i) := Fin.cases a b

def prependDecidableEq {n : ℕ} (A : Type) (T : Fin (n+1)→Type)
    [a : DecidableEq A] [b : ∀ i,DecidableEq (T i)] :
    ∀ i,DecidableEq (prependTypes A T i) := Fin.cases a b

variable {n : ℕ} {A : Type} (T : Fin (n+1)→Type)
variable [Fintype A] [DecidableEq A] [∀ i,Fintype (T i)] [∀ i,DecidableEq (T i)]

def prependForwardMaps
    (F : DependentBlockMaps T) (G : Matrix A A ℂ→ₗ[ℂ]Matrix (T 0) (T 0) ℂ) :
    DependentBlockMaps (prependTypes A T) :=
  Fin.cases
    (Fin.cases 0 (fun j => if h : j=0 then h.symm ▸ G else 0))
    (fun i => Fin.cases 0 (F i))

@[simp] theorem prependForwardMaps_zero_zero (F : DependentBlockMaps T)
    (G : Matrix A A ℂ→ₗ[ℂ]Matrix (T 0) (T 0) ℂ) :
    prependForwardMaps T F G 0 0=0 := rfl

@[simp] theorem prependForwardMaps_zero_one (F : DependentBlockMaps T)
    (G : Matrix A A ℂ→ₗ[ℂ]Matrix (T 0) (T 0) ℂ) :
    prependForwardMaps T F G 0 (Fin.succ 0)=G := by
  change (if h : (0:Fin (n+1))=0 then h.symm ▸ G else 0)=_
  simp

@[simp] theorem prependForwardMaps_zero_succ_ne (F : DependentBlockMaps T)
    (G : Matrix A A ℂ→ₗ[ℂ]Matrix (T 0) (T 0) ℂ) (j : Fin (n+1)) (hj : j≠0) :
    prependForwardMaps T F G 0 j.succ=0 := by
  change (if h : j=0 then h.symm ▸ G else 0)=_
  simp [hj]

@[simp] theorem prependForwardMaps_succ_zero (F : DependentBlockMaps T)
    (G : Matrix A A ℂ→ₗ[ℂ]Matrix (T 0) (T 0) ℂ) (i : Fin (n+1)) :
    prependForwardMaps T F G i.succ 0=0 := by
  simp [prependForwardMaps,Fin.cases,prependTypes]

@[simp] theorem prependForwardMaps_succ_succ (F : DependentBlockMaps T)
    (G : Matrix A A ℂ→ₗ[ℂ]Matrix (T 0) (T 0) ℂ) (i j : Fin (n+1)) :
    prependForwardMaps T F G i.succ j.succ=F i j := by
  simp [prependForwardMaps,Fin.cases,prependTypes]

end
end LeanSuite.PPTSlot
