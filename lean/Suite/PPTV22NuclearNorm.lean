import Suite.PPTV22AmplifiedKraus

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ

structure OuterDecomposition (X : M) where
  I : Type
  [fI : Fintype I]
  u : I→A→ℂ
  v : I→A→ℂ
  eq : ∑ i,pairOuter (u i) (v i)=X

attribute [instance] OuterDecomposition.fI

def OuterDecomposition.cost {X : M} (D : OuterDecomposition X) : ℝ :=
  ∑ i, quadRoot (D.u i)*quadRoot (D.v i)

theorem OuterDecomposition.cost_nonneg {X : M} (D : OuterDecomposition X) : 0≤D.cost :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (quadRoot_nonneg _) (quadRoot_nonneg _))

def coordinate_outer_decomposition (X : M) : OuterDecomposition X where
  I := A×A
  u p a := if a=p.1 then X p.1 p.2 else 0
  v p a := if a=p.2 then 1 else 0
  eq := by
    ext i j
    simp only [Matrix.sum_apply,Fintype.sum_prod_type,pairOuter,apply_ite (star : ℂ→ℂ),star_zero,star_one]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro a _ ha
        simp [Ne.symm ha]
      · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp

/-- Nuclear/trace norm in its projective Hilbert-tensor presentation.
It is the infimum of the rank-one costs, not the entrywise norm. -/
def nuclearSize (X : M) : ℝ := sInf (Set.range (fun D : OuterDecomposition X => D.cost))

theorem cost_set_nonempty (X : M) : (Set.range (fun D : OuterDecomposition X => D.cost)).Nonempty :=
  ⟨_,coordinate_outer_decomposition X,rfl⟩

theorem cost_set_below (X : M) : BddBelow (Set.range (fun D : OuterDecomposition X => D.cost)) :=
  ⟨0,fun _ ⟨D,e⟩ => e ▸ D.cost_nonneg⟩

theorem nuclearSize_le_cost {X : M} (D : OuterDecomposition X) : nuclearSize X≤D.cost :=
  csInf_le (cost_set_below X) ⟨D,rfl⟩

theorem le_nuclearSize {X : M} {r : ℝ} (h : ∀ D : OuterDecomposition X,r≤D.cost) :
    r≤nuclearSize X := le_csInf (cost_set_nonempty X) (fun _ ⟨D,e⟩ => e ▸ h D)

theorem nuclearSize_nonneg (X : M) : 0≤nuclearSize X := le_nuclearSize OuterDecomposition.cost_nonneg

theorem quadRoot_ofReal_scale (d : ℝ) (v : A→ℂ) :
    quadRoot ((d:ℂ)•v)=|d| *quadRoot v := by
  unfold quadRoot
  rw [quadSize_real_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

def OuterDecomposition.plus {X Y : M} (D : OuterDecomposition X) (E : OuterDecomposition Y) :
    OuterDecomposition (X+Y) where
  I := D.I ⊕ E.I
  u := Sum.elim D.u E.u
  v := Sum.elim D.v E.v
  eq := by rw [Fintype.sum_sum_type]; exact congrArg₂ (·+·) D.eq E.eq

theorem OuterDecomposition.plus_cost {X Y : M} (D : OuterDecomposition X) (E : OuterDecomposition Y) :
    (D.plus E).cost=D.cost+E.cost := by simp [OuterDecomposition.cost,OuterDecomposition.plus,Fintype.sum_sum_type]

def OuterDecomposition.scale {X : M} (D : OuterDecomposition X) (s : ℝ) :
    OuterDecomposition ((s:ℂ)•X) where
  I := D.I
  u i := (s:ℂ)•D.u i
  v := D.v
  eq := by
    calc
      _ = ∑ i,(s:ℂ)•pairOuter (D.u i) (D.v i) := by
        apply Finset.sum_congr rfl
        intro i _
        ext a b
        simp [pairOuter,smul_eq_mul,mul_assoc]
      _ = _ := by rw [← Finset.smul_sum,D.eq]

theorem OuterDecomposition.scale_cost {X : M} (D : OuterDecomposition X) (s : ℝ) :
    (D.scale s).cost=|s| *D.cost := by
  simp only [OuterDecomposition.scale,OuterDecomposition.cost,quadRoot_ofReal_scale,Finset.mul_sum,mul_assoc]

#print axioms nuclearSize_nonneg
end
end LeanSuite.PPTSlot
