import Suite.PPTV15SeparableWitness
import Suite.PPTV15ChoiKraus

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq A] [DecidableEq B]
local notation "M" => Matrix (A×B) (A×B) ℂ

theorem productSeparable_of_finite_sum (a : I→A→ℂ) (b : I→B→ℂ) (w : I→ℝ)
    (hw : ∀ i,0≤w i) :
    productSeparable (∑ i,(w i:ℂ)•pairOuter (prodVec (a i) (b i)) (prodVec (a i) (b i))) := by
  classical
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I,fun i => a (e.symm i),fun i => b (e.symm i),fun i => w (e.symm i),
    fun i => hw (e.symm i),?_⟩
  exact (Equiv.sum_comp e.symm (fun i => (w i:ℂ)•pairOuter (prodVec (a i) (b i)) (prodVec (a i) (b i)))).symm

theorem productSeparable_zero : productSeparable (0:M) := by
  simpa using productSeparable_of_finite_sum (A:=A) (B:=B) (I:=Fin 0) (fun _=>0) (fun _=>0) (fun _=>0)
    (fun _ => le_rfl)

theorem productSeparable_add (X Y : M) (hX : productSeparable X) (hY : productSeparable Y) :
    productSeparable (X+Y) := by
  obtain ⟨n,a,b,w,hw,rfl⟩ := hX
  obtain ⟨m,c,d,v,hv,rfl⟩ := hY
  have e := productSeparable_of_finite_sum (I:=Fin n⊕Fin m) (Sum.elim a c) (Sum.elim b d)
    (Sum.elim w v) (fun i => by cases i <;> first | exact hw _ | exact hv _)
  simpa [Fintype.sum_sum_type] using e

theorem productSeparable_nonneg_smul (X : M) (hX : productSeparable X) (r : ℝ) (hr : 0≤r) :
    productSeparable ((r:ℂ)•X) := by
  obtain ⟨n,a,b,w,hw,rfl⟩ := hX
  have hh := productSeparable_of_finite_sum (I:=Fin n) a b (fun i => r*w i)
    (fun i => mul_nonneg hr (hw i))
  simpa only [Finset.smul_sum,smul_smul,Complex.ofReal_mul] using hh

theorem productSeparable_sum_finite (s : Finset I) (X : I→M)
    (hX : ∀ i∈s,productSeparable (X i)) : productSeparable (∑ i∈s,X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (productSeparable_zero (A:=A) (B:=B))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact productSeparable_add _ _ (hX a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hX i (Finset.mem_insert_of_mem hi)))

#print axioms productSeparable_add
#print axioms productSeparable_nonneg_smul
#print axioms productSeparable_sum_finite
end
end LeanSuite.PPTSlot
