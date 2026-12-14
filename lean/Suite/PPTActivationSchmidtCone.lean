import Suite.PPTActivationSchmidtScore
namespace PPTActivationSchmidt
open LeanSuite.PPTSlot
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "C" => Matrix (A×B) (A×B) ℂ

def SchmidtAtomsAtMost (k : ℕ) (ψ : A×B→ℂ) : Prop :=
  ∃ r≤k, ∃ a : Fin r→A→ℂ, ∃ b : Fin r→B→ℂ, ∃ w : Fin r→ℝ,
    (∀ i,0≤w i) ∧ (∀ i,quadSize (a i)=1) ∧ (∀ i,quadSize (b i)=1) ∧
    ψ=(∑ i,((Real.sqrt (w i):ℝ):ℂ)•prodVec (a i) (b i)) ∧ quadSize ψ=∑ i,w i

def SchmidtPositiveCone (k : ℕ) (U : C) : Prop :=
  ∃ n : ℕ, ∃ v : Fin n→A×B→ℂ,
    (∀ i,SchmidtAtomsAtMost k (v i)) ∧ U=∑ i,pairOuter (v i) (v i)

def SchmidtPartiallyTransposedCone (k : ℕ) (Z : C) : Prop :=
  ∃ X Y : C,SchmidtPositiveCone k X ∧ SchmidtPositiveCone k Y ∧ Z=X+ptWord Y

theorem partial_transpose_trace_pair (W X : C) :
    (W*ptWord X).trace=(ptWord W*X).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,ptWord]
  apply Finset.sum_congr rfl
  intro a _
  let f (b : B) (a' : A) (b' : B) := W (a,b) (a',b')*X (a',b) (a,b')
  change (∑ b,∑ a',∑ b',f b a' b')=∑ b',∑ a',∑ b,f b a' b'
  calc
    _ = ∑ b,∑ b',∑ a',f b a' b' := Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
    _ = ∑ b',∑ b,∑ a',f b a' b' := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)

theorem partial_transpose_trace (X : C) : (ptWord X).trace=X.trace := rfl

theorem schmidt_cone_score
    (W : C) (pW : W.PosSemidef) (s : ℝ) (s0 : 0≤s)
    (unitBound : ∀ a : A→ℂ,∀ b : B→ℂ, quadSize a=1→quadSize b=1→
       (W*pairOuter (prodVec a b) (prodVec a b)).trace.re≤s)
    (k : ℕ) (X : C) (h : SchmidtPositiveCone k X) :
    (W*X).trace.re≤(k:ℝ)*s*X.trace.re := by
  obtain ⟨n,v,vs,rfl⟩ := h
  simp only [Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨r,rk,a,b,w,w0,au,bu,e,mass⟩:=vs i
  exact score_bound_from_schmidt_atoms W pW s s0 unitBound r k rk a b w w0 au bu _ e mass

theorem schmidt_Dk_score
    (W : C) (pW : W.PosSemidef) (pWT : (ptWord W).PosSemidef)
    (s : ℝ) (s0 : 0≤s)
    (unitBound : ∀ a : A→ℂ,∀ b : B→ℂ, quadSize a=1→quadSize b=1→
       (W*pairOuter (prodVec a b) (prodVec a b)).trace.re≤s)
    (ptBound : ∀ a : A→ℂ,∀ b : B→ℂ, quadSize a=1→quadSize b=1→
       (ptWord W*pairOuter (prodVec a b) (prodVec a b)).trace.re≤s)
    (k : ℕ) (Z : C) (h : SchmidtPartiallyTransposedCone k Z) :
    (W*Z).trace.re≤(k:ℝ)*s*Z.trace.re := by
  obtain ⟨X,Y,x,y,rfl⟩ := h
  simp only [Matrix.mul_add,Matrix.trace_add,Complex.add_re,partial_transpose_trace_pair,
    partial_transpose_trace,mul_add]
  exact add_le_add (schmidt_cone_score W pW s s0 unitBound k X x)
    (schmidt_cone_score (ptWord W) pWT s s0 ptBound k Y y)

theorem excludes_Dk_with_perfect_score
    (W : C) (pW : W.PosSemidef) (pWT : (ptWord W).PosSemidef)
    (s : ℝ) (s0 : 0≤s)
    (unitBound : ∀ a : A→ℂ,∀ b : B→ℂ, quadSize a=1→quadSize b=1→
       (W*pairOuter (prodVec a b) (prodVec a b)).trace.re≤s)
    (ptBound : ∀ a : A→ℂ,∀ b : B→ℂ, quadSize a=1→quadSize b=1→
       (ptWord W*pairOuter (prodVec a b) (prodVec a b)).trace.re≤s)
    (k : ℕ) (hk : (k:ℝ)*s<1) (R : C) (tr : R.trace=1) (perfect : (W*R).trace.re=1) :
    ¬SchmidtPartiallyTransposedCone k R := by
  intro h
  have b := schmidt_Dk_score W pW pWT s s0 unitBound ptBound k R h
  rw [tr,Complex.one_re,mul_one,perfect] at b
  exact (not_le_of_gt hk) b

#print axioms partial_transpose_trace_pair
#print axioms schmidt_Dk_score
#print axioms excludes_Dk_with_perfect_score
end
end PPTActivationSchmidt
