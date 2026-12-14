import Suite.PPTV15TensorPairTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {R A B : Type} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R]
local notation "W" => Matrix (A×B) (A×B) ℂ

theorem paired_trace_real_factorization (X : R→W) (P : R→Matrix A A ℂ) (Q : R→Matrix B B ℂ)
    (h : ∀ j, 0≤(((P j) ⊗ₖ (Q j))*X j).trace) :
    (((tensorProductMatrix P ⊗ₖ tensorProductMatrix Q)*partyTensorPower X).trace).re =
      ∏ j, (((P j) ⊗ₖ (Q j))*X j).trace.re := by
  rw [tensor_pair_trace]
  let f (j : R) := (((P j) ⊗ₖ (Q j))*X j).trace
  change (∏ j, f j).re=∏ j,(f j).re
  have e (j : R) : ((f j).re:ℂ)=f j := by
    apply Complex.ext <;> simp [f,(Complex.nonneg_iff.mp (h j)).2]
  conv_lhs =>
    arg 1
    arg 2
    intro j
    rw [← e j]
  rw [← Complex.ofReal_prod,Complex.ofReal_re]

/-- Exact paired trace of an ordinary restored tensor block: the
middle factor supplies the old small bound, and preceding/following
factors are at most one. -/
theorem restored_ordinary_pair_bound (X : R→W) (P : R→Matrix A A ℂ) (Q : R→Matrix B B ℂ)
    (h : ∀ j, 0≤(((P j) ⊗ₖ (Q j))*X j).trace)
    (r : R) (C : ℝ)
    (h1 : ∀ j, j≠r → (((P j) ⊗ₖ (Q j))*X j).trace.re≤1)
    (hC : (((P r) ⊗ₖ (Q r))*X r).trace.re≤C) :
    (((tensorProductMatrix P ⊗ₖ tensorProductMatrix Q)*partyTensorPower X).trace).re≤C := by
  rw [paired_trace_real_factorization X P Q h]
  let f (j : R) := (((P j) ⊗ₖ (Q j))*X j).trace.re
  change (∏ j,f j)≤C
  rw [← Finset.prod_erase_mul _ f (Finset.mem_univ r)]
  have e : (∏ j ∈ Finset.univ.erase r, f j)≤1 :=
    Finset.prod_le_one (fun j _ => (Complex.nonneg_iff.mp (h j)).1)
      (fun j hj => h1 j (Finset.mem_erase.mp hj).1)
  exact (by simpa using mul_le_mul_of_nonneg_right e (Complex.nonneg_iff.mp (h r)).1 :
    (∏ j∈Finset.univ.erase r,f j)*f r≤f r).trans hC

/-- The source's terminal difference pair uses the O(t) difference
space in every slot. Its actual paired trace is O(t^k).  For k=5L
this is precisely the requested new exponent after τ=t⁵. -/
theorem restored_terminal_pair_bound (X : R→W) (P : R→Matrix A A ℂ) (Q : R→Matrix B B ℂ)
    (h : ∀ j, 0≤(((P j) ⊗ₖ (Q j))*X j).trace)
    (C t : ℝ) (hC : ∀ j, (((P j) ⊗ₖ (Q j))*X j).trace.re≤C*t) :
    (((tensorProductMatrix P ⊗ₖ tensorProductMatrix Q)*partyTensorPower X).trace).re≤(C*t)^(Fintype.card R) := by
  rw [paired_trace_real_factorization X P Q h]
  calc
    _ ≤ ∏ _j : R,C*t := Finset.prod_le_prod (fun j _ => (Complex.nonneg_iff.mp (h j)).1) (fun j _ => hC j)
    _ = _ := by simp

#print axioms restored_ordinary_pair_bound
#print axioms restored_terminal_pair_bound
end
end LeanSuite.PPTSlot
