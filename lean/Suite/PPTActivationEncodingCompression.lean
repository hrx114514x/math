import Suite.PPTActivationEncodingScore
namespace PPTActivationEncoding
open LeanSuite.PPTSlot
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {K Q A B L M : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype L] [Fintype M]
  [DecidableEq A] [DecidableEq B]

def encodingLabelCompression (Z : Matrix ((Q×L)×(Q×M)) ((Q×L)×(Q×M)) ℂ) :
    Matrix Q Q ℂ :=
  Matrix.of fun q r=>∑ a : L,∑ b : M,∑ c : L,∑ d : M, Z ((q,a),(q,b)) ((r,c),(r,d))

theorem encoding_kronecker_sum_left (P : L→Matrix A A ℂ) (U : Matrix B B ℂ) :
    ((∑ a,P a)⊗ₖU)=∑ a,P a⊗ₖU := by
  ext i j
  rw [Matrix.sum_apply]
  change (∑ a,P a) i.1 j.1 * U i.2 j.2 = ∑ a,(P a⊗ₖU) i j
  simp_rw [Matrix.sum_apply,Finset.sum_mul]
  rfl

theorem encoding_kronecker_sum_right (P : Matrix A A ℂ) (U : M→Matrix B B ℂ) :
    (P⊗ₖ(∑ b,U b))=∑ b,P⊗ₖU b := by
  ext i j
  rw [Matrix.sum_apply]
  change P i.1 j.1*(∑ b,U b) i.2 j.2 = ∑ b,(P⊗ₖU b) i j
  simp_rw [Matrix.sum_apply,Finset.mul_sum]
  rfl

theorem outer_encoding_actual_gram_compression
    (u : Q→K→ℝ) (P : Q×L→Matrix A A ℂ) (U : Q×M→Matrix B B ℂ)
    (hP : ∀ x,(P x).IsHermitian) (hU : ∀ y,(U y).IsHermitian)
    (p1 : ∀ q,∑ a,P (q,a)=1) (u1 : ∀ q,∑ b,U (q,b)=1)
    (Ω : Matrix (A×B) (A×B) ℂ) (hΩ : Ω.trace=1) (q r : Q) :
    encodingLabelCompression (outerEncodingOutput u Prod.fst Prod.fst P U Ω) q r =
      (encodingRealGram u q r:ℂ)^2 := by
  change (∑ a : L,∑ b : M,∑ c : L,∑ d : M,
    outerEncodingOutput u Prod.fst Prod.fst P U Ω ((q,a),(q,b)) ((r,c),(r,d)))=_
  simp only [outer_encoding_actual_entry u Prod.fst Prod.fst P U hP hU]
  rw [pow_two]
  simp_rw [← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
  have mm :
      (∑ a : L,∑ b : M,∑ c : L,∑ d : M,
        ((P (r,c)*P (q,a))⊗ₖ(U (r,d)*U (q,b))))=1 := by
    simp_rw [←encoding_kronecker_sum_right,←Matrix.sum_mul,u1,Matrix.one_mul]
    simp_rw [←encoding_kronecker_sum_left,←Matrix.sum_mul,p1,Matrix.one_mul]
    simp_rw [←encoding_kronecker_sum_right,u1,←encoding_kronecker_sum_left,p1,Matrix.one_kronecker_one]
  rw [mm,Matrix.mul_one,hΩ,mul_one]

#print axioms outer_encoding_actual_gram_compression
end
end PPTActivationEncoding
