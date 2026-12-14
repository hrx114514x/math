import Suite.PPTActivationEncodingOuterGram
import Suite.PPTActivationBorn
namespace PPTActivationEncoding
open LeanSuite.PPTSlot
open PPTActivationRepresented (jointLocalChoi)
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {K Q X Y A B : Type} [Fintype K] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

def outerEncodingOutput (u : Q→K→ℝ) (xlab : X→Q) (ylab : Y→Q)
    (P : X→Matrix A A ℂ) (U : Y→Matrix B B ℂ) (Ω : Matrix (A×B) (A×B) ℂ) :
    Matrix (X×Y) (X×Y) ℂ :=
  mapFromChoi (jointLocalChoi (hsAdjointChoi (outerEncodingChoi u xlab P))
    (hsAdjointChoi (outerEncodingChoi u ylab U))) Ω

theorem outer_encoding_actual_entry
    (u : Q→K→ℝ) (xlab : X→Q) (ylab : Y→Q)
    (P : X→Matrix A A ℂ) (U : Y→Matrix B B ℂ)
    (hP : ∀ x,(P x).IsHermitian) (hU : ∀ y,(U y).IsHermitian)
    (Ω : Matrix (A×B) (A×B) ℂ) (x x' : X) (y y' : Y) :
    outerEncodingOutput u xlab ylab P U Ω (x,y) (x',y')=
      (encodingRealGram u (xlab x) (xlab x'):ℂ)*(encodingRealGram u (ylab y) (ylab y'):ℂ)*
      (Ω*((P x'*P x)⊗ₖ(U y'*U y))).trace := by
  let c : ℂ := encodingRealGram u (xlab x) (xlab x')
  let d : ℂ := encodingRealGram u (ylab y) (ylab y')
  have hstar {D : Type} [Fintype D] {A B : Matrix D D ℂ}
      (a : A.IsHermitian) (b : B.IsHermitian) (i j : D) :
      star ((A*B) i j)=(B*A) j i := by
    have t : (A*B)ᴴ=B*A := by simp [Matrix.conjTranspose_mul,a.eq,b.eq]
    exact congrFun (congrFun t j) i
  have re (s : ℝ) : star (s:ℂ)=(s:ℂ) := Complex.conj_ofReal s
  change (∑ i : A×B, ∑ j : A×B, Ω i j*
      (star (c*(P x*P x') i.1 j.1)*star (d*(U y*U y') i.2 j.2))) =
      c*d*(∑ i : A×B, ∑ j : A×B, Ω i j*((P x'*P x) j.1 i.1*(U y'*U y) j.2 i.2))
  have rc : star c=c := re _
  have rd : star d=d := re _
  simp only [star_mul',rc,rd,hstar (hP x) (hP x'),hstar (hU y) (hU y'),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Diagonal entries are literally the Born weights of this tensor game
at two labels. This is the implication used by the support witness. -/
theorem outer_encoding_diagonal_born
    (u : Q→K→ℝ) (hu : ∀ q,∑ k,u q k^2=1) (xlab : X→Q) (ylab : Y→Q)
    (P : X→Matrix A A ℂ) (U : Y→Matrix B B ℂ)
    (hP : ∀ x,PPTActivationEffects.OrthogonalProjection (P x))
    (hU : ∀ y,PPTActivationEffects.OrthogonalProjection (U y))
    (Ω : Matrix (A×B) (A×B) ℂ) (x : X) (y : Y) :
    outerEncodingOutput u xlab ylab P U Ω (x,y) (x,y)=
      PPTActivationFiniteGame.weight Ω (P x) (U y) := by
  rw [outer_encoding_actual_entry u xlab ylab P U (fun x=>(hP x).1) (fun y=>(hU y).1)]
  have e q : encodingRealGram u q q=1 := by
    simpa [encodingRealGram,pow_two] using hu q
  rw [e,e,Complex.ofReal_one,MulOneClass.one_mul,MulOneClass.one_mul,(hP x).2,(hU y).2]
  unfold PPTActivationFiniteGame.weight
  exact Matrix.trace_mul_comm _ _

#print axioms outer_encoding_actual_entry
#print axioms outer_encoding_diagonal_born
end
end PPTActivationEncoding
