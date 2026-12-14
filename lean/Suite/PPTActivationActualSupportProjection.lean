import Suite.PPTActivationFiniteGame
import Suite.PPTV22TraceDominates

namespace PPTActivationFiniteGame
open PPTActivationEffects
open scoped Matrix ComplexOrder BigOperators
noncomputable section

/-- The literal orthogonal range projection of a Hermitian
conditional Bob matrix, built from its genuine spectral support.
The range equivalence uses an exact finite pseudoinverse. -/
theorem exists_actual_supportProjection {B : Type} [Fintype B] [DecidableEq B]
    (W : Matrix B B ℂ) (h : W.IsHermitian) :
    ∃ P : Matrix B B ℂ, OrthogonalProjection P ∧ P*W=W ∧
      ∀ v : B→ℂ,P*ᵥv=v↔v∈Set.range W.mulVec := by
  classical
  let U : Matrix B B ℂ := h.eigenvectorUnitary
  let e (i : B) : ℂ := (h.eigenvalues i:ℂ)
  let s (i : B) : ℂ := if h.eigenvalues i=0 then 0 else 1
  let f (i : B) : ℂ := (e i)⁻¹
  let D := Matrix.diagonal e
  let S := Matrix.diagonal s
  let F := Matrix.diagonal f
  let C (A : Matrix B B ℂ) := U*A*Uᴴ
  let P := C S
  let K := C F
  have UU : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
  have model : W=C D := h.spectral_theorem
  have mulC (A B' : Matrix B B ℂ) : C A*C B'=C (A*B') := by
    dsimp [C]
    calc
      _=U*A*((Uᴴ*U)*B')*Uᴴ := by noncomm_ring
      _=_ := by rw [UU,Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have sReal : ∀ i,star (s i)=s i := by
    intro i
    dsimp [s]
    split <;> simp
  have SH : Sᴴ=S := by
    ext i j
    simp only [S,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
    by_cases q : i=j
    · subst j; simp [sReal]
    · simp [q,Ne.symm q]
  have PH : P.IsHermitian := by
    change (U*S*Uᴴ)ᴴ=U*S*Uᴴ
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,SH]
    simp only [Matrix.mul_assoc]
  have ss : S*S=S := by
    change Matrix.diagonal s*Matrix.diagonal s=Matrix.diagonal s
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    change s i*s i=s i
    unfold s
    by_cases z : h.eigenvalues i=0
    · rw [if_pos z,zero_mul]
    · rw [if_neg z,one_mul]
  have sd : S*D=D := by
    change Matrix.diagonal s*Matrix.diagonal e=Matrix.diagonal e
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    by_cases z : h.eigenvalues i=0 <;> simp [s,e,z]
  have df : D*F=S := by
    change Matrix.diagonal e*Matrix.diagonal f=Matrix.diagonal s
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    by_cases z : h.eigenvalues i=0
    · simp [s,e,f,z]
    · have ne : e i≠0 := by dsimp [e]; exact_mod_cast z
      simpa only [f,s,if_neg z] using mul_inv_cancel₀ ne
  have PP : P*P=P := by change C S*C S=C S; rw [mulC,ss]
  have PW : P*W=W := by rw [model]; change C S*C D=C D; rw [mulC,sd]
  have WK : W*K=P := by rw [model]; change C D*C F=C S; rw [mulC,df]
  refine ⟨P,⟨PH,PP⟩,PW,?_⟩
  intro v
  constructor
  · intro Hv
    exact ⟨K*ᵥv,by rw [Matrix.mulVec_mulVec v W K,WK,Hv]⟩
  · rintro ⟨z,rfl⟩
    rw [Matrix.mulVec_mulVec z P W,PW]

#print axioms exists_actual_supportProjection
end
end PPTActivationFiniteGame
