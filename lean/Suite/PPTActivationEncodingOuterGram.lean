import Suite.PPTActivationActualChoiTransfer
namespace PPTActivationEncoding
open LeanSuite.PPTSlot
open PPTActivationRepresented (swapParties_outputPT_psd)
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {K Q X A : Type} [Fintype K] [Fintype Q] [Fintype X] [Fintype A]
  [DecidableEq Q] [DecidableEq X] [DecidableEq A]

def encodingRealGram (u : Q→K→ℝ) (q r : Q) : ℝ := ∑ k,u q k*u r k

theorem encoding_real_gram_symm (u : Q→K→ℝ) (q r : Q) :
    encodingRealGram u q r=encodingRealGram u r q := by
  unfold encodingRealGram
  simp only [mul_comm]

def outerGramLift (u : Q→K→ℝ) (label : X→Q) (P : X→Matrix A A ℂ) :
    Matrix (K×A) (X×A) ℂ :=
  Matrix.of fun i j=>(u (label j.1) i.1:ℂ)*P j.1 i.2 j.2

def outerEncodingChoi (u : Q→K→ℝ) (label : X→Q) (P : X→Matrix A A ℂ) :
    Matrix (X×A) (X×A) ℂ :=
  Matrix.of fun i j=>(encodingRealGram u (label i.1) (label j.1):ℂ)*(P i.1*P j.1) i.2 j.2

theorem outer_encoding_choi_eq_gram (u : Q→K→ℝ) (label : X→Q) (P : X→Matrix A A ℂ)
    (hP : ∀ x,(P x).IsHermitian) :
    outerEncodingChoi u label P=(outerGramLift u label P)ᴴ*outerGramLift u label P := by
  ext i j
  simp only [outerEncodingChoi,outerGramLift,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,encodingRealGram,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.sum_mul,star_mul',Complex.star_def,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have he := congrFun (congrFun (hP i.1).eq i.2) a
  change star (P i.1 a i.2)=P i.1 i.2 a at he
  rw [Complex.star_def] at he
  rw [he]
  ring

theorem outer_encoding_choi_inputPT (u : Q→K→ℝ) (label : X→Q) (P : X→Matrix A A ℂ)
    (comm : ∀ x y,encodingRealGram u (label x) (label y)≠0 → P x*P y=P y*P x) :
    ptLabel (outerEncodingChoi u label P)=outerEncodingChoi u label P := by
  ext i j
  change (encodingRealGram u (label j.1) (label i.1):ℂ)*(P j.1*P i.1) i.2 j.2 =
    (encodingRealGram u (label i.1) (label j.1):ℂ)*(P i.1*P j.1) i.2 j.2
  rw [encoding_real_gram_symm u (label j.1) (label i.1)]
  by_cases e : encodingRealGram u (label i.1) (label j.1)=0
  · simp [e]
  · rw [comm i.1 j.1 e]

/-- The two actual outer maps are obtained by independent instantiation
on the Alice and Bob labels. Here the commutation hypothesis is precisely
what the subset-copy assignment supplies. -/
theorem outer_encoding_map_PPT (u : Q→K→ℝ) (label : X→Q) (P : X→Matrix A A ℂ)
    (hP : ∀ x,(P x).IsHermitian)
    (comm : ∀ x y,encodingRealGram u (label x) (label y)≠0 → P x*P y=P y*P x) :
    let T := mapFromChoi (outerEncodingChoi u label P)
    (PPTChoi.choi T).PosSemidef ∧
      (ptLabel (PPTChoi.choi T)).PosSemidef ∧ (ptWord (PPTChoi.choi T)).PosSemidef := by
  dsimp only
  rw [choi_mapFromChoi]
  have h : (outerEncodingChoi u label P).PosSemidef := by
    rw [outer_encoding_choi_eq_gram u label P hP]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hpt : (ptLabel (outerEncodingChoi u label P)).PosSemidef := by
    rwa [outer_encoding_choi_inputPT u label P comm]
  exact ⟨h,hpt,hpt.transpose⟩

#print axioms outer_encoding_map_PPT
end
end PPTActivationEncoding
