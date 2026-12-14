import Suite.PPTActivationEncodingNaimarkState
import Suite.PPTActivationEncodingConditional
namespace PPTActivationEncoding
open LeanSuite.PPTSlot
open PPTActivationEffects PPTActivationFiniteGame
open PPTActivationRepresented (PPTChoiPositive)
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {A B D E X Y L M : Type}
  [Fintype A] [Fintype B] [Fintype D] [Fintype E] [Fintype L] [Fintype M]
  [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq E]
  [DecidableEq L] [DecidableEq M] [Nonempty L] [Nonempty M]

def naimarkPre : Matrix ((A⊕D)×A) ((A⊕D)×A) ℂ :=
  Matrix.of fun i j=>if i.1=Sum.inl i.2 ∧ j.1=Sum.inl j.2 then 1 else 0

def naimarkPost : Matrix (B×(B⊕E)) (B×(B⊕E)) ℂ :=
  Matrix.of fun i j=>if i.2=Sum.inl i.1 ∧ j.2=Sum.inl j.1 then 1 else 0

theorem naimark_pre_psd : (naimarkPre (A:=A) (D:=D)).PosSemidef := by
  let K : Matrix ((A⊕D)×A) Unit ℂ := Matrix.of fun i _=>if i.1=Sum.inl i.2 then 1 else 0
  have e : (naimarkPre (A:=A) (D:=D))=K*Kᴴ := by
    ext i j
    by_cases a : i.1=Sum.inl i.2 <;> by_cases b : j.1=Sum.inl j.2 <;>
      simp [naimarkPre,K,Matrix.mul_apply,Matrix.conjTranspose_apply,a,b]
  rw [e]
  exact Matrix.posSemidef_self_mul_conjTranspose K

theorem naimark_post_psd : (naimarkPost (B:=B) (E:=E)).PosSemidef :=
  swapParties_psd _ (naimark_pre_psd (A:=B) (D:=E))

theorem naimark_pre_absorb_PPT (R : Matrix (A×B) (A×B) ℂ) (h : PPTChoiPositive R) :
    PPTChoiPositive (entryContract (naimarkPre (D:=D)) R) :=
  entryContract_ppt _ _ naimark_pre_psd h.1 h.2

theorem naimark_post_absorb_PPT (R : Matrix (A×B) (A×B) ℂ) (h : PPTChoiPositive R) :
    PPTChoiPositive (entryContract R (naimarkPost (E:=E))) := by
  have pL : (ptLabel R).PosSemidef := h.2.transpose
  have p : (ptLabel (entryContract R (naimarkPost (E:=E)))).PosSemidef := by
    rw [ptLabel_entryContract]
    exact entryContract_psd _ _ pL naimark_post_psd
  exact ⟨entryContract_psd _ _ h.1 naimark_post_psd,p.transpose⟩

theorem naimark_both_absorb_actual (R : Matrix (A×B) (A×B) ℂ) :
    sumPairPadding (D:=D) (E:=E) R=
      entryContract (entryContract naimarkPre R) naimarkPost :=
  padding_two_parties_actual_outer_Composition R

theorem finite_game_naimark_preserves_all_Born
    (R : Matrix (A×B) (A×B) ℂ) (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ)
    (hU : ∀ x,POVM (U x)) (hV : ∀ y,POVM (V y)) :
    let Z := sumPairPadding (D:=L×A) (E:=M×B) R
    ∃ U' : X→L→Matrix (DilatedSpace A L) (DilatedSpace A L) ℂ,
    ∃ V' : Y→M→Matrix (DilatedSpace B M) (DilatedSpace B M) ℂ,
      (∀ x,POVM (U' x)) ∧ (∀ y,POVM (V' y)) ∧
      (∀ x a,OrthogonalProjection (U' x a)) ∧ (∀ y b,OrthogonalProjection (V' y b)) ∧
      (∀ x a b,Commute (U' x a) (U' x b)) ∧ (∀ y a b,Commute (V' y a) (V' y b)) ∧
      ∀ x y a b,weight Z (U' x a) (V' y b)=weight R (U x a) (V y b) := by
  classical
  dsimp only
  let u0 : L := Classical.choice inferInstance
  let v0 : M := Classical.choice inferInstance
  let U' x := dilatedEffect (U x) (hU x) u0
  let V' y := dilatedEffect (V y) (hV y) v0
  have u x := finite_Naimark_fixed_private_space (U x) (hU x) u0
  have v y := finite_Naimark_fixed_private_space (V y) (hV y) v0
  refine ⟨U',V',fun x=>(u x).1,fun y=>(v y).1,fun x=>(u x).2.1,fun y=>(v y).2.1,
    fun x=>(u x).2.2.1,fun y=>(v y).2.2.1,?_⟩
  intro x y a b
  rw [padding_actual_Born]
  rw [show (U' x a).toBlocks₁₁=U x a from (u x).2.2.2 a,
    show (V' y b).toBlocks₁₁=V y b from (v y).2.2.2 b]

#print axioms finite_game_naimark_preserves_all_Born
#print axioms naimark_pre_absorb_PPT
#print axioms naimark_post_absorb_PPT
end
end PPTActivationEncoding
