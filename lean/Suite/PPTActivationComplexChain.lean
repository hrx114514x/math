import Suite.PPTActivationEncodingNaimarkApply
import Suite.PPTV15ChoiAssociative
import Suite.PPTV15SeparableWitness
namespace LeanSuite.PPTSlot
open PPTActivationRepresented (PPTChoiPositive)
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 3000000

inductive ActivationComplexPPTChain : (n : ℕ) → (A B : Type) → [Fintype A] → [Fintype B] →
    [DecidableEq A] → [DecidableEq B] → Matrix (A×B) (A×B) ℂ → Prop
  | one {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
      {X : Matrix (A×B) (A×B) ℂ} : PPTChoiPositive X → ActivationComplexPPTChain 1 A B X
  | cons {n : ℕ} {A D B : Type} [Fintype A] [Fintype D] [Fintype B]
      [DecidableEq A] [DecidableEq D] [DecidableEq B] [Nonempty A] [Nonempty D] [Nonempty B]
      {X : Matrix (A×D) (A×D) ℂ} {Y : Matrix (D×B) (D×B) ℂ} :
      PPTChoiPositive X → ActivationComplexPPTChain n D B Y →
        ActivationComplexPPTChain (n+1) A B (entryContract X Y)

variable {A B C I : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq I]
  [Nonempty A] [Nonempty B] [Nonempty C]

theorem activation_chain_pre_absorb {n : ℕ} {X : Matrix (A×B) (A×B) ℂ}
    (h : ActivationComplexPPTChain n A B X) (P : Matrix (C×A) (C×A) ℂ) (p : P.PosSemidef) :
    ActivationComplexPPTChain n C B (entryContract P X) := by
  cases h with
  | one hp => exact .one (entryContract_ppt _ _ p hp.1 hp.2)
  | cons hp c =>
    rw [←entryContract_assoc_actual]
    exact .cons (entryContract_ppt _ _ p hp.1 hp.2) c

theorem activation_chain_post_CP (R : Matrix (A×B) (A×B) ℂ) (h : PPTChoiPositive R)
    (P : Matrix (B×C) (B×C) ℂ) (p : P.PosSemidef) :
    PPTChoiPositive (entryContract R P) := by
  have pL : (ptLabel R).PosSemidef := h.2.transpose
  have pt : (ptLabel (entryContract R P)).PosSemidef := by
    rw [ptLabel_entryContract]
    exact entryContract_psd _ _ pL p
  exact ⟨entryContract_psd _ _ h.1 p,pt.transpose⟩

theorem activation_chain_post_absorb {n : ℕ} {X : Matrix (A×B) (A×B) ℂ}
    (h : ActivationComplexPPTChain n A B X) (P : Matrix (B×C) (B×C) ℂ) (p : P.PosSemidef) :
    ActivationComplexPPTChain n A C (entryContract X P) := by
  induction h with
  | one hp => exact .one (activation_chain_post_CP _ hp P p)
  | cons hp c ih =>
    rw [entryContract_assoc_actual]
    exact .cons hp (ih P p)

theorem activation_chain_post_new_link {n : ℕ} {X : Matrix (A×B) (A×B) ℂ}
    (h : ActivationComplexPPTChain n A B X) (P : Matrix (B×C) (B×C) ℂ) (p : PPTChoiPositive P) :
    ActivationComplexPPTChain (n+1) A C (entryContract X P) := by
  induction h with
  | one hp => exact .cons hp (.one p)
  | cons hp c ih =>
    rw [entryContract_assoc_actual]
    exact .cons hp (ih P p)

theorem activation_chain_tensor_same_length {n : ℕ} {X : Matrix (A×B) (A×B) ℂ}
    (h : ActivationComplexPPTChain n A B X) :
    ActivationComplexPPTChain n (I→A) (I→B) (partyTensorPower (fun _ : I=>X)) := by
  have aux {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] (C : Matrix (U×V) (U×V) ℂ)
      (p : PPTChoiPositive C) :
      PPTChoiPositive (partyTensorPower (fun _ : I=>C)) := by
    refine ⟨partyTensorPower_pos _ (fun _=>p.1),?_⟩
    rw [ptWord_partyTensorPower]
    exact partyTensorPower_pos _ (fun _=>p.2)
  induction h with
  | one hp => exact .one (aux _ hp)
  | cons hp c ih =>
    rw [tensor_entryContract]
    exact .cons (aux _ hp) ih

theorem activation_separable_to_projector_sep (X : Matrix (A×B) (A×B) ℂ)
    (h : productSeparable X) : PPTProductKernel.Sep X := by
  obtain ⟨n,a,b,w,wn,eq⟩ := h
  let a' (i : Fin n) := ((Real.sqrt (w i):ℝ):ℂ)•a i
  refine ⟨n,a',b,?_⟩
  rw [eq]
  ext p q
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  let r : ℂ := Real.sqrt (w i)
  have zr : star r=r := Complex.conj_ofReal _
  have rr : r*r=(w i:ℂ) := by
    change (↑(Real.sqrt (w i)):ℂ)*(↑(Real.sqrt (w i)):ℂ)=(w i:ℂ)
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt (wn i)]
  change (w i:ℂ)*((a i p.1*b i p.2)*star (a i q.1*b i q.2)) =
    ((r*a i p.1)*b i p.2)*star ((r*a i q.1)*b i q.2)
  rw [←rr]
  simp only [star_mul',zr]
  ring

#print axioms activation_chain_tensor_same_length
#print axioms activation_chain_pre_absorb
#print axioms activation_chain_post_absorb
#print axioms activation_chain_post_new_link
#print axioms activation_separable_to_projector_sep
end
end LeanSuite.PPTSlot
