import Suite.PPTV15RationalChain
import Suite.PPTV15CompressionPairTransfer
import Suite.PPTV15ChoiAssociative

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
variable [DecidableEq A] [DecidableEq B] [DecidableEq D]

theorem rational_ppt_link_compression (P : Matrix D A ℂ) (hP : ∀ i j,CoeffRat (P i j))
    (X : Matrix (D×B) (D×B) ℂ) (hX : RationalPPTLink X) :
    RationalPPTLink (firstCompression P X) := by
  obtain ⟨ps,w,l,e⟩ := hX
  have re (i : D) (j : A) : star (P i j)=P i j := by
    obtain ⟨q,hq⟩ := hP i j
    rw [← hq]
    simp
  refine ⟨firstCompression_psd _ _ ps,?_,?_,firstCompression_entryRat P X hP e⟩
  · rw [firstCompression_ptWord,w]
  · rw [firstCompression_ptLabel _ _ re,l]

/-- The manuscript's precongruence merges into the first link, not
an extra counted link. It stays rational, PSD and fixed by both PTs. -/
theorem rational_ppt_chain_compression {m : ℕ} (X : Matrix (D×B) (D×B) ℂ)
    (hX : RationalPPTChain m D B X) (P : Matrix D A ℂ) (hP : ∀ i j,CoeffRat (P i j)) :
    RationalPPTChain m A B (firstCompression P X) := by
  cases hX with
  | one h => exact RationalPPTChain.one (rational_ppt_link_compression P hP _ h)
  | cons h hY =>
    rw [firstCompression_entryContract_left]
    exact RationalPPTChain.cons (rational_ppt_link_compression P hP _ h) hY

theorem entryContract_smul_left_actual {C : Type} (X : Matrix (A×D) (A×D) ℂ)
    (Y : Matrix (D×C) (D×C) ℂ) (s : ℂ) :
    entryContract (s•X) Y=s•entryContract X Y := by
  ext i j
  simp [entryContract,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem rational_ppt_link_nonneg_smul (X : Matrix (A×B) (A×B) ℂ)
    (hX : RationalPPTLink X) (r : ℝ) (hr : 0≤r) (hRat : CoeffRat (r:ℂ)) :
    RationalPPTLink ((r:ℂ)•X) := by
  obtain ⟨ps,w,l,e⟩ := hX
  refine ⟨LeanSuite.GlueV10.real_smul_psd r hr ps,?_,?_,entryRat_smul e hRat⟩
  · rw [ptWord_smul,w]
  · exact congrArg (fun Y => (r:ℂ)•Y) l

theorem rational_ppt_chain_nonneg_smul {m : ℕ} (X : Matrix (A×B) (A×B) ℂ)
    (hX : RationalPPTChain m A B X) (r : ℝ) (hr : 0≤r) (hRat : CoeffRat (r:ℂ)) :
    RationalPPTChain m A B ((r:ℂ)•X) := by
  cases hX with
  | one h => exact RationalPPTChain.one (rational_ppt_link_nonneg_smul _ h r hr hRat)
  | cons h hY =>
    rw [← entryContract_smul_left_actual]
    exact RationalPPTChain.cons (rational_ppt_link_nonneg_smul _ h r hr hRat) hY

#print axioms rational_ppt_chain_compression
#print axioms rational_ppt_chain_nonneg_smul
end
end LeanSuite.PPTSlot
