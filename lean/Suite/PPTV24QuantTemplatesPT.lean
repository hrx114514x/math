import Suite.PPTV15BistochChoiPT
import Suite.PPTV15CompletionPT
import Suite.GlueV11Place
namespace LeanSuite.PPTSlot
open scoped Matrix ComplexOrder Kronecker BigOperators
open LeanSuite.GlueV10 (tensorVec)
noncomputable section
variable {L D : Type}
local notation "M" => Matrix (L×D) (L×D) ℂ

theorem quant_symOuter_transpose_real {A : Type} (u v : A→ℂ)
    (hu : ∀ a,(u a).im=0) (hv : ∀ a,(v a).im=0) :
    (symmetricOuter u v)ᵀ=symmetricOuter u v := by
  ext i j
  have su (a : A) : star (u a)=u a := Complex.conj_eq_iff_im.mpr (hu a)
  have sv (a : A) : star (v a)=v a := Complex.conj_eq_iff_im.mpr (hv a)
  simp only [symmetricOuter,Matrix.transpose_apply,Matrix.smul_apply,Matrix.add_apply,pairOuter,su,sv,smul_eq_mul]
  ring

theorem quant_kronecker_real_symmetric_pt (A : Matrix L L ℂ) (B : Matrix D D ℂ)
    (ha : Aᵀ=A) (hb : Bᵀ=B): ptLabel (A⊗ₖ B)=A⊗ₖ B ∧ ptWord (A⊗ₖ B)=A⊗ₖ B := by
  constructor
  · ext p q
    change A q.1 p.1*B p.2 q.2=A p.1 q.1*B p.2 q.2
    exact congrArg (fun w : ℂ=>w*B p.2 q.2) (congrFun (congrFun ha p.1) q.1)
  · ext p q
    change A p.1 q.1*B q.2 p.2=A p.1 q.1*B p.2 q.2
    exact congrArg (fun w : ℂ=>A p.1 q.1*w) (congrFun (congrFun hb p.2) q.2)

theorem quantL_real_dyad_bipartial (a b : L→ℂ) (u v : D→ℂ)
    (ha : ∀ l,(a l).im=0) (hb : ∀ l,(b l).im=0)
    (hu : ∀ l,(u l).im=0) (hv : ∀ l,(v l).im=0) :
    let C := (symmetricOuter a b)⊗ₖ(symmetricOuter u v)
    ptLabel C=C ∧ ptWord C=C :=
  quant_kronecker_real_symmetric_pt _ _ (quant_symOuter_transpose_real a b ha hb)
    (quant_symOuter_transpose_real u v hu hv)

theorem quantGram_real_tensor_bipartial (a : L→ℂ) (b : D→ℂ)
    (ha : ∀ l,(a l).im=0) (hb : ∀ d,(b d).im=0) :
    let C : M := pairOuter (tensorVec a b) (tensorVec a b)
    ptLabel C=C ∧ ptWord C=C := by
  have e : pairOuter (tensorVec a b) (tensorVec a b)=(pairOuter a a)⊗ₖ(pairOuter b b) := by
    ext p q
    simp only [pairOuter,tensorVec,Matrix.kroneckerMap_apply,Matrix.kronecker_apply,star_mul']
    ring
  rw [e]
  apply quant_kronecker_real_symmetric_pt
  · ext i j
    have st (l : L) : star (a l)=a l := Complex.conj_eq_iff_im.mpr (ha _)
    simp [Matrix.transpose_apply,pairOuter,st,mul_comm]
  · ext i j
    have st (l : D) : star (b l)=b l := Complex.conj_eq_iff_im.mpr (hb _)
    simp [Matrix.transpose_apply,pairOuter,st,mul_comm]

#print axioms quantL_real_dyad_bipartial
#print axioms quantGram_real_tensor_bipartial
end
end LeanSuite.PPTSlot
