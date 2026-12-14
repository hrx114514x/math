import Suite.PPTV23GrowingSeedFormula
import Suite.PPTV22PerturbationStable
import Mathlib.Topology.Algebra.Order.Archimedean

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators Topology ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "C" => Matrix (A×B) (A×B) ℂ

def ptSymmetrize (X : C) : C := (1/4:ℂ)•(X+ptWord X+ptLabel X+ptWord (ptLabel X))

theorem ptSymmetrize_fixed (X : C) :
    ptWord (ptSymmetrize X)=ptSymmetrize X ∧ ptLabel (ptSymmetrize X)=ptSymmetrize X := by
  constructor <;> ext ⟨i,b⟩ ⟨j,c⟩ <;>
    simp only [ptSymmetrize,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,ptWord,ptLabel,Matrix.of_apply] <;> ring

theorem ptSymmetrize_identity (X : C) (w : ptWord X=X) (l : ptLabel X=X) : ptSymmetrize X=X := by
  unfold ptSymmetrize
  rw [l,w]
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
  ring

theorem ptSymmetrize_rational (X : C) (h : EntryRat X) : EntryRat (ptSymmetrize X) := by
  intro i j
  exact coeffRat_mul ⟨1/4,by norm_num⟩ (coeffRat_add (coeffRat_add (coeffRat_add (h _ _)
    (h _ _)) (h _ _)) (h _ _))

theorem ptSymmetrize_cont : Continuous (ptSymmetrize : C→C) := by
  unfold ptSymmetrize ptLabel ptWord
  -- Both partial transposes are only finite coordinate permutations.
  fun_prop

theorem real_partial_transpose_rational_dense (X : C)
    (h : ∀ i j, X i j=((X i j).re:ℂ)) (w : ptWord X=X) (l : ptLabel X=X)
    (U : Set C) (o : IsOpen U) (mem : X∈U) :
    ∃ Y∈U, EntryRat Y ∧ ptWord Y=Y ∧ ptLabel Y=Y := by
  let convertReal (Z : Matrix (A×B) (A×B) ℝ) : C := fun i j => (Z i j:ℂ)
  have c : Continuous convertReal := by unfold convertReal; fun_prop
  let RealOpen := (ptSymmetrize ∘ convertReal) ⁻¹' U
  have openV : IsOpen RealOpen := o.preimage (ptSymmetrize_cont.comp c)
  let x : Matrix (A×B) (A×B) ℝ := fun i j => (X i j).re
  have e : convertReal x=X := by ext i j; exact (h i j).symm
  have hx : x∈RealOpen := by
    change ptSymmetrize (convertReal x)∈U
    rw [e,ptSymmetrize_identity X w l]
    exact mem
  have density :
      DenseRange (fun Q : Matrix (A×B) (A×B) ℚ => fun i j => (Q i j:ℝ)) := by
    exact DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => Rat.denseRange_cast))
  obtain ⟨r,hr⟩ := density.exists_mem_open openV ⟨x,hx⟩
  let Y := ptSymmetrize (convertReal (fun i j => (r i j:ℝ)))
  have hy : Y∈U := hr
  have rat : EntryRat Y := ptSymmetrize_rational _ (fun i j => ⟨r i j,by rfl⟩)
  exact ⟨Y,hy,rat,(ptSymmetrize_fixed _).1,(ptSymmetrize_fixed _).2⟩

#print axioms real_partial_transpose_rational_dense
end
end LeanSuite.PPTSlot
