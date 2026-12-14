import Suite.PPTV15C0Gram

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q L D : Type} [Fintype Q] [Fintype L] [Fintype D]
variable [DecidableEq Q] [DecidableEq L]
local notation "W" => D → ℂ
local notation "Z" => ((Q×L)×D) → ℂ

def groupedGram (K : Q → L → Submodule ℂ W) : Matrix ((Q×L)×D) ((Q×L)×D) ℂ :=
  Matrix.of fun p p' => if p.1.1=p'.1.1 then
    overlapGram (K p.1.1) (p.1.2,p.2) (p'.1.2,p'.2) else 0

theorem groupedGram_mulVec (K : Q → L → Submodule ℂ W) (z : Z) (q : Q) (a : L×D) :
    (groupedGram K *ᵥ z) ((q,a.1),a.2) =
      (overlapGram (K q) *ᵥ (fun b => z ((q,b.1),b.2))) a := by
  rcases a with ⟨l,d⟩
  unfold Matrix.mulVec dotProduct
  simp only [Fintype.sum_prod_type,groupedGram,Matrix.of_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro q' _ h
    simp [Ne.symm h]
  · simp

theorem groupedGram_kernel_iff (K : Q → L → Submodule ℂ W) (z : Z) :
    groupedGram K *ᵥ z=0 ↔ ∀ q, overlapGram (K q) *ᵥ (fun b => z ((q,b.1),b.2))=0 := by
  constructor
  · intro h q
    ext a
    rw [← groupedGram_mulVec, h]
    rfl
  · intro h
    ext ⟨⟨q,l⟩,d⟩
    simpa only [h q,Pi.zero_apply] using groupedGram_mulVec K z q (l,d)

/-- Exact kernel agreement within each test, with no extra agreement
between distinct tests. This is the actual direct-sum support of C0. -/
theorem groupedGram_overlap (K : Q → L → Submodule ℂ W) (z : Z)
    (hz : groupedGram K *ᵥ z=0) (q : Q) (a b : L) (u : W) (hu : u∈K q a ⊓ K q b) :
    star u ⬝ᵥ (fun d => z ((q,a),d)) = star u ⬝ᵥ (fun d => z ((q,b),d)) :=
  (overlapGram_kernel_iff (K q) _).mp ((groupedGram_kernel_iff K z).mp hz q) a b u hu

#print axioms groupedGram_overlap
end
end LeanSuite.PPTSlot
