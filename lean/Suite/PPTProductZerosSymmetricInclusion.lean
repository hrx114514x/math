import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt

namespace LeanSuite.PPTSlot
open Finset Matrix Real
open scoped BigOperators

/-- Tuple counts are the actual symmetric-power orbit data in the three
input coordinates. Indexing by the image avoids introducing empty columns. -/
def pencilInputPowersCounts {j : ℕ} (u : Fin j→Fin 3) : Fin 3→ℕ :=
  fun a => (univ.filter fun i=>u i=a).card

abbrev PencilInputPowerHist (j : ℕ) :=
  Set.range (pencilInputPowersCounts (j:=j))

noncomputable instance pencilInputPowerHistFintype (j : ℕ) : Fintype (PencilInputPowerHist j) :=
  Fintype.ofFinite (PencilInputPowerHist j)

def pencilInputPowerFiber {j : ℕ} (α : PencilInputPowerHist j) : Finset (Fin j→Fin 3) :=
  univ.filter fun u=>pencilInputPowersCounts u=α.val

theorem pencilInputPowerFiber_pos {j : ℕ} (α : PencilInputPowerHist j) :
    0<(pencilInputPowerFiber α).card := by
  obtain ⟨u,hu⟩ := α.property
  exact card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩

noncomputable def pencilInputSymInclusion (j : ℕ) : Matrix (Fin j→Fin 3) (PencilInputPowerHist j) ℝ :=
  fun u α=>if u∈pencilInputPowerFiber α then
    (√((pencilInputPowerFiber α).card:ℝ))⁻¹ else 0

theorem pencil_input_symmetric_inclusion_isometry (j : ℕ) :
    (pencilInputSymInclusion j)ᵀ * pencilInputSymInclusion j =
      (1 : Matrix (PencilInputPowerHist j) (PencilInputPowerHist j) ℝ) := by
  classical
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,Matrix.one_apply]
  by_cases eq : a=b
  · subst b
    simp only [if_pos rfl]
    let F := pencilInputPowerFiber a
    have H : 0<(F.card:ℝ) := Nat.cast_pos.mpr (pencilInputPowerFiber_pos a)
    have Hs : 0<√(F.card:ℝ) := sqrt_pos.2 H
    calc
      _ = ∑ i, if i∈F then ((√(F.card:ℝ))⁻¹)^2 else 0 := by
        apply sum_congr rfl
        intro u _
        by_cases M : u∈F
        · simp only [pencilInputSymInclusion,show pencilInputPowerFiber a=F from rfl,if_pos M,pow_two]
        · simp only [pencilInputSymInclusion,show pencilInputPowerFiber a=F from rfl,if_neg M,zero_mul]
      _ = ∑ i∈F, ((√(F.card:ℝ))⁻¹)^2 := by
        rw [←sum_filter]
        congr 1
        ext u
        simp
      _ = 1 := by
        rw [sum_const,nsmul_eq_mul,inv_pow,sq_sqrt H.le]
        exact mul_inv_cancel₀ H.ne'
  · simp only [if_neg eq]
    apply sum_eq_zero
    intro u _
    by_cases A : u∈pencilInputPowerFiber a
    · have B : u∉pencilInputPowerFiber b := by
        intro C
        apply eq
        exact Subtype.ext ((mem_filter.mp A).2.symm.trans (mem_filter.mp C).2)
      simp only [pencilInputSymInclusion,if_pos A,if_neg B,mul_zero]
    · simp only [pencilInputSymInclusion,if_neg A,zero_mul]

theorem pencil_input_counts_perm {j : ℕ} (u : Fin j→Fin 3) (σ : Equiv.Perm (Fin j)) :
    pencilInputPowersCounts (u ∘ σ)=pencilInputPowersCounts u := by
  funext a
  unfold pencilInputPowersCounts
  exact card_bij (fun i _=>σ i)
    (fun i H=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp H).2⟩)
    (fun i _ k _ E=>σ.injective E)
    (fun k H=>⟨σ.symm k,mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp H).2⟩,σ.apply_symm_apply k⟩)

theorem pencil_input_symmetric_inclusion_invariant {j : ℕ}
    (u : Fin j→Fin 3) (σ : Equiv.Perm (Fin j)) (α : PencilInputPowerHist j) :
    pencilInputSymInclusion j (u ∘ σ) α=pencilInputSymInclusion j u α := by
  simp only [pencilInputSymInclusion,pencilInputPowerFiber,mem_filter,mem_univ,true_and,pencil_input_counts_perm]

end LeanSuite.PPTSlot
#print axioms LeanSuite.PPTSlot.pencil_input_symmetric_inclusion_isometry
#print axioms LeanSuite.PPTSlot.pencil_input_symmetric_inclusion_invariant
