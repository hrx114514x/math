import Suite.GlueV12MarginalQ
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
noncomputable section

section rankOne
variable {I D : Type} [Fintype I] [Fintype D]
local notation "form" => LeanSuite.GlueV10.form

def gramRankOne (u : D → ℂ) : Matrix D D ℂ := fun i j => u i * star (u j)

theorem gramRankOne_pos (u : D → ℂ) : (gramRankOne u).PosSemidef := by
  let U : Matrix D Unit ℂ := fun i _ => u i
  have e : gramRankOne u=U*Uᴴ := by
    ext i j; simp [U,gramRankOne,Matrix.mul_apply]
  rw [e]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem gramRankOne_form (u z : D → ℂ) :
    form (gramRankOne u) z z = star (star u ⬝ᵥ z) * (star u ⬝ᵥ z) := by
  have hmul : gramRankOne u *ᵥ z = (star u ⬝ᵥ z) • u := by
    ext i
    change (∑ j,(u i*star (u j))*z j) = (∑ j,star (u j)*z j)*u i
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have he : star z ⬝ᵥ u = star (star u ⬝ᵥ z) := by
    simp only [dotProduct,star_sum,star_mul',Pi.star_apply,star_star]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change star z ⬝ᵥ (gramRankOne u *ᵥ z) = _
  rw [hmul,dotProduct_smul,he,smul_eq_mul,mul_comm]

def gramFamily (u : I → D → ℂ) : Matrix D D ℂ := ∑ i, gramRankOne (u i)

theorem gramFamily_pos (u : I → D → ℂ) : (gramFamily u).PosSemidef := by
  classical
  unfold gramFamily
  have h : ∀ s : Finset I, (∑ i ∈ s, gramRankOne (u i)).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix D D ℂ).PosSemidef)
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact (gramRankOne_pos _).add ih
  exact h _

theorem gramFamily_kernel (u : I → D → ℂ) (z : D → ℂ) :
    gramFamily u *ᵥ z = 0 ↔ ∀ i, star (u i) ⬝ᵥ z = 0 := by
  classical
  rw [← (gramFamily_pos u).dotProduct_mulVec_zero_iff]
  change form (gramFamily u) z z=0 ↔ _
  rw [gramFamily,LeanSuite.GlueV10.form_sum_matrix]
  simp_rw [gramRankOne_form]
  constructor
  · intro h i
    have hh := Finset.single_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset I)) => star_mul_self_nonneg (star (u j) ⬝ᵥ z))
      (Finset.mem_univ i)
    rw [h] at hh
    have he := le_antisymm hh (star_mul_self_nonneg (star (u i) ⬝ᵥ z))
    exact (mul_eq_zero.mp he).elim (fun hh => star_eq_zero.mp hh) id
  · intro h
    simp [h]
end rankOne

section overlaps
variable {L D : Type} [Fintype L] [DecidableEq L] [Fintype D]
local notation "V" => D → ℂ
local notation "Z" => L × D → ℂ

def overlapBasis (K : L → Submodule ℂ V) (a b : L) :=
  Module.finBasis ℂ (↑(K a ⊓ K b))

def overlapLabels (K : L → Submodule ℂ V) :=
  Σ p : L × L, Fin (Module.finrank ℂ (↑(K p.1 ⊓ K p.2)))

noncomputable instance overlapFintype (K : L → Submodule ℂ V) : Fintype (overlapLabels K) := by
  unfold overlapLabels
  infer_instance

def overlapDifference (a b : L) (u : V) : Z :=
  fun x => (if x.1=a then u x.2 else 0) - (if x.1=b then u x.2 else 0)

def overlapGram (K : L → Submodule ℂ V) : Matrix (L×D) (L×D) ℂ :=
  gramFamily (fun j : overlapLabels K =>
    overlapDifference j.1.1 j.1.2 (overlapBasis K j.1.1 j.1.2 j.2).val)

theorem overlapGram_pos (K : L → Submodule ℂ V) : (overlapGram K).PosSemidef :=
  gramFamily_pos _

theorem overlapDifference_dot (a b : L) (u : V) (z : Z) :
    star (overlapDifference a b u) ⬝ᵥ z =
    star u ⬝ᵥ (fun i => z (a,i)) - star u ⬝ᵥ (fun i => z (b,i)) := by
  classical
  unfold dotProduct overlapDifference
  simp_rw [Pi.star_apply,star_sub,sub_mul,Finset.sum_sub_distrib]
  have h (c : L) : (∑ x : L×D, star (if x.1=c then u x.2 else 0)*(z x)) =
      ∑ x : D, star (u x) * z (c,x) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  rw [h,h]

/-- Concrete equality-of-functionals criterion on the exact
intersection spaces. The operator is the Gram sum of actual overlap
basis difference vectors (rather than an assumed kernel relation). -/
theorem overlapGram_kernel_iff (K : L → Submodule ℂ V) (z : Z) :
    overlapGram K *ᵥ z = 0 ↔ ∀ a b, ∀ u : V, u ∈ K a ⊓ K b →
      star u ⬝ᵥ (fun i => z (a,i)) = star u ⬝ᵥ (fun i => z (b,i)) := by
  classical
  rw [overlapGram,gramFamily_kernel]
  have flip (a b : V) : star (star a ⬝ᵥ b) = star b ⬝ᵥ a :=
    (Matrix.star_dotProduct (v := b) (w := a)).symm
  constructor
  · intro h a b u hu
    let B := overlapBasis K a b
    let H : ↥(K a ⊓ K b : Submodule ℂ V) →ₗ[ℂ] ℂ :=
      { toFun := fun w =>
          star (fun i => z (a,i)) ⬝ᵥ w.val - star (fun i => z (b,i)) ⬝ᵥ w.val
        map_add' := by intro x y; simp only [Submodule.coe_add,dotProduct_add]; ring
        map_smul' := by intro r x; simp [dotProduct_smul,smul_eq_mul]; ring }
    have zeroB (j : Fin (Module.finrank ℂ (↑(K a ⊓ K b)))) : H (B j)=0 := by
      have h := h ⟨(a,b),j⟩
      change star (overlapDifference a b (B j).val) ⬝ᵥ z = 0 at h
      rw [overlapDifference_dot,sub_eq_zero] at h
      have e := congrArg star h
      simp only [flip] at e
      exact sub_eq_zero.mpr e
    have hz : H=0 := B.ext fun j => by simpa only [LinearMap.zero_apply] using zeroB j
    have e := LinearMap.congr_fun hz (⟨u,hu⟩ : ↥(K a ⊓ K b : Submodule ℂ V))
    change star (fun i => z (a,i)) ⬝ᵥ u - star (fun i => z (b,i)) ⬝ᵥ u = 0 at e
    have e' := congrArg star (sub_eq_zero.mp e)
    simpa only [flip] using e'
  · intro h j
    rcases j with ⟨⟨a,b⟩,k⟩
    rw [overlapDifference_dot,sub_eq_zero]
    exact h _ _ _ (overlapBasis K a b k).prop

#print axioms overlapGram_kernel_iff
end overlaps
end
end LeanSuite.PPTSlot
