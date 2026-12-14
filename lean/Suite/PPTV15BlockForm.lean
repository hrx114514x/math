import Suite.PPTV15DiagEnergy

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {L D : Type} [Fintype L] [Fintype D] [DecidableEq L]
local notation "W" => D → ℂ
local notation "Z" => L × D → ℂ
local notation "form" => LeanSuite.GlueV10.form

def placeLabel (a : L) (u : W) : Z :=
  fun i => if i.1=a then u i.2 else 0

theorem dot_placeLabel (a : L) (u : W) (z : Z) :
    star z ⬝ᵥ placeLabel a u = star (fun i => z (a,i)) ⬝ᵥ u := by
  simp only [dotProduct,placeLabel,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro l _ h
    simp [h]
  · simp

def actualSymBlock (a b : L) (u v : W) : Matrix (L×D) (L×D) ℂ :=
  (1/2:ℂ) • (pairOuter (placeLabel a u) (placeLabel b v) +
    pairOuter (placeLabel a v) (placeLabel b u))

theorem symBlock_energy (a b : L) (u v : W) (z : Z) :
    form (actualSymBlock a b u v) z z =
      (1/2:ℂ) * ((star (fun i => z (a,i)) ⬝ᵥ u)*star (star (fun i => z (b,i)) ⬝ᵥ v) +
                 (star (fun i => z (a,i)) ⬝ᵥ v)*star (star (fun i => z (b,i)) ⬝ᵥ u)) := by
  unfold actualSymBlock
  rw [LeanSuite.GlueV10.form_smulM]
  have h (X Y : Matrix (L×D) (L×D) ℂ) :
      form (X+Y) z z = form X z z + form Y z z := by
    simp only [LeanSuite.GlueV10.form,Matrix.add_mulVec,dotProduct_add]
  rw [h,pairOuter_form,pairOuter_form]
  simp only [dot_placeLabel]

theorem symBlock_diagonal_energy (a : L) (u v : W) (z : Z) :
    form (actualSymBlock a a u v) z z =
      form (symmetricOuter u v) (fun i => z (a,i)) (fun i => z (a,i)) := by
  rw [symBlock_energy,symmetricOuter_form]

theorem actualSymBlock_reverse (a b : L) (u v : W) :
    (actualSymBlock a b u v)ᴴ=actualSymBlock b a u v := by
  ext ⟨a',i⟩ ⟨b',j⟩
  simp only [actualSymBlock,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.add_apply,
    smul_eq_mul,pairOuter,star_mul',star_add,star_div₀,star_one,map_ofNat,star_star]
  have he : star (2:ℂ)=2 := by norm_num
  rw [he]
  ring

theorem form_finite_sum {I : Type} (s : Finset I) (X : I → Matrix (L×D) (L×D) ℂ) (z : Z) :
    form (∑ i∈s, X i) z z=∑ i∈s, form (X i) z z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LeanSuite.GlueV10.form]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
    simp only [LeanSuite.GlueV10.form,Matrix.add_mulVec,dotProduct_add]

#print axioms symBlock_energy
#print axioms actualSymBlock_reverse
end
end LeanSuite.PPTSlot
