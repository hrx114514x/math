import Suite.FranklV22YZExteriorActualCategoryCondChain

namespace FranklV22YZExteriorActualPhysicalOverflowBudget
open FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZReceiptFuture (hObs pair mi det_relabel_equal)
open scoped BigOperators
open Classical
variable {S C D B A P : Type*} [Fintype S] [Fintype C] [Fintype D] [Fintype B] [Fintype A]
    [Fintype P] [DecidableEq C] [DecidableEq D] [DecidableEq B]

theorem conditional_category_relabel (p : S→ℝ) (p0 : ∀ x,0≤p x)
    (b : S→B) (c : S→C) (d : S→D)
    (Hc : ∃ f : C→D,d=f ∘ c) (Hd : ∃ g : D→C,c=g ∘ d) :
    FranklV22YZReceiptFuture.cond p b c = FranklV22YZReceiptFuture.cond p b d := by
  obtain ⟨f,F⟩ := Hc
  obtain ⟨g,G⟩ := Hd
  unfold FranklV22YZReceiptFuture.cond
  rw [det_relabel_equal p p0 c d ⟨f,F⟩ ⟨g,G⟩]
  congr 1
  apply det_relabel_equal p p0
  · exact ⟨fun z=>(f z.1,z.2),by rw [F]; rfl⟩
  · exact ⟨fun z=>(g z.1,z.2),by rw [G]; rfl⟩

/-- The ν priced in B.3 is exactly I(B_i;R|C_i,T_i) in the original S5
telescoping convention; T_i is a recovered function of the true receipt. -/
theorem physical_nu_eq_original_conditional_mi [DecidableEq P] {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N)
    (ih : P→Fin M→Bool) (enc : ∀ a,ih (pre a)=H a) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let next := fun z : A×A=>(X z.1 i,X z.2 i)
    let R := finiteReceipt H X
    let C := fun z : A×A=>((R z).1,pre z.1,pre z.2)
    let T := fun z : A×A=>(R z).2 i
    physicalν p pre H X d i=mi w next R (pair C T) := by
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let next := fun z : A×A=>(X z.1 i,X z.2 i)
  let R := finiteReceipt H X
  let C := fun z : A×A=>((R z).1,pre z.1,pre z.2)
  let T := fun z : A×A=>(R z).2 i
  have N := physical_nu_equals_source_cond p p0 p1 pre H X d i ih enc
  dsimp only at N
  change physicalν p pre H X d i =
    FranklV22YZReceiptFuture.cond w next (pair C T) -
      FranklV22YZReceiptFuture.cond w next (pair R C) at N
  change physicalν p pre H X d i=mi w next R (pair C T)
  unfold mi
  rw [N]
  congr 1
  apply conditional_category_relabel w (fun z=>mul_nonneg (p0 _) (p0 _))
  · exact ⟨fun z=>((z.2,z.1.2 i),z.1),rfl⟩
  · exact ⟨fun z=>(z.2,z.1.1),rfl⟩

end FranklV22YZExteriorActualPhysicalOverflowBudget
#print axioms FranklV22YZExteriorActualPhysicalOverflowBudget.physical_nu_eq_original_conditional_mi
