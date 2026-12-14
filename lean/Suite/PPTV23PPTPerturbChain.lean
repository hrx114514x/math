import Suite.PPTV23RationalPTDensity
import Suite.PPTV23PSDSeries

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem entryContract_joint_continuous :
    Continuous (fun p : (Matrix (A×B) (A×B) ℂ × Matrix (B×C) (B×C) ℂ) =>
      entryContract p.1 p.2) := by
  unfold entryContract
  change Continuous (fun p : (Matrix (A×B) (A×B) ℂ × Matrix (B×C) (B×C) ℂ) =>
    fun i j : A×C => ∑ b : B, ∑ b' : B, p.1 (i.1,b) (j.1,b')*p.2 (b,i.2) (b',j.2))
  fun_prop

theorem composition_nonseparability_open :
    IsOpen {p : (Matrix (A×B) (A×B) ℂ × Matrix (B×C) (B×C) ℂ) |
      ¬productSeparable (entryContract p.1 p.2)} :=
  productSeparable_closed.isOpen_compl.preimage entryContract_joint_continuous

theorem nonsep_composition_stability
    (X : Matrix (A×B) (A×B) ℂ) (Y : Matrix (B×C) (B×C) ℂ)
    (h : ¬productSeparable (entryContract X Y)) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ X∈U ∧ Y∈V ∧
      ∀ X'∈U,∀ Y'∈V,¬productSeparable (entryContract X' Y') := by
  let W := {p : (Matrix (A×B) (A×B) ℂ × Matrix (B×C) (B×C) ℂ) |
      ¬productSeparable (entryContract p.1 p.2)}
  have hW : W∈𝓝 (X,Y) := composition_nonseparability_open.mem_nhds h
  rw [nhds_prod_eq,Filter.mem_prod_iff] at hW
  obtain ⟨U,u, V,v,hUV⟩ := hW
  refine ⟨interior U,interior V,isOpen_interior,isOpen_interior,mem_interior_iff_mem_nhds.mpr u,
    mem_interior_iff_mem_nhds.mpr v,fun X' hX Y' hY => ?_⟩
  exact hUV (show (X',Y')∈U ×ˢ V from ⟨interior_subset hX,interior_subset hY⟩)

theorem entryContract_neighborhood_lift
    (X : Matrix (A×B) (A×B) ℂ) (Y : Matrix (B×C) (B×C) ℂ)
    (W : Set (Matrix (A×C) (A×C) ℂ)) (oW : IsOpen W) (h : entryContract X Y∈W) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ X∈U ∧ Y∈V ∧
      ∀ X'∈U,∀ Y'∈V,entryContract X' Y'∈W := by
  let T := (fun p : (Matrix (A×B) (A×B) ℂ × Matrix (B×C) (B×C) ℂ) =>
    entryContract p.1 p.2) ⁻¹' W
  have hT : T∈𝓝 (X,Y) := (oW.preimage entryContract_joint_continuous).mem_nhds h
  rw [nhds_prod_eq,Filter.mem_prod_iff] at hT
  obtain ⟨U,u,V,v,hUV⟩ := hT
  refine ⟨interior U,interior V,isOpen_interior,isOpen_interior,mem_interior_iff_mem_nhds.mpr u,
    mem_interior_iff_mem_nhds.mpr v,fun X' hX Y' hY => ?_⟩
  exact hUV (show (X',Y')∈U ×ˢ V from ⟨interior_subset hX,interior_subset hY⟩)

#print axioms nonsep_composition_stability
end
end LeanSuite.PPTSlot
