import Suite.PPTV23ReversibleMarkedCut
import Suite.PPTV23ReversibleMarkovMain
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi

theorem closed_psd_matrix_probe : IsClosed {X : C | X.PosSemidef} := by
  have h : {X : C | X.PosSemidef} =
      {X : C | Xᴴ=X} ∩ ⋂ v : A×A→ℂ, {X : C | 0≤star v ⬝ᵥ X *ᵥ v} := by
    ext X
    simp [Matrix.PosSemidef,Matrix.IsHermitian]
  rw [h]
  apply IsClosed.inter
  · apply isClosed_eq _ continuous_id
    change Continuous (fun X : C => fun i j => star (X j i))
    exact continuous_pi (fun i => continuous_pi (fun j => Complex.continuous_conj.comp
      ((continuous_apply i).comp (continuous_apply j))))
  · apply isClosed_iInter
    intro v
    have cv : Continuous (fun X : C => star v ⬝ᵥ X *ᵥ v) := by
      unfold dotProduct Matrix.mulVec
      fun_prop
    change IsClosed ({X : C | 0≤(star v ⬝ᵥ X *ᵥ v).re} ∩ {X : C | 0=(star v ⬝ᵥ X *ᵥ v).im})
    exact (isClosed_le continuous_const (Complex.continuous_re.comp cv)).inter
      (isClosed_eq continuous_const (Complex.continuous_im.comp cv))

theorem actual_continuous_PPT_cut (P : ℝ→L)
    (comp : ∀ s t, P (s+t)=(P s).comp (P t))
    (cp : ∀ t≥0,(J (P t)).PosSemidef)
    (cont : Continuous (fun t => J (P t)))
    (a : ℝ) (a0 : 0≤a)
    (atOne : (ptWord (J (P 1))).PosSemidef)
    (atHalf : ¬(ptWord (J (P a))).PosSemidef) :
    ∃ τ : ℝ, a<τ ∧ τ≤1 ∧
      ∀ t : ℝ, 0≤t → ((ptWord (J (P t))).PosSemidef ↔ τ≤t) := by
  let S := {t : ℝ | 0≤t ∧ (ptWord (J (P t))).PosSemidef}
  have hS : IsClosed S := by
    apply IsClosed.inter (isClosed_le continuous_const continuous_id)
    apply closed_psd_matrix_probe.preimage
    have cpt : Continuous (ptWord : C→C) := by
      change Continuous (fun X : C => fun (i j : A×A) => X (i.1,j.2) (j.1,i.2))
      exact continuous_pi (fun i => continuous_pi (fun j =>
        (continuous_apply (j.1,i.2)).comp (continuous_apply (i.1,j.2))))
    exact cpt.comp cont
  have pos : ∀ {s t}, s∈S → s≤t → t∈S := by
    intro s t hs st
    have eq : t=(t-s)+s := by ring
    refine ⟨hs.1.trans st,?_⟩
    rw [eq,comp]
    exact composition_earlier_PPT _ _ hs.2 (cp (t-s) (sub_nonneg.mpr st))
  have one : (1:ℝ)∈S := ⟨zero_le_one,atOne⟩
  have below : BddBelow S := ⟨0,fun _ hx => hx.1⟩
  have sm : sInf S∈S := hS.csInf_mem ⟨1,one⟩ below
  refine ⟨sInf S,?_,csInf_le below one,?_⟩
  · exact lt_of_not_ge (fun h => atHalf (pos sm h).2)
  · intro t ht
    exact ⟨fun h => csInf_le below ⟨ht,h⟩,fun h => (pos sm h).2⟩

#print axioms actual_continuous_PPT_cut
end
end LeanSuite.PPTSlot
