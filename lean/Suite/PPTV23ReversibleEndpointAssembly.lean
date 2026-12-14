import Suite.PPTV23ReversibleStrictBlockGlue
import Suite.PPTV23ReversibleExponentHS
import Suite.PPTV22PaddedCorner

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "V" => (Σ _ : I,A)
local notation "M" => Matrix V V ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi
local notation "H" => (fun _ : I => A)
local notation "Local" => Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ

theorem reversible_nonEB_of_readout (q : I→I→ℝ) (G : I→I→Local) (d t : ℝ) (i j : I)
    (h : ¬productSeparable (J (reversibleReadout q G 0 t i j))) :
    ¬productSeparable (J (expGenerator (reversibleJumpGenerator q G d) t)) := by
  intro sep
  apply h
  rw [←reversibleReadout_dephase_independent q G d 0 t i j,reversibleReadout,choi_mapFromChoi]
  exact any_choi_separable_compression H _ sep i j

/-- Actual finite reversible semigroup, reducing its strict-PPT and non-EB
claims to the two diagonal-block calculations in the source's path expansion.
No approximation or dephasing limit occurs in the resulting time maps. -/
theorem reversible_semigroup_from_path_endpoints [Nonempty I] [Nonempty A]
    (q : I→I→ℝ) (G : I→I→Local)
    (q0 : ∀ i j,0≤q i j) (qs : ∀ i j,q i j=q j i) (gu : ∀ i j,G i j 1=1)
    (gs : ∀ i j,hsAdjointChoi (J (G i j))=J (G j i)) (gp : ∀ i j,(J (G i j)).PosSemidef)
    (t : ℝ) (i j : I)
    (p : ∀ a b,(ptWord (J (reversibleReadout q G 0 1 a b))).PosDef)
    (h : ¬productSeparable (J (reversibleReadout q G 0 t i j))) :
    ∃ S : ℝ→E, S 0=LinearMap.id ∧ (∀ s r,S (s+r)=(S s).comp (S r)) ∧
      Continuous (fun s => J (S s)) ∧ (∀ s,HSSelfAdjoint (S s)) ∧
      (∀ s,0≤s → S s 1=1 ∧ (∀ X,(S s X).trace=X.trace) ∧ (J (S s)).PosSemidef) ∧
      (ptWord (J (S 1))).PosDef ∧ ¬productSeparable (J (S t)) := by
  have uu := reversible_finite_dephase_from_readout_blocks q G 1 q0 qs gu gs gp (by norm_num) p
  obtain ⟨d,hp,hd⟩ :=
    (uu.and (eventually_ge_atTop ((∑ i,(sourceExitRate q i)^2)/2))).exists
  let L := reversibleJumpGenerator q G d
  refine ⟨expGenerator L,expGenerator_zero L,expGenerator_comp L,expGenerator_continuous L,?_,?_,hp,?_⟩
  · exact expGenerator_hsSelfAdjoint L (source_reversible_generator_HS q G d qs gs)
  · exact fun s hs => reversible_generator_induces_CPTP q G d s q0 qs gu gs gp hs hd
  · exact reversible_nonEB_of_readout q G d t i j h

#print axioms reversible_semigroup_from_path_endpoints
end
end LeanSuite.PPTSlot
