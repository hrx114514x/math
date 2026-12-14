import Suite.PPTV23ReversibleLimitBlocks

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "V" => (Σ _ : I,A)
local notation "K" => (V×V)
local notation "C" => Matrix K K ℂ
local notation "U" => Matrix (A×A) (A×A) ℂ
local notation "J" => PPTChoi.choi
local notation "H" => (fun _ : I => A)
local notation "Local" => Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ
set_option maxHeartbeats 900000

theorem pairLift_sum_identity : (∑ ij : I×I,pairBlockLift H ij.1 ij.2 (1:U))=(1:C) := by
  ext p r
  simp only [Matrix.sum_apply]
  rw [Finset.sum_eq_single (p.1.1,p.2.1)]
  · by_cases h : r ∈ Set.range (pairBlockEmbed H p.1.1 p.2.1)
    · obtain ⟨z,hz⟩ := h
      rcases p with ⟨⟨i,a⟩,⟨j,b⟩⟩
      change pairBlockEmbed H i j z = r at hz
      rw [← hz]
      change pairBlockLift H i j (1:U) (pairBlockEmbed H i j (a,b)) (pairBlockEmbed H i j z) = _
      rw [pairBlockLift_entry_on,Matrix.one_apply,Matrix.one_apply]
      change (if (a,b)=z then (1:ℂ) else 0) =
        (if pairBlockEmbed H i j (a,b)=pairBlockEmbed H i j z then 1 else 0)
      simp only [(pairBlockEmbed_injective H i j).eq_iff]
    · rw [pairBlockLift_entry_off H _ _ _ _ _ (Or.inr h),Matrix.one_apply_ne]
      intro e
      exact h ⟨(p.1.2,p.2.2),e⟩
  · rintro ⟨i,j⟩ _ ne
    apply pairBlockLift_entry_off
    left
    intro e
    have h := (in_range_pairBlock H i j p).mp e
    exact ne (Prod.ext h.1.symm h.2.symm)
  · intro e
    exact (e (Finset.mem_univ _)).elim

theorem pairBlockLift_scale_sub (i j : I) (X : U) (c : ℂ) :
    pairBlockLift H i j (X-c•(1:U))=pairBlockLift H i j X-c•pairBlockLift H i j (1:U) := by
  simp only [pairBlockLift,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem strict_pair_blocks_glue [Nonempty I] [Nonempty A] (X : I×I→U)
    (p : ∀ ij,(X ij).PosDef) : (∑ ij,pairBlockLift H ij.1 ij.2 (X ij)).PosDef := by
  letI : Nonempty (A×A) := ⟨(Classical.choice ‹Nonempty A›,Classical.choice ‹Nonempty A›)⟩
  choose c pc mc using fun ij => posDef_margin_exists (X ij) (p ij)
  obtain ⟨k,-,hk⟩ := Finset.exists_min_image Finset.univ c (Finset.univ_nonempty : (Finset.univ : Finset (I×I)).Nonempty)
  let a := c k
  have ap : 0<a := pc k
  have localP (ij : I×I) : (X ij-(a:ℂ)•(1:U)).PosSemidef := by
    have hb : 0≤c ij-a := sub_nonneg.mpr (hk ij (Finset.mem_univ _))
    have z := LeanSuite.GlueV10.real_smul_psd (c ij-a) hb (Matrix.PosSemidef.one : (1:U).PosSemidef)
    convert (mc ij).add z using 1
    push_cast
    module
  have b : (∑ ij : I×I,pairBlockLift H ij.1 ij.2 (X ij-(a:ℂ)•(1:U))).PosSemidef := by
    have bb (s : Finset (I×I)) : (∑ ij ∈ s,pairBlockLift H ij.1 ij.2 (X ij-(a:ℂ)•(1:U))).PosSemidef := by
      induction s using Finset.induction_on with
      | empty => simp [Matrix.PosSemidef.zero]
      | insert ij s h ih =>
        rw [Finset.sum_insert h]
        exact (pairBlockLift_psd H ij.1 ij.2 _ (localP ij)).add ih
    exact bb _
  simp only [pairBlockLift_scale_sub,Finset.sum_sub_distrib,← Finset.smul_sum,pairLift_sum_identity] at b
  have oneP : ((a:ℂ)•(1:C)).PosDef := by
    rw [← Matrix.diagonal_one,← Matrix.diagonal_smul]
    apply Matrix.PosDef.diagonal
    intro i
    simpa using ap
  convert Matrix.PosDef.posSemidef_add b oneP using 1
  module

theorem reversible_finite_dephase_from_readout_blocks [Nonempty I] [Nonempty A]
    (q : I→I→ℝ) (G : I→I→Local) (t : ℝ)
    (q0 : ∀ i j,0≤q i j) (qs : ∀ i j,q i j=q j i) (gu : ∀ i j,G i j 1=1)
    (gs : ∀ i j,hsAdjointChoi (J (G i j))=J (G j i)) (gp : ∀ i j,(J (G i j)).PosSemidef)
    (tt : 0<t) (p : ∀ i j,(ptWord (J (reversibleReadout q G 0 t i j))).PosDef) :
    ∀ᶠ d : ℝ in atTop, (ptWord (J (expGenerator (reversibleJumpGenerator q G d) t))).PosDef := by
  apply reversible_finite_dephase_strict_transpose q G t q0 qs gu gs gp tt
  rw [reversible_fullyDephasedChoi_assembled,assembled_choi_eq_sum,ptWord_sum]
  simp_rw [pairBlockLift_ptWord]
  exact strict_pair_blocks_glue _ (fun ij => p ij.1 ij.2)

#print axioms reversible_finite_dephase_from_readout_blocks
end
end LeanSuite.PPTSlot
