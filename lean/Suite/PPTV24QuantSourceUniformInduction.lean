import Suite.PPTV24QuantSourceUniformSuccessor
import Suite.PPTV24QuantSourceUniformInitial
import Suite.PPTV24QuantActualGrowthCaps
import Suite.PPTV24QuantSmallParameterWitness
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (form marginalL)
noncomputable section
set_option maxHeartbeats 3200000

theorem quant_source_test_model_nonempty {A B P : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype P] {cap n s q a : ℕ}
    (S : QuantSourceUniformModel A B P cap n s q a) : Nonempty P := by
  obtain ⟨p,_⟩ := S.multiplicity (Fin 0) (by simp) (fun z=>Fin.elim0 z) (fun z=>Fin.elim0 z)
  exact ⟨p⟩

structure QuantSourceGrowingStage (m j : ℕ) where
  A : Type
  B : Type
  P : Type
  [fA : Fintype A]
  [fB : Fintype B]
  [fP : Fintype P]
  [eA : DecidableEq A]
  [eB : DecidableEq B]
  [eP : DecidableEq P]
  [nA : Nonempty A]
  [nB : Nonempty B]
  [nP : Nonempty P]
  pCount : Fintype.card P≤quantGrowthTestBudget m j
  model : QuantSourceUniformModel A B P (quantGrowthDimBudget m j) (j+1)
    (quantGrowthTestSize j) (quantGrowthMultiplicity m j) (6^j)

attribute [instance] QuantSourceGrowingStage.fA QuantSourceGrowingStage.fB QuantSourceGrowingStage.fP
  QuantSourceGrowingStage.eA QuantSourceGrowingStage.eB QuantSourceGrowingStage.eP
  QuantSourceGrowingStage.nA QuantSourceGrowingStage.nB QuantSourceGrowingStage.nP

theorem quant_source_growing_stages_exist (m j : ℕ) (hj : j≤m) :
    Nonempty (QuantSourceGrowingStage m j) := by
  induction j with
  | zero =>
    let b := quantGrowthInitialBob m
    let q := quantGrowthMultiplicity m 0
    have H : 2*q+3≤quantGrowthDimBudget m 0 := le_rfl
    obtain ⟨S⟩ := quant_source_projected_initial_uniform q (quantGrowthDimBudget m 0) H
    letI : Nonempty (Fin (2*q+3)) := ⟨⟨0,by omega⟩⟩
    letI : Nonempty (Fin 3↪Sym2 (Fin (2*q+3))) := quant_source_test_model_nonempty S
    letI : DecidableEq (Fin 3↪Sym2 (Fin (2*q+3))) := Classical.decEq _
    have pc : Fintype.card (Fin 3↪Sym2 (Fin (2*q+3)))≤quantGrowthTestBudget m 0 := by
      simpa only [quantGrowthTestBudget,quantGrowthInitialBob,q,Fintype.card_fin] using
        quant_actual_initial_ordered_triples_size (Fin (2*q+3))
    exact ⟨⟨Fin 3,Fin (2*q+3),Fin 3↪Sym2 (Fin (2*q+3)),pc,S⟩⟩
  | succ j ih =>
    obtain ⟨T⟩ := ih (by omega)
    let s := quantGrowthTestSize j
    let P' := QuantTestAssignment T.P 32
    let A' := QuantNewLabel T.P 32 s
    let B' := QuantSlot 32→T.B
    have s0 : 0<s := quant_growth_test_size_pos j
    have qt : (1+128*s)*quantGrowthMultiplicity m (j+1)≤quantGrowthMultiplicity m j :=
      (quant_growth_multiplicity_step m j (by omega)).symm.le
    obtain ⟨lP,lA,dL⟩ := quant_growth_budget_caps_next m j T.P T.pCount
    obtain ⟨S⟩ := quant_source_uniform_successor T.model (Nat.one_le_iff_ne_zero.mpr (by positivity)) s0 qt dL lA
    letI : Nonempty A' := Fintype.card_pos_iff.mp (by
      change 0<Fintype.card (QuantNewLabel T.P 32 s)
      rw [quant_new_labels_card]
      have : 0<Fintype.card T.P := Fintype.card_pos
      positivity)
    have S' : QuantSourceUniformModel A' B' P' (quantGrowthDimBudget m (j+1)) (j+1+1)
        (quantGrowthTestSize (j+1)) (quantGrowthMultiplicity m (j+1)) (6^(j+1)) := by
      rw [quantGrowthTestSize,show (6:ℕ)^(j+1)=6*(6:ℕ)^j from pow_succ' 6 j]
      simpa only [show (12:ℕ)*32^2=12288 by decide] using S
    exact ⟨⟨A',B',P',lP,S'⟩⟩

#print axioms quant_source_growing_stages_exist
end
end LeanSuite.PPTSlot

