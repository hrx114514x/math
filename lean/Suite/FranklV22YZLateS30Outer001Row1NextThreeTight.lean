import Suite.FranklV22YZLateS30Outer001RepricedRowAssembly
import Suite.FranklV22YZLateS30Outer001FourthRowLastLabelled

namespace FranklV22YZLateS30Outer001Row1NextThreeTight
open Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001RowAssembly (reprice)
open FranklV22YZLateS30Outer001DirectedAffine (check actual_normalized_formula_from_tile_check)
open FranklV22YZLateS30Original001LabelledConsumer
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateOuterNumerator (roof)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

def candidates : List (ℕ×ℚ×ℚ×ℚ) :=
  [(4,0.485,0.411,0.2972),(5,0.463,0.401,0.2806),(6,0.481,0.406,0.2890)]

def checkCandidate (t : ℕ×ℚ×ℚ×ℚ) : Bool :=
  let (i,η,s,b) := t
  match build (tileAt row1 i) row1.forced row1.factor row1.fee with
  | none => false
  | some r => check (reprice r η) (tileAt row1 i) s b 0.001 18

set_option maxRecDepth 22000 in
theorem next_three_original_numeric : candidates.all checkCandidate=true := by native_decide

theorem exact_new_actual_labelled_cell {C I : Type*} [Fintype C] [Fintype I]
    {i : ℕ} {η s b : ℚ} (hit : (i,η,s,b)∈candidates)
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Q : q∈Ioo (0:ℝ) 1) (Qr : q≤(roof:ℝ)) (HQ : Holds (tileAt row1 i) q)
    (Mf : (row1.forced:ℝ)≤m) (Ent : (0.295:ℝ)≤m*A0 q)
    (account : labelledLower accountingRow v w z m≤score/sourceT) : 0<score := by
  have Hn := (List.all_eq_true.mp next_three_original_numeric) (i,η,s,b) hit
  have Qlo : ((tileAt row1 i).lo:ℝ)∈Ioc (0:ℝ) 1 := by
    have h : i=4 ∨ i=5 ∨ i=6 := by
      simp only [candidates,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
      rcases hit with A|A|A
      · exact Or.inl A.1
      · exact Or.inr (Or.inl A.1)
      · exact Or.inr (Or.inr A.1)
    rcases h with rfl|rfl|rfl <;> norm_num [tileAt,row1,Set.mem_Ioc]
  unfold checkCandidate at Hn
  cases H : build (tileAt row1 i) row1.forced row1.factor row1.fee with
  | none => simp [H] at Hn
  | some r =>
    simp only [H] at Hn
    have Mf' : 0.6112≤m := (by norm_num [row1] : (0.6112:ℝ)≤(row1.forced:ℝ)).trans Mf
    have L := build_mean_le H Qlo ⟨Q.1,Q.2.le⟩ HQ Mf' Mf Ent
    obtain ⟨Ea,M0,_⟩ := build_fixes_allowance_and_floor H
    have AC : admissible (reprice r η)=true := by
      have h := Hn
      unfold check at h
      exact (Bool.and_eq_true_iff.mp h).1
    obtain ⟨_,Tau,_,D0,Rad,_,_,_,_,_⟩ := admissible_sound AC
    have Ac : labelledLower (reprice r η) v w z m≤score/sourceT := by
      simpa only [labelledLower,reprice,accountingRow,Ea] using account
    apply original_allowance001_labelled_law_from_actual_tile (reprice r η) v w z m q score
      hv0 hv hw0 hw hz hm he Q Qr M0 L Ea Tau D0 Rad _ Ac
    intro p x P S X FIT CAP
    exact (by norm_num : (0:ℝ)≤((0.001:ℚ):ℝ)).trans_lt
      (actual_normalized_formula_from_tile_check (reprice r η) p x q s b 0.001 18 HQ P S X FIT CAP Hn)

end FranklV22YZLateS30Outer001Row1NextThreeTight
#print axioms FranklV22YZLateS30Outer001Row1NextThreeTight.exact_new_actual_labelled_cell
