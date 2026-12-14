import Suite.FranklV22YZLateS30Outer001DirectedAffine
import Suite.FranklV22YZLateS30Original001LabelledConsumer

namespace FranklV22YZLateS30Outer001RowAssembly
open Finset Set FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001DirectedAffine (check actual_normalized_formula_from_tile_check)
open FranklV22YZLateS30Original001LabelledConsumer
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateOuterNumerator (roof)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

private theorem uniform_partition_covers (a d q : ℝ) (n : ℕ)
    (hn : 0<n) (hl : a≤q) (hh : q≤a+n*d) :
    ∃ i : ℕ, i<n ∧ a+i*d≤q ∧ q≤a+(i+1)*d := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : q≤a+n*d
    · by_cases h0 : n=0
      · subst n
        refine ⟨0,by omega,by simpa using hl,?_⟩
        simpa using hh
      · obtain ⟨i,hi,h₁,h₂⟩ := ih (Nat.pos_of_ne_zero h0) h
        exact ⟨i,Nat.lt_succ_of_lt hi,h₁,h₂⟩
    · refine ⟨n,Nat.lt_succ_self n,le_of_not_ge h,?_⟩
      simpa [Nat.cast_succ] using hh

theorem actual_uniform_tiles_cover (D : Design) (N : 0<D.tiles)
    {q : ℝ} (Q : q∈Icc (D.lo:ℝ) (D.hi:ℝ)) :
    ∃ i<D.tiles, Holds (tileAt D i) q := by
  let d : ℝ := ((D.hi:ℝ)-D.lo)/D.tiles
  have nn : (D.tiles:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt N)
  have right : (D.lo:ℝ)+(D.tiles:ℝ)*d=(D.hi:ℝ) := by
    unfold d
    field_simp <;> ring
  obtain ⟨i,I,L,U⟩ := uniform_partition_covers D.lo d q D.tiles N Q.1 (by simpa only [right] using Q.2)
  refine ⟨i,I,?_⟩
  unfold Holds tileAt
  push_cast
  constructor
  · convert L using 1
    unfold d
    ring
  · convert U using 1
    unfold d
    ring

theorem actual_tile_left_in_original_band (D : Design) (N : 0<D.tiles)
    (order : D.lo≤D.hi) {i : ℕ} (I : i<D.tiles) :
    ((tileAt D i).lo:ℝ)∈Icc (D.lo:ℝ) (D.hi:ℝ) := by
  have K : (D.lo:ℝ)≤D.hi := Rat.cast_le.mpr order
  have n : 0<(D.tiles:ℝ) := by exact_mod_cast N
  have C : (i:ℝ)≤D.tiles := by exact_mod_cast I.le
  have nonneg : 0≤(D.hi:ℝ)-D.lo := sub_nonneg.mpr K
  unfold tileAt
  push_cast
  refine ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg nonneg (Nat.cast_nonneg _)) n.le),?_⟩
  have H : ((D.hi:ℝ)-D.lo)*(i:ℝ)/(D.tiles:ℝ)≤(D.hi:ℝ)-D.lo := by
    apply (div_le_iff₀ n).2
    exact mul_le_mul_of_nonneg_left C nonneg
  linarith only [H]

/-- Each actual closed profile row is discharged by its true tile witnesses.
No premise is checked on a nominal grid of q points rather than the intervals. -/
theorem original_001_row_from_directed_tiles {C I : Type*} [Fintype C] [Fintype I]
    (D : Design) (N : 0<D.tiles) (AB : D.lo≤D.hi)
    (A : 0<(D.lo:ℝ)) (B : (D.hi:ℝ)≤(roof:ℝ))
    (cert : ∀ i<D.tiles, ∃ (r : FranklV22YZLateOuterRowCoefficients.Row)
      (slope intercept target : ℚ) (depth : ℕ),
      build (tileAt D i) D.forced D.factor D.fee=some r ∧
      0≤(target:ℝ) ∧ check r (tileAt D i) slope intercept target depth=true)
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Q : q∈Icc (D.lo:ℝ) (D.hi:ℝ))
    (M : 0.6112≤m) (Mforced : (D.forced:ℝ)≤m) (E : (0.295:ℝ)≤m*A0 q)
    (account : ∀ r i, build (tileAt D i) D.forced D.factor D.fee=some r →
      labelledLower r v w z m≤score/sourceT) :
    0<score := by
  obtain ⟨i,hi,QI⟩ := actual_uniform_tiles_cover D N Q
  obtain ⟨r,s,b,t,d,Hr,T,Hc⟩ := cert i hi
  have roof1 : (roof:ℝ)<1 := by norm_num [roof]
  have qi : q∈Ioo (0:ℝ) 1 := ⟨A.trans_le Q.1,Q.2.trans_lt (B.trans_lt roof1)⟩
  have L := actual_tile_left_in_original_band D N AB hi
  have ML := build_mean_le Hr ⟨A.trans_le L.1,L.2.trans (B.trans roof1.le)⟩
    ⟨qi.1,qi.2.le⟩ QI M Mforced E
  obtain ⟨Ea,m0,_⟩ := build_fixes_allowance_and_floor Hr
  have AC : admissible r=true := by
    have h := Hc
    unfold check at h
    exact (Bool.and_eq_true_iff.mp h).1
  obtain ⟨_,Tau,_,D0,Rad,_,_,_,_,_⟩ := admissible_sound AC
  apply original_allowance001_labelled_law_from_actual_tile r v w z m q score
    hv0 hv hw0 hw hz hm he qi (Q.2.trans B) m0 ML Ea Tau D0 Rad _ (account r i Hr)
  intro p x pp S X FIT CAP
  exact T.trans_lt (actual_normalized_formula_from_tile_check r p x q s b t d QI pp S X FIT CAP Hc)

end FranklV22YZLateS30Outer001RowAssembly
#print axioms FranklV22YZLateS30Outer001RowAssembly.actual_uniform_tiles_cover
#print axioms FranklV22YZLateS30Outer001RowAssembly.original_001_row_from_directed_tiles
