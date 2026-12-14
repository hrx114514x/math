import Suite.FKSSamplingBasicRationalRecursiveGrid
import Suite.FKSSamplingActualMassBits

namespace FKS
open LeanSuite.SamplingThinning
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4300000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- Label-preserving lift of an arbitrary induced subfamily law. -/
theorem sampling_support_list_lift (ed : E→Finset V) (P : E→Prop) [DecidablePred P]
    (L : List (SamplingAtom {e : E // P e}))
    (hL : SamplingListProbability (fun e : {e : E // P e}=>ed e.val) L) :
    let f : {e : E // P e} ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
    SamplingListProbability ed (samplingLiftList f L) ∧
      (samplingLiftList f L).length=L.length ∧
      (∀ e : {e : E // P e},listSampleMarginal e.val (samplingLiftList f L)=listSampleMarginal e L) ∧
      (∀ e,¬P e→listSampleMarginal e (samplingLiftList f L)=0) := by
  intro f
  refine ⟨⟨?_,(sampling_lift_list_total f L).trans hL.2⟩,List.length_map _,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    refine ⟨(hL.1 b hb).1,?_⟩
    intro e he g hg hNe
    obtain ⟨e',he',rfl⟩ := Finset.mem_map.mp he
    obtain ⟨g',hg',rfl⟩ := Finset.mem_map.mp hg
    exact (hL.1 b hb).2 e' he' g' hg' (fun H=>hNe (congrArg f H))
  · intro e
    exact sampling_lift_list_marginal f L e
  · intro e he
    suffices H : ∀ R : List (SamplingAtom {e : E // P e}),
        listSampleMarginal e (samplingLiftList f R)=0 from H L
    intro R
    induction R with
    | nil => rfl
    | cons b R iR =>
      have HB : e∉b.2.map f := by
        intro H
        obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp H
        exact he q.property
      change (if e∈b.2.map f then b.1 else 0)+listSampleMarginal e (samplingLiftList f R)=0
      rw [if_neg HB,iR,zero_add]

/-- Ordinary grid sampler for every rational basic point, including zeros,
with the actual determinant bound for the common coordinate grid. -/
theorem ordinary_any_basic_rational_list_grid
    (n N B : ℕ) (hn : 2≤n)
    (hExp : (1/2:ℚ)^B≤samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)))
    (hCut : Real.log (16*(n:ℝ)/(samplingGammaRat n:ℝ)^2)≤
      (N:ℝ)*((samplingKappaRat n:ℝ)^2/(2*(n:ℝ)^2)))
    (ed : E→Finset V) (q : E→ℚ)
    (hE : Fintype.card E≤n) (hr : ∀ e,2≤(ed e).card ∧ (ed e).card≤n)
    (hq : (fun e=>(q e:ℝ))∈(fracSet ed).extremePoints ℝ) :
    ∃ (C : ℕ) (L : List (SamplingAtom E)), 0<C ∧ (C:ℤ)≤samplingBasicDenominatorBound V E ∧
      SamplingListProbability ed L ∧ L.length≤1+N+n+n*n ∧
      (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
      ∀ a∈L,denominatorGrid ((2^(B*N)*samplingAllRankDen n)*C) a.1 := by
  classical
  let x (e : E) := (q e:ℝ)
  let P (e : E) := 0<x e
  let X := {e : E // P e}
  letI : Fintype X := by unfold X; infer_instance
  let f : X ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let ed' (e : X) := ed e.val
  let q' (e : X) := q e.val
  let x' (e : X) := x e.val
  have hne (e : E) : (ed e).Nonempty := Finset.card_pos.mp ((by decide : 0<2).trans_le (hr e).1)
  obtain ⟨d,Q,hd,hDB,hQ⟩ := sampling_any_basic_denominator ed hne q hq
  let C := d.toNat
  have hDeq : (C:ℤ)=d := Int.toNat_of_nonneg hd.le
  have hC : 0<C := by omega
  have hQgrid (e : X) : denominatorGrid C (q' e) := by
    refine ⟨Q e.val,?_⟩
    have hh : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
    have H := (div_eq_iff hh).mp (hQ e.val).symm
    have HC : (C:ℚ)=(d:ℚ) := by exact_mod_cast hDeq
    change q e.val*(C:ℚ)=(Q e.val:ℚ)
    rw [HC]
    exact H.symm
  have hExt : x'∈(fracSet ed').extremePoints ℝ := gain_positive_support_extreme ed x hq hne
  have hCard : Fintype.card X≤n := (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hE
  obtain ⟨L,hL,hLen,hM,hGrid⟩ := ordinary_basic_rational_list_grid n N B C hn hExp hCut
    (Fintype.card X) V X rfl ed' x' q' hCard (fun e=>hr e.val) hExt
    (fun e=>e.property) (fun _=>rfl) hQgrid
  obtain ⟨hProb,hLen',hMarg,hOutside⟩ := sampling_support_list_lift ed P L hL
  refine ⟨C,samplingLiftList f L,hC,by rwa [hDeq],hProb,
    hLen'.le.trans (hLen.trans (by gcongr)),?_,?_⟩
  · intro e
    by_cases HP : P e
    · exact (hMarg ⟨e,HP⟩).trans (hM ⟨e,HP⟩)
    · rw [hOutside e HP]
      have HX : (q e:ℝ)=0 := le_antisymm (le_of_not_gt HP) (hq.1.1 e)
      have HQ : q e=0 := by exact_mod_cast HX
      rw [HQ,mul_zero]
  · have H := sampling_lift_list_grid f L (2^(B*N)*(C*samplingAllRankDen n)) hGrid
    simpa only [Nat.mul_assoc,Nat.mul_comm C] using H

#print axioms ordinary_any_basic_rational_list_grid
end FKS
