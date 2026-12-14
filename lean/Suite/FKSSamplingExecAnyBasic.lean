import Suite.FKSSamplingOuterBasicSupport
import Suite.FKSSamplingExecBasicProof

namespace FKS
open LeanSuite.SamplingThinning
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingExecAnyBasic (ed : E→Finset V) (n : ℕ) (q : E→ℚ) : Option (List (SamplingAtom E)) :=
  let X := {e : E // 0<q e}
  let f : X ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  (samplingExecBasic n (n+1) V X (fun e=>ed e.val) (fun e=>q e.val)).map (samplingLiftList f)

/-- Ordinary grid sampler for every rational basic point, including zeros,
with the actual determinant bound for the common coordinate grid. -/
theorem sampling_exec_any_basic_correct
    (n : ℕ) (hn : 2≤n)
    (ed : E→Finset V) (q : E→ℚ)
    (hE : Fintype.card E≤n) (hr : ∀ e,2≤(ed e).card ∧ (ed e).card≤n)
    (hq : (fun e=>(q e:ℝ))∈(fracSet ed).extremePoints ℝ) :
    let N := samplingExplicitFuel n
    let B := samplingExplicitBitCap n
    ∃ (C : ℕ) (L : List (SamplingAtom E)), samplingExecAnyBasic ed n q=some L ∧ 0<C ∧ (C:ℤ)≤samplingBasicDenominatorBound V E ∧
      SamplingListProbability ed L ∧ L.length≤1+N+n+n*n ∧
      (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
      ∀ a∈L,denominatorGrid ((2^(B*N)*samplingAllRankDen n)*C) a.1 := by
  classical
  intro N B
  let x (e : E) := (q e:ℝ)
  let P (e : E) := 0<q e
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
  have HP : P=(fun e=>0<x e) := by
    funext e
    apply propext
    change (0:ℚ)<q e ↔ (0:ℝ)<(q e:ℝ)
    exact_mod_cast Iff.rfl
  have hAux (W : E→Prop) (h : W=(fun e=>0<x e)) (I : Fintype {e : E // W e}) :
      (fun e : {e : E // W e}=>x e.val)∈
        (@fracSet V {e : E // W e} _ I (fun e=>ed e.val)).extremePoints ℝ := by
    subst W
    have hF := gain_positive_support_extreme ed x hq hne
    convert hF using 1
    apply congrArg (Set.extremePoints ℝ)
    exact congrArg (fun J : Fintype {e : E // 0<x e} =>
      @fracSet V {e : E // 0<x e} _ J (fun e=>ed e.val)) (Subsingleton.elim _ _)
  have hExt : x'∈(fracSet ed').extremePoints ℝ := hAux P HP inferInstance
  have hCard : Fintype.card X≤n := (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hE
  obtain ⟨L,hRun,hL,hLen,hM,hGrid⟩ := sampling_exec_basic_correct n C hn
    (Fintype.card X) V X rfl (n+1) (by omega) ed' x' q' hCard (fun e=>hr e.val) hExt
    (fun e=>by
      have H : (0:ℚ)<q e.val := e.property
      show (0:ℝ)<(q e.val:ℝ)
      exact_mod_cast H) (fun _=>rfl) hQgrid
  obtain ⟨hProb,hLen',hMarg,hOutside⟩ := sampling_support_list_lift ed P L hL
  refine ⟨C,samplingLiftList f L,?_,hC,by rwa [hDeq],hProb,
    hLen'.le.trans (hLen.trans (by change 1+N+n+Fintype.card X*n≤_; gcongr)),?_,?_⟩
  · change (samplingExecBasic n (n+1) V X ed' q').map (samplingLiftList f)=_
    rw [hRun]
    rfl
  · intro e
    by_cases HP : P e
    · exact (hMarg ⟨e,HP⟩).trans (hM ⟨e,HP⟩)
    · rw [hOutside e HP]
      have Hq0 : (0:ℚ)≤q e := by
        have H : (0:ℝ)≤(q e:ℝ) := hq.1.1 e
        exact_mod_cast H
      have HQ : q e=0 := le_antisymm (le_of_not_gt HP) Hq0
      rw [HQ,mul_zero]
  · have H := sampling_lift_list_grid f L (2^(B*N)*(C*samplingAllRankDen n)) hGrid
    simpa only [Nat.mul_assoc,Nat.mul_comm C] using H

#print axioms sampling_exec_any_basic_correct
end FKS
