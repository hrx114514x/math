import Suite.FKSSamplingBasicReducedWidth
import Suite.FKSSamplingBasicScanWidth
import Suite.FKSSamplingBasicRestoreWidth
import Suite.FKSSamplingGaussianCachedDecomposition
import Suite.FKSSamplingExecAnyBasic

namespace FKS
open LeanSuite.SamplingThinning
set_option maxHeartbeats 4800000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def SamplingAnyBasicWorkWidth (ed : E→Finset V) (n : ℕ) (q : E→ℚ) : Prop :=
  let X := {e : E // 0<q e}
  let ed' (e : X) := ed e.val
  let q' (e : X) := q e.val
  let N := samplingExplicitFuel n
  let B := samplingExplicitBitCap n
  ∃ D : ℕ, 0<D ∧ (D:ℤ)≤samplingBasicDenominatorBound V E ∧
    (∀ z∈samplingExecBasicScanAmounts n (n+1) V X ed' q',
      samplingRationalBitsBox (samplingBasicScanBox n D:ℕ) z) ∧
    (∀ z∈samplingExecBasicRestoreAmounts n (n+1) V X ed' q',
      denominatorGrid (2^(B*N)*(D*samplingAllRankDen n)) z∧0≤z∧z≤1) ∧
    samplingExecBasicReducedWidth n D (n+1) V X ed' q'

theorem sampling_actual_any_basic_work_width (ed : E→Finset V) (n : ℕ) (hn : 2≤n)
    (q : E→ℚ) (hE : Fintype.card E≤n) (hr : ∀ e,2≤(ed e).card∧(ed e).card≤n)
    (hq : (fun e=>(q e:ℝ))∈(fracSet ed).extremePoints ℝ) :
    SamplingAnyBasicWorkWidth ed n q := by
  classical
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

  have hPos (e : X) : 0<x' e := by
    have H : (0:ℚ)<q e.val := e.property
    show (0:ℝ)<(q e.val:ℝ)
    exact_mod_cast H
  have Hscan := sampling_exec_basic_scan_width n C hn hC (Fintype.card X) V X rfl (n+1)
    ed' x' q' hCard (fun e=>hr e.val) hExt hPos (fun _=>rfl) hQgrid
  obtain ⟨_,_,_,_,_,_,Hrestore⟩ := sampling_exec_basic_restore_width n C hn
    (Fintype.card X) V X rfl (n+1) (by omega) ed' x' q' hCard (fun e=>hr e.val)
    hExt hPos (fun _=>rfl) hQgrid
  have Hred := sampling_exec_basic_reduced_width n C hn hC (Fintype.card X) V X rfl (n+1)
    ed' x' q' hCard (fun e=>hr e.val) hExt hPos (fun _=>rfl) hQgrid
  exact ⟨C,hC,by rwa [hDeq],Hscan,Hrestore,Hred⟩

/-- All positive basic inputs encountered in the actual outer mixture
have polynomially bounded plane scans/restorations and the complete
reduced leaf trace, regardless of their zero original coordinates. -/
theorem sampling_actual_decomposed_basic_work_width (ed : E→Finset V) (q : E→ℚ) (n : ℕ) (hn : 2≤n)
    (cols : List E) (verts : List V) (hCols : ∀ e,e∈cols) (hNd : cols.Nodup) (hV : ∀ v,v∈verts)
    (hE : Fintype.card E≤n) (hr : ∀ e,2≤(ed e).card∧(ed e).card≤n)
    (hq : Feasible ed (fun e=>(q e:ℝ))) (Atoms : List ((E→ℚ)×ℚ))
    (hAtoms : samplingExecFractionalDecomposeCached ed cols verts q=some Atoms) :
    ∀ a∈Atoms,SamplingAnyBasicWorkWidth ed n a.1 := by
  obtain ⟨L,hL,hB,_,_,_⟩ := sampling_exec_fractional_decompose_correct ed cols verts hCols hNd hV
    q (fun e=>Finset.card_pos.mp ((by decide : 0<2).trans_le (hr e).1)) hq
  rw [sampling_exec_fractional_decompose_cached_eq ed cols hCols] at hAtoms
  have H : Atoms=L := Option.some.inj (hAtoms.symm.trans hL)
  subst Atoms
  exact fun a ha=>sampling_actual_any_basic_work_width ed n hn a.1 hE hr (hB a ha).2

#print axioms sampling_actual_decomposed_basic_work_width
end FKS
