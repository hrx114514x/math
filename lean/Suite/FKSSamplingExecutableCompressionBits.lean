import Suite.FKSSamplingExecutableCompression
import Suite.FKSSamplingExecutableCircuitSize

namespace FKS
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4500000
section
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem sampling_exec_compress_once_pivot_bound (cols : List E) (hCols : ∀ e,e∈cols)
    (L R : List (SamplingAtom E)) (p : ℕ) (hLen : L.length=Fintype.card E+2)
    (hRun : samplingExecCompressOnce cols L=some (R,p)) :
    p≤samplingCircuitPivotBound (Fintype.card E) := by
  let M (j : Fin L.length) := (L.get j).2
  let w (j : Fin L.length) := (L.get j).1
  have hm : Fintype.card E+1<L.length := by omega
  obtain ⟨d,hD,_,_,_,_⟩ := sampling_exec_circuit_correct cols hCols M hm
  have hBound := sampling_exec_circuit_integer_size cols hCols M hm d hD
  let u := samplingIntegralCircuit d
  let Cand := samplingCircuitCandidates w u
  change (do
    let q ← samplingExecCircuit cols M
    let a ← samplingOrderedMin (samplingCircuitCandidates w (samplingIntegralCircuit q))
    return ((List.ofFn (fun j=>(w j-a.2*(samplingIntegralCircuit q j:ℚ),M j))).filter
      (fun z=>0<z.1),(samplingIntegralCircuit q a.1).toNat))=some (R,p) at hRun
  rw [hD] at hRun
  change Option.bind (samplingOrderedMin Cand) _=some (R,p) at hRun
  cases H : samplingOrderedMin Cand with
  | none => rw [H] at hRun; contradiction
  | some a =>
    rw [H] at hRun
    change some (_, (u a.1).toNat)=some (R,p) at hRun
    have hp : (u a.1).toNat=p := congrArg Prod.snd (Option.some.inj hRun)
    have HA : (u a.1).toNat≤(samplingCircuitCoeffBound (Fintype.card E) L.length)^(L.length+1) := by
      have H := hBound a.1
      change |u a.1|≤_ at H
      have HU := (le_abs_self (u a.1)).trans H
      omega
    rw [hp,hLen] at HA
    exact HA

theorem sampling_exec_compress_prefix_pivot_bound (cols : List E) (hCols : ∀ e,e∈cols)
    (L R : List (SamplingAtom E)) (p : ℕ) (hLen : Fintype.card E+1<L.length)
    (hRun : samplingExecCompressPrefix cols L=some (R,p)) :
    p≤samplingCircuitPivotBound (Fintype.card E) := by
  let A := L.take (Fintype.card E+2)
  have hA : A.length=Fintype.card E+2 := by
    unfold A
    rw [List.length_take,Nat.min_eq_left (by omega)]
  change (samplingExecCompressOnce cols A).map _=some (R,p) at hRun
  cases H : samplingExecCompressOnce cols A with
  | none => simp [H] at hRun
  | some z =>
    rcases z with ⟨P,c⟩
    rw [H] at hRun
    change some (_,c)=some (R,p) at hRun
    have hp : c=p := congrArg Prod.snd (Option.some.inj hRun)
    subst p
    exact sampling_exec_compress_once_pivot_bound cols hCols A P c hA H

/-- The actual returned compression multiplier is at most a fixed
polynomial-bit pivot bound raised to the input list length. -/
theorem sampling_exec_compress_product_bound (cols : List E) (hCols : ∀ e,e∈cols)
    (ed : E→Finset V) (n : ℕ) (L R : List (SamplingAtom E)) (C : ℕ)
    (hL : SamplingListProbability ed L) (hn : L.length<n)
    (hRun : samplingExecCompress cols n L=some (R,C)) :
    C≤samplingCircuitPivotBound (Fintype.card E)^L.length := by
  let B := samplingCircuitPivotBound (Fintype.card E)
  have hB : 1≤B := sampling_circuit_pivot_bound_pos _
  induction n generalizing L R C with
  | zero => omega
  | succ n ih =>
    by_cases H : L.length≤Fintype.card E+1
    · have HC : 1=C := by
        simp only [samplingExecCompress,if_pos H,Option.some.injEq,Prod.mk.injEq] at hRun
        exact hRun.2
      rw [← HC]
      exact one_le_pow₀ hB
    obtain ⟨P,p,hP,_,hLen,hLaw,_,_⟩ :=
      sampling_exec_compress_prefix_correct cols hCols ed L hL (by omega)
    obtain ⟨S,c,hS,_,_,_,_,_⟩ :=
      sampling_exec_compress_correct cols hCols ed n P hLaw (by omega)
    have hp := sampling_exec_compress_prefix_pivot_bound cols hCols L P p (by omega) hP
    have hc := ih P S c hLaw (by omega) hS
    have HC : p*c=C := by
      simp only [samplingExecCompress,if_neg H,hP] at hRun
      change Option.bind (samplingExecCompress cols n P) _=some (R,C) at hRun
      rw [hS] at hRun
      change some (S,p*c)=some (R,C) at hRun
      exact congrArg Prod.snd (Option.some.inj hRun)
    rw [← HC]
    calc
      _ ≤ B*B^P.length := Nat.mul_le_mul hp hc
      _ = B^(P.length+1) := by rw [pow_succ,mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right hB (by omega)

end

variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- Fully quantified output-grid bound for actual recompressed ordinary
sampling. The second factor is the exact algorithm's pivot product,
bounded using the returned Gaussian circuit, not a replacement vector. -/
theorem sampling_exec_ordinary_compressed_grid_bound (ed : E→Finset V) (q : E→ℚ)
    (n : ℕ) (hn : 2≤n) (verts : List V) (hVerts : ∀ v,v∈verts)
    (hE : Fintype.card E≤n)
    (hr : ∀ e,1≤(ed e).card ∧ (ed e).card≤n)
    (hq : Feasible ed (fun e=>(q e:ℝ))) :
    let X := {e : E // 2≤(ed e).card}
    let q' (e : X) := q e.val
    let m := Fintype.card X
    let G := 2^(samplingExplicitBitCap n*samplingExplicitFuel n)*samplingAllRankDen n
    let M := (samplingBasicDenominatorBound V X).toNat
    let U := (Fintype.card E+1)*(1+samplingExplicitFuel n+n+n*n)+Fintype.card E
    ∃ (L : List (SamplingAtom E)) (C D : ℕ),
      samplingExecOrdinaryCompressed ed q n verts=some (L,C) ∧
      SamplingListProbability ed L ∧ L.length≤Fintype.card E+1 ∧
      (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
      0<C ∧ C≤samplingCircuitPivotBound (Fintype.card E)^U ∧
      0<D ∧ D≤samplingInputDen q*(samplingInputDen q'*M^m*(G*M^(m+1))) ∧
      ∀ a∈L,denominatorGrid (D*C) a.1 := by
  intro X q' m G M U
  obtain ⟨R,D,hRun,hR,hLen,hMarg,hD,hBound,hGrid⟩ := sampling_exec_ordinary_correct
    ed q n hn verts hVerts hE hr hq
  let cols := (Finset.univ : Finset E).sort (·≤·)
  let P := R.filter (fun p=>0<p.1)
  have hCols (e : E) : e∈cols := by simp [cols]
  obtain ⟨hTot,hM⟩ := sampling_filter_positive_preserves R (fun a ha=>(hR.1 a ha).1)
  have hP : SamplingListProbability ed P :=
    ⟨fun a ha=>hR.1 a (List.mem_filter.mp ha).1,hTot.trans hR.2⟩
  obtain ⟨S,C,hS,hC,hSize,hSL,hMS,hGS⟩ := sampling_exec_compress_correct cols
    hCols ed (P.length+1) P hP (by omega)
  have hCB := sampling_exec_compress_product_bound cols hCols ed (P.length+1)
    P S C hP (by omega) hS
  have hPL : P.length≤U := (List.length_filter_le _ _).trans hLen
  refine ⟨S,C,D,?_,hSL,hSize,fun e=>(hMS e).trans ((hM e).trans (hMarg e)),hC,
    hCB.trans (Nat.pow_le_pow_right (sampling_circuit_pivot_bound_pos _) hPL),hD,hBound,?_⟩
  · unfold samplingExecOrdinaryCompressed
    rw [hRun]
    exact hS
  · exact hGS D (fun a ha=>hGrid a (List.mem_filter.mp ha).1)

#print axioms sampling_exec_ordinary_compressed_grid_bound
end FKS
