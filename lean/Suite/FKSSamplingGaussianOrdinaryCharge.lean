import Suite.FKSSamplingGaussianCachedOrdinary
import Suite.FKSSamplingGaussianCachedWalkCharge
import Suite.FKSSamplingGaussianCachedCompressionCharge

namespace FKS
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5300000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- The actual cached fractional subroutine, with the same output and a
polynomial total Gaussian charge over all walks in the decomposition. -/
def samplingExecFractionalDecomposeCachedCharged (ed : E→Finset V) (cols : List E)
    (verts : List V) (x : E→ℚ) : Option (List ((E→ℚ)×ℚ))×ℕ :=
  samplingExecBasicDecomposeCachedCharged (cols.map Sum.inl++verts.map Sum.inr) cols
    (samplingExecFractionalConstraint ed) samplingExecFractionalRhs (cols.length+1) x

theorem sampling_exec_fractional_decompose_cached_charged_result (ed : E→Finset V)
    (cols : List E) (verts : List V) (x : E→ℚ) :
    (samplingExecFractionalDecomposeCachedCharged ed cols verts x).1=
      samplingExecFractionalDecomposeCached ed cols verts x :=
  sampling_exec_basic_decompose_cached_charged_result _ _ _ _ _ _

theorem sampling_exec_fractional_decompose_cached_gaussian_charge (ed : E→Finset V)
    (cols : List E) (verts : List V) (x : E→ℚ) :
    (samplingExecFractionalDecomposeCachedCharged ed cols verts x).2≤
      (cols.length+1)*((cols.length+1)*(cols.length*samplingGaussianLevelBudget
        (cols.length+verts.length) cols.length (Fintype.card E))) := by
  unfold samplingExecFractionalDecomposeCachedCharged
  have H := sampling_exec_basic_decompose_cached_gaussian_charge (cols.map Sum.inl++verts.map Sum.inr)
    cols (samplingExecFractionalConstraint ed) samplingExecFractionalRhs (cols.length+1) x
  have HLen : (cols.map (Sum.inl : E→E⊕V)++verts.map Sum.inr).length=cols.length+verts.length := by simp
  rwa [HLen] at H

/-- End-to-end observed Gaussian charge of both actual cached sites.
All non-Gaussian FKS operations are intentionally outside this count. -/
def samplingExecOrdinaryGaussianCharged (ed : E→Finset V) (q : E→ℚ) (n : ℕ)
    (verts : List V) : Option (List (SamplingAtom E)×ℕ)×ℕ :=
  let X := {e : E // 2≤(ed e).card}
  let ed' (e : X) := ed e.val
  let q' (e : X) := q e.val
  let f : X ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let A := samplingExecFractionalDecomposeCachedCharged ed' (samplingOrdinaryBigCols ed) verts q'
  let R : Option (List (SamplingAtom E)) := do
    let L ← A.1
    let B ← samplingExecSpliceLists ed' n L
    pure (samplingRestoreSingletons ed q (samplingOrdinarySingletonOrder ed)
      (samplingLiftList f (samplingSpliceLists B)))
  match R with
  | none => (none,A.2)
  | some L =>
    let pos := L.filter (fun p=>0<p.1)
    let R := samplingExecCompressCachedCharged ((Finset.univ : Finset E).sort (·≤·)) (pos.length+1) pos
    (R.1,A.2+R.2)

theorem sampling_exec_ordinary_gaussian_charged_result (ed : E→Finset V) (q : E→ℚ)
    (n : ℕ) (verts : List V) :
    (samplingExecOrdinaryGaussianCharged ed q n verts).1=
      samplingExecOrdinaryCompressedCached ed q n verts := by
  let T := samplingExecOrdinaryCached ed q n verts
  let cols := (Finset.univ : Finset E).sort (·≤·)
  simp only [samplingExecOrdinaryGaussianCharged,sampling_exec_fractional_decompose_cached_charged_result]
  change (match T with
    | none => _
    | some L =>
      let pos : List (SamplingAtom E) := L.filter (fun p=>0<p.1)
      let R := samplingExecCompressCachedCharged cols (pos.length+1) pos
      (R.1,_)).1 =
    Option.bind T (fun L=>
      let pos := L.filter (fun p=>0<p.1)
      samplingExecCompressCached cols (pos.length+1) pos)
  cases T with
  | none => rfl
  | some L => exact sampling_exec_compress_cached_charged_result _ _ _

/-- The Gaussian part of the complete computed ordinary program has a
polynomial charge in the input dimensions and the already-proved list
budget. This does not count the other stages of the construction. -/
theorem sampling_exec_ordinary_gaussian_charge_bound (ed : E→Finset V) (q : E→ℚ)
    (n : ℕ) (hn : 2≤n) (verts : List V) (hVerts : ∀ v,v∈verts)
    (hE : Fintype.card E≤n) (hr : ∀ e,1≤(ed e).card∧(ed e).card≤n)
    (hq : Feasible ed (fun e=>(q e:ℝ))) :
    let m := Fintype.card {e : E // 2≤(ed e).card}
    (samplingExecOrdinaryGaussianCharged ed q n verts).2 ≤
      (m+1)*((m+1)*(m*samplingGaussianLevelBudget (m+verts.length) m m))+
      (samplingOrdinarySizeBudget E n+1)*((Fintype.card E+2)*
        samplingGaussianLevelBudget (Fintype.card E+1) (Fintype.card E+2) (Fintype.card E+2)) := by
  classical
  intro m
  let X := {e : E // 2≤(ed e).card}
  let ed' (e : X) := ed e.val
  let q' (e : X) := q e.val
  let cols := samplingOrdinaryBigCols ed
  let A := samplingExecFractionalDecomposeCachedCharged ed' cols verts q'
  have hColLen : cols.length=m := by simp [cols,samplingOrdinaryBigCols,m]
  have hCharge : A.2≤(m+1)*((m+1)*(m*samplingGaussianLevelBudget (m+verts.length) m m)) := by
    have H := sampling_exec_fractional_decompose_cached_gaussian_charge ed' cols verts q'
    change A.2≤_ at H
    simpa only [hColLen] using H
  obtain ⟨L,D,hRun,_,hLen,_,_,_,_⟩ :=
    sampling_exec_ordinary_correct ed q n hn verts hVerts hE hr hq
  have hCached : samplingExecOrdinaryCached ed q n verts=some L :=
    (sampling_exec_ordinary_cached_eq ed q n verts).trans hRun
  let T : Option (List (SamplingAtom E)) := do
    let As ← A.1
    let B ← samplingExecSpliceLists ed' n As
    pure (samplingRestoreSingletons ed q (samplingOrdinarySingletonOrder ed)
      (samplingLiftList (⟨Subtype.val,Subtype.val_injective⟩ : X↪E) (samplingSpliceLists B)))
  have hNormal : T=some L := by
    unfold T A
    rw [sampling_exec_fractional_decompose_cached_charged_result]
    exact hCached
  let Pos := L.filter (fun p=>0<p.1)
  have hPos : Pos.length+1≤samplingOrdinarySizeBudget E n+1 := by
    apply Nat.add_le_add_right
    exact (List.length_filter_le _ _).trans hLen
  have hComp :=
    sampling_exec_compress_cached_gaussian_charge ((Finset.univ : Finset E).sort (·≤·)) (Pos.length+1) Pos
  have hSort : ((Finset.univ : Finset E).sort (·≤·)).length=Fintype.card E := by simp
  rw [hSort] at hComp
  change (match T with
    | none => (none,A.2)
    | some L =>
      let pos : List (SamplingAtom E) := L.filter (fun p=>0<p.1)
      let R := samplingExecCompressCachedCharged ((Finset.univ : Finset E).sort (·≤·)) (pos.length+1) pos
      (R.1,A.2+R.2)).2≤_
  rw [hNormal]
  change A.2+(samplingExecCompressCachedCharged ((Finset.univ : Finset E).sort (·≤·))
    (Pos.length+1) Pos).2≤_
  exact Nat.add_le_add hCharge (hComp.trans (Nat.mul_le_mul_right _ hPos))

#print axioms sampling_exec_ordinary_gaussian_charged_result
#print axioms sampling_exec_ordinary_gaussian_charge_bound
end FKS
