import Suite.FKSSamplingOrdinaryFullCharge
namespace FKS
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]
def capSamplingOrdinaryUncompressedCharged (ed : E→Finset V) (q : E→ℚ) (n : ℕ)
    (verts : List V) : Option (List (SamplingAtom E))×(ℕ×ℕ) :=
  let X := {e : E // 2≤(ed e).card}
  let ed' (e : X) := ed e.val
  let q' (e : X) := q e.val
  let f : X ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let cols := samplingOrdinaryBigCols ed
  let m := Fintype.card E
  let A := samplingExecFractionalDecomposeCachedCharged ed' cols verts q'
  let charge := A.2+samplingDecomposeExtraEnvelope cols.length (cols.length+verts.length)
  match A.1 with
  | none => (none,(charge,0))
  | some L =>
    let B := samplingExecSpliceListsCharged ed' n L
    match B.1 with
    | none => (none,(charge+B.2.ratOps,B.2.queries))
    | some Ls =>
      let base := samplingLiftList f (samplingSpliceLists Ls)
      let R := samplingOrdinarySingletonOrder ed
      let T := samplingRestoreSingletonsCharged ed q R base
      (some T.1,(charge+B.2.ratOps+base.length+T.2,
        B.2.queries+R.length*m*(T.1.length+1)))

theorem cap_sampling_ordinary_uncompressed_charged_result (ed : E→Finset V) (q : E→ℚ) (n : ℕ)
    (verts : List V) :
    (capSamplingOrdinaryUncompressedCharged ed q n verts).1=samplingExecOrdinary ed q n verts := by
  have hEq := sampling_exec_fractional_decompose_cached_eq
    (fun e : {e : E // 2≤(ed e).card}=>ed e.val) (samplingOrdinaryBigCols ed)
    (by intro e; simp [samplingOrdinaryBigCols]) verts (fun e=>q e.val)
  simp only [capSamplingOrdinaryUncompressedCharged,samplingExecOrdinary,
    sampling_exec_fractional_decompose_cached_charged_result,hEq]
  split
  · rename_i hA
    simp [hA,Bind.bind,Option.bind]
  · rename_i a hA
    simp only [hA,Bind.bind,Option.bind]
    split
    · rename_i hB
      rw [sampling_exec_splice_lists_charged_result] at hB
      simp [hB]
    · rename_i b hB
      rw [sampling_exec_splice_lists_charged_result] at hB
      simp only [hB,sampling_restore_singletons_charged_result]
      rfl

set_option maxHeartbeats 5500000 in
theorem cap_sampling_ordinary_uncompressed_charged_budget (ed : E→Finset V) (q : E→ℚ) (n : ℕ)
    (hn : 2≤n) (verts : List V) (hVerts : ∀ v,v∈verts)
    (hE : Fintype.card E≤n) (hr : ∀ e,1≤(ed e).card∧(ed e).card≤n)
    (hq : Feasible ed (fun e=>(q e:ℝ))) :
    let m := Fintype.card E
    let k := Fintype.card {e : E // 2≤(ed e).card}
    let S := samplingOrdinarySizeBudget E n
    let T := capSamplingOrdinaryUncompressedCharged ed q n verts
    T.2.1 ≤
      (k+1)*((k+1)*(k*samplingGaussianLevelBudget (k+verts.length) k k))+
      samplingDecomposeExtraEnvelope k (k+verts.length)+(k+1)*samplingBasicRatEnvelope n+
      S+m*(2*S+1) ∧
    T.2.2 ≤ (k+1)*samplingBasicQueryEnvelope n (Fintype.card V+n)+
      m*m*(S+1) := by
  classical
  intro m k S T
  let X := {e : E // 2≤(ed e).card}
  let ed' (e : X) := ed e.val
  let q' (e : X) := q e.val
  let f : X ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let cols := samplingOrdinaryBigCols ed
  let A := samplingExecFractionalDecomposeCachedCharged ed' cols verts q'
  let R := samplingOrdinarySingletonOrder ed
  have hCols (e : X) : e∈cols := by simp [cols,samplingOrdinaryBigCols]
  have hNd : cols.Nodup := Finset.sort_nodup _ _
  have hColLen : cols.length=k := by simp [cols,samplingOrdinaryBigCols,k]
  have hR : R.Nodup := Finset.sort_nodup _ _
  have hRank (e : E) : e∈R ↔ (ed e).card=1 := by simp [R,samplingOrdinarySingletonOrder]
  have hRLen : R.length≤m := by
    unfold R samplingOrdinarySingletonOrder
    rw [Finset.length_sort]
    exact Finset.card_le_univ _
  have HM : k≤m := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hSub : Feasible ed' (fun e=>(q' e:ℝ)) :=
    feasible_subtype ed (fun e=>(q e:ℝ)) hq (fun e=>2≤(ed e).card)
  have hr' (e : X) : 2≤(ed' e).card ∧ (ed' e).card≤n := ⟨e.property,(hr e.val).2⟩
  obtain ⟨Atoms,Ls,C,K,HA,HB,hAtoms,_,_,_,_,_,hLaw,hSize,hMarg,hGrid⟩ :=
    sampling_exec_arbitrary_big_correct n hn ed' q' cols verts hCols hNd hVerts (HM.trans hE)
      hr' hSub
  obtain ⟨Atoms',HAtoms',HAtomBasic,_,_,_⟩ := sampling_exec_fractional_decompose_correct ed' cols
    verts hCols hNd hVerts q' (fun e=>Finset.card_pos.mp ((by decide : 0<2).trans_le (hr' e).1)) hSub
  rw [HA,Option.some.injEq] at HAtoms'
  subst Atoms'
  let B := samplingExecSpliceListsCharged ed' n Atoms
  have HB' : B.1=some Ls := (sampling_exec_splice_lists_charged_result _ _ _).trans HB
  have HA' : A.1=some Atoms :=
    (sampling_exec_fractional_decompose_cached_charged_result _ _ _ _).trans
      ((sampling_exec_fractional_decompose_cached_eq _ _ hCols _ _).trans HA)
  have HSp := sampling_exec_splice_lists_charged_budget ed' n hn Atoms (HM.trans hE)
    hr' (fun a ha=>(HAtomBasic a ha).2)
  have hB1 : B.2.ratOps≤(k+1)*samplingBasicRatEnvelope n :=
    HSp.1.trans (Nat.mul_le_mul_right _ hAtoms)
  have hB2 : B.2.queries≤(k+1)*samplingBasicQueryEnvelope n (Fintype.card V+n) :=
    HSp.2.trans (Nat.mul_le_mul_right _ hAtoms)
  let base := samplingLiftList f (samplingSpliceLists Ls)
  obtain ⟨hBase,hBaseSize,hBaseMarg,hBaseZero⟩ :=
    sampling_support_list_lift ed (fun e=>2≤(ed e).card) (samplingSpliceLists Ls) hLaw
  have hBelow (e : E) : listSampleMarginal e base≤q e := by
    have hq0 : (0:ℚ)≤q e := by
      have H : (0:ℝ)≤(q e:ℝ) := hq.1 e
      exact_mod_cast H
    by_cases HE : 2≤(ed e).card
    · have H : listSampleMarginal e base=rationalDiscount (ed e).card*q e :=
        (hBaseMarg ⟨e,HE⟩).trans (hMarg ⟨e,HE⟩)
      rw [H]
      have hDisc : rationalDiscount (ed e).card≤1 := by
        have HH := (sampling_discount_le (by decide) (show 0<(ed e).card by omega)).trans
          (by norm_num [discount,rankFactor] : discount 1≤1)
        rw [← rationalDiscount_cast] at HH
        exact_mod_cast HH
      exact mul_le_of_le_one_left hq0 hDisc
    · rw [hBaseZero e HE]
      exact hq0
  have hZero (e : E) (he : e∈R) : listSampleMarginal e base=0 := by
    have H := (hRank e).mp he
    exact hBaseZero e (by omega)
  have HS : base.length+R.length≤S := by
    apply Nat.add_le_add (hBaseSize.le.trans _) hRLen
    exact hSize.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right HM 1))
  let U := samplingRestoreSingletonsCharged ed q R base
  have hU := sampling_restore_singletons_charged_budget ed q R base S HS hq hR
    (fun e he=>(hRank e).mp he) hBase hBelow hZero
  have hUS : U.1.length≤S := by
    rw [show U.1=samplingRestoreSingletons ed q R base from
      sampling_restore_singletons_charged_result _ _ _ _]
    exact (sampling_restore_singletons_correct ed q hq R hR (fun e he=>(hRank e).mp he)
      base hBase hBelow hZero).2.1.trans HS
  have hF := sampling_exec_fractional_decompose_cached_gaussian_charge ed' cols verts q'
  rw [hColLen] at hF
  unfold T capSamplingOrdinaryUncompressedCharged
  change ((match A.1 with
      | none => _
      | some As =>
        let D := samplingExecSpliceListsCharged ed' n As
        match D.1 with
        | none => _
        | some _ => _) : Option (List (SamplingAtom E))×(ℕ×ℕ)).2.1≤_ ∧
    ((match A.1 with
      | none => _
      | some As =>
        let D := samplingExecSpliceListsCharged ed' n As
        match D.1 with
        | none => _
        | some _ => _) : Option (List (SamplingAtom E))×(ℕ×ℕ)).2.2≤_
  rw [HA']
  change ((match B.1 with | none => _ | some _ => _) :
    Option (List (SamplingAtom E))×(ℕ×ℕ)).2.1≤_ ∧
    ((match B.1 with | none => _ | some _ => _) :
    Option (List (SamplingAtom E))×(ℕ×ℕ)).2.2≤_
  rw [HB']
  change A.2+samplingDecomposeExtraEnvelope cols.length (cols.length+verts.length)+B.2.ratOps+
      base.length+U.2≤_ ∧
    B.2.queries+R.length*m*(U.1.length+1)≤_
  rw [hColLen]
  have hF' : A.2≤(k+1)*((k+1)*(k*samplingGaussianLevelBudget (k+verts.length) k k)) := hF
  have hSL : base.length≤S := by omega
  have hU' : U.2≤m*(2*S+1) := hU.trans (Nat.mul_le_mul_right _ hRLen)
  constructor
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_right hF' _) hB1) hSL) hU'
  · apply Nat.add_le_add hB2
    gcongr
#print axioms cap_sampling_ordinary_uncompressed_charged_result
#print axioms cap_sampling_ordinary_uncompressed_charged_budget
end FKS
