import Suite.FKSSamplingExecArbitraryBig
import Suite.FKSSamplingSingletonPrefixAll

namespace FKS
open LeanSuite.SamplingThinning
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5600000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingOrdinaryBigCols (ed : E→Finset V) :
    List {e : E // 2≤(ed e).card} := (Finset.univ : Finset {e : E // 2≤(ed e).card}).sort (·≤·)

def samplingOrdinarySingletonOrder (ed : E→Finset V) : List E :=
  (Finset.univ.filter (fun e=>(ed e).card=1)).sort (·≤·)

/-- Complete ordered rational ordinary sampler: separate singleton edges,
run §7's exact executable basic decomposition, execute the recursive
ordinary program on each positive basic support, splice the actual
lists, and restore singletons by deterministic exact prefixes. -/
def samplingExecOrdinary (ed : E→Finset V) (q : E→ℚ) (n : ℕ) (verts : List V) :
    Option (List (SamplingAtom E)) :=
  let X := {e : E // 2≤(ed e).card}
  let ed' (e : X) := ed e.val
  let q' (e : X) := q e.val
  let f : X ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  do
    let A ← samplingExecFractionalDecompose ed' (samplingOrdinaryBigCols ed) verts q'
    let B ← samplingExecSpliceLists ed' n A
    return samplingRestoreSingletons ed q (samplingOrdinarySingletonOrder ed)
      (samplingLiftList f (samplingSpliceLists B))

theorem sampling_exec_ordinary_correct (ed : E→Finset V) (q : E→ℚ)
    (n : ℕ) (hn : 2≤n) (verts : List V) (hVerts : ∀ v,v∈verts)
    (hE : Fintype.card E≤n)
    (hr : ∀ e,1≤(ed e).card ∧ (ed e).card≤n)
    (hq : Feasible ed (fun e=>(q e:ℝ))) :
    let X := {e : E // 2≤(ed e).card}
    let q' (e : X) := q e.val
    let m := Fintype.card X
    let G := 2^(samplingExplicitBitCap n*samplingExplicitFuel n)*samplingAllRankDen n
    let M := (samplingBasicDenominatorBound V X).toNat
    ∃ (L : List (SamplingAtom E)) (D : ℕ),
      samplingExecOrdinary ed q n verts=some L ∧
      SamplingListProbability ed L ∧
      L.length≤(Fintype.card E+1)*(1+samplingExplicitFuel n+n+n*n)+Fintype.card E ∧
      (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
      0<D ∧ D≤samplingInputDen q*(samplingInputDen q'*M^m*(G*M^(m+1))) ∧
      ∀ a∈L,denominatorGrid D a.1 := by
  classical
  intro X q' m G M
  let cols := samplingOrdinaryBigCols ed
  let ed' (e : X) := ed e.val
  let f : X ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let R := samplingOrdinarySingletonOrder ed
  have hCols (e : X) : e∈cols := by simp [cols,samplingOrdinaryBigCols]
  have hNd : cols.Nodup := Finset.sort_nodup _ _
  have hR : R.Nodup := Finset.sort_nodup _ _
  have hRank (e : E) : e∈R ↔ (ed e).card=1 := by simp [R,samplingOrdinarySingletonOrder]
  have HM : m≤Fintype.card E := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hSub : Feasible ed' (fun e=>(q' e:ℝ)) :=
    feasible_subtype ed (fun e=>(q e:ℝ)) hq (fun e=>2≤(ed e).card)
  obtain ⟨Atoms,Ls,C,K,HA,HB,_,_,hC,hCB,hK,hKB,hLaw,hSize,hMarg,hGrid⟩ :=
    sampling_exec_arbitrary_big_correct n hn ed' q' cols verts hCols hNd hVerts (HM.trans hE)
      (fun e=>⟨e.property,(hr e.val).2⟩) hSub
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
  obtain ⟨hLaw',hLen,hMarg',hRestGrid⟩ :=
    sampling_restore_singletons_correct ed q hq R hR (fun e he=>(hRank e).mp he)
      base hBase hBelow hZero
  let H := (samplingInputDen q'*C)*(G*K)
  let D := samplingInputDen q*H
  have hH : 0<H := by
    unfold H G
    exact Nat.mul_pos (Nat.mul_pos (sampling_input_den_bit_bound q').1 hC)
      (Nat.mul_pos (Nat.mul_pos (by positivity) (sampling_all_rank_den_bound n).1) hK)
  let L := samplingRestoreSingletons ed q R base
  refine ⟨L,D,?_,hLaw',?_,?_,Nat.mul_pos (sampling_input_den_bit_bound q).1 hH,?_,?_⟩
  · change (do
      let A ← samplingExecFractionalDecompose ed' cols verts q'
      let B ← samplingExecSpliceLists ed' n A
      pure (samplingRestoreSingletons ed q R (samplingLiftList f (samplingSpliceLists B)))) = some L
    rw [HA]
    change Option.bind (samplingExecSpliceLists ed' n Atoms)
      (fun B=>some (samplingRestoreSingletons ed q R (samplingLiftList f (samplingSpliceLists B))))=some L
    rw [HB]
    rfl
  · have hRLen : R.length≤Fintype.card E := by
      unfold R samplingOrdinarySingletonOrder
      rw [Finset.length_sort]
      exact Finset.card_le_univ _
    exact hLen.trans (Nat.add_le_add
      (hBaseSize.le.trans (hSize.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right HM 1)))) hRLen)
  · intro e
    change listSampleMarginal e (samplingRestoreSingletons ed q R base)=_
    rw [hMarg']
    by_cases H₁ : (ed e).card=1
    · rw [if_pos ((hRank e).mpr H₁),H₁]
      norm_num [rationalDiscount]
    · rw [if_neg (fun he=>H₁ ((hRank e).mp he))]
      have HE : 2≤(ed e).card := by have HH := (hr e).1; omega
      exact (hBaseMarg ⟨e,HE⟩).trans (hMarg ⟨e,HE⟩)
  · unfold D H
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hCB) (Nat.mul_le_mul_left _ hKB))
  · apply hRestGrid D
    · intro e _
      exact denominatorGrid_multiple (Nat.dvd_mul_right _ _) (sampling_input_is_grid q e)
    · have HB := sampling_lift_list_grid f (samplingSpliceLists Ls) H hGrid
      exact fun a ha=>denominatorGrid_multiple (Nat.dvd_mul_left _ _) (HB a ha)

#print axioms sampling_exec_ordinary_correct
end FKS
