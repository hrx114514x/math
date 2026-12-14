import Suite.FKSSamplingFillFree
import Mathlib.Data.Finset.Sort

namespace LeanSuite.SamplingThinning
open scoped BigOperators
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
section
variable {E : Type*} [LinearOrder E]

theorem fillDemand_of_distinct (S : List E) (hs : S.Nodup) (d : E→ℚ) (e : E) :
    fillDemand e (S.map (fun f=>(f,d f)))=if e∈S then d e else 0 := by
  induction S with
  | nil => simp [fillDemand]
  | cons f S ih =>
    obtain ⟨hF,hT⟩ := List.nodup_cons.mp hs
    simp only [List.map_cons,fillDemand,ih hT,List.mem_cons]
    by_cases H : e=f
    · subst e
      simp [hF]
    · simp [H]

def fillPlaneRemainder (S : Finset E) (y : E→ℚ) (base free : List (Atom E)) : List (Atom E) :=
  let req := (S.sort (·≤·)).map (fun f=>(f,y f-marginal f base))
  base++fillFree req free

/-- Executable last phase of ordinary plane restoration: partial
offers have already been assigned to a valid available line, the
rest are genuinely free. Sorted rational prefix splitting meets
the remaining plane demands exactly and preserves the outside. -/
theorem fillPlaneRemainder_exact (valid : Finset E→Prop) (S : Finset E)
    (y : E→ℚ) (base free : List (Atom E))
    (hBase : admissible valid base)
    (hFree : admissible (fun a=>valid a ∧ ∀ e∈S,e∉a ∧ valid (insert e a)) free)
    (hBelow : ∀ e∈S,marginal e base≤y e)
    (hCap : (∑ e∈S,(y e-marginal e base))≤total free) :
    let L := fillPlaneRemainder S y base free
    admissible valid L ∧ total L=total base+total free ∧
      L.length≤base.length+free.length+S.card ∧
      (∀ e∈S,marginal e L=y e) ∧
      ∀ e∉S,marginal e L=marginal e base+marginal e free := by
  intro L
  let d (e : E) := y e-marginal e base
  let req := (S.sort (·≤·)).map (fun f=>(f,d f))
  have hD (e : E) : fillDemand e req=if e∈S then d e else 0 := by
    simpa only [req,Finset.mem_sort] using fillDemand_of_distinct _ (Finset.sort_nodup (·≤·) S) d e
  have hR : ∀ r∈req,0≤r.2 := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    exact sub_nonneg.mpr (hBelow e ((Finset.mem_sort (·≤·)).mp he))
  have hF : admissible (fillAdmissible valid req) free := by
    intro p hp
    have hP := hFree p hp
    refine ⟨hP.1,hP.2.1,?_⟩
    intro q hq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
    exact hP.2.2 e ((Finset.mem_sort (·≤·)).mp he)
  have hC : (req.map Prod.snd).sum≤total free := by
    unfold req
    simp only [List.map_map,Function.comp_def]
    have H : ((S.sort (·≤·)).map d).sum=∑ e∈S,d e := by
      have H := congrArg (fun t : Multiset E=>(t.map d).sum) (Finset.sort_eq (·≤·) S)
      change ((S.sort (·≤·)).map d).sum=(S.val.map d).sum
      simpa only [Multiset.map_coe,Multiset.sum_coe] using H
    rw [H]
    exact hCap
  obtain ⟨hV,hT,hM,hLen⟩ := fillFree_exact valid req free hF hR hC
  have hReq : req.length=S.card := by simp [req]
  have hFreeZero (e : E) (he : e∈S) : marginal e free=0 := by
    have H : ∀ p∈free,e∉p.2 := fun p hp=>((hFree p hp).2.2 e he).1
    clear hBelow hCap hF hR hC hV hT hM hLen hFree
    induction free with
    | nil => rfl
    | cons a T ih =>
      have HA := H a List.mem_cons_self
      have HT (p : Atom E) (hp : p∈T) := H p (List.mem_cons_of_mem _ hp)
      simp only [marginal,if_neg HA,zero_add]
      exact ih HT
  change admissible valid (base++fillFree req free) ∧
    total (base++fillFree req free)=total base+total free ∧
    (base++fillFree req free).length≤base.length+free.length+S.card ∧
    (∀ e∈S,marginal e (base++fillFree req free)=y e) ∧ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    exact (List.mem_append.mp hp).elim (hBase p) (hV p)
  · rw [total_concat,hT]
  · rw [List.length_append,← hReq]
    omega
  · intro e he
    rw [marginal_concat,hM,hD,if_pos he,hFreeZero e he]
    unfold d
    ring
  · intro e he
    change marginal e (base++fillFree req free)=_
    rw [marginal_concat,hM,hD,if_neg he,add_zero]

theorem fillPlaneRemainder_grid (S : Finset E) (y : E→ℚ) (base free : List (Atom E)) (D : ℕ)
    (hy : ∀ e∈S,denominatorGrid D (y e)) (hBase : ∀ a∈base,denominatorGrid D a.1)
    (hFree : ∀ a∈free,denominatorGrid D a.1) :
    ∀ a∈fillPlaneRemainder S y base free,denominatorGrid D a.1 := by
  intro p hp
  rcases List.mem_append.mp hp with H|H
  · exact hBase p H
  · apply fillFree_grid D _ free _ hFree p H
    intro r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact denominatorGrid_sub (hy e ((Finset.mem_sort (·≤·)).mp he)) (denominatorGrid_marginal D e base hBase)
end

#print axioms fillPlaneRemainder_exact
#print axioms fillPlaneRemainder_grid
end LeanSuite.SamplingThinning
