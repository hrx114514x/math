import Suite.FKSSamplingCapacityMixed

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 5500000
set_option linter.unusedSectionVars false
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

def capGridMixedLoad (ed : E→Finset V) (x : E→ℕ) (v : V) : ℕ :=
  capGridVertexMass (ed ∘ capGridBigOrigin ed x) (x ∘ capGridBigOrigin ed x) v

def capGridRunMixedBase (ed : E→Finset V) (D : ℕ) (hD : 0<D) (x : E→ℕ) (hx : ∀ e,x e≤D) :
    Option (List (SamplingAtom E)) :=
  let b := capGridBigOrigin ed x
  (capGridRunNonSingleton (ed ∘ b) (fun e=>(cap_grid_big_rank_pos ed x e).1) D hD
    (x ∘ b) (fun e=>⟨(cap_grid_big_rank_pos ed x e).2,hx (b e)⟩)).map (capacityProjectedList b)

theorem cap_grid_run_mixed_base_correct
    (ed : E→Finset V) (D : ℕ) (hD : 0<D) (x : E→ℕ) (hx : ∀ e,x e≤D)
    (cap : V→ℕ) (hcap : ∀ v, (∑ e∈incidentEdges ed v,x e)≤cap v*D) :
    let cnt (v : V) := capGridSlotCount D (capGridMixedLoad ed x v)
    let n := capGridSize V (capGridBigLabels ed x).length
    ∃ L S, capGridRunMixedBase ed D hD x hx=some L ∧
      admissible (CapacityMatching ed cnt) L ∧ (∀ v,cnt v≤cap v) ∧
      (∀ a∈L,∀ e∈a.2,e∈capGridBigSet ed x) ∧
      samplingListMass L=1 ∧ 0<S ∧ (∀ a∈L,denominatorGrid S a.1) ∧
      (∀ v (hv : cnt v≠0), capGridListEvent L (fun T=>cnt v≤projectedDegree ed T v)≤
        (capGridSlotLimit D (capGridMixedLoad ed x v) 0:ℚ)/(D:ℚ)) ∧
      L.length≤(n+1)*(1+samplingExplicitFuel n+n+n^2)+n ∧
      ∀ e, LeanSuite.SamplingThinning.marginal e L=
        if e∈capGridBigSet ed x then rationalDiscount (ed e).card*((x e:ℚ)/(D:ℚ)) else 0 := by
  classical
  let b := capGridBigOrigin ed x
  have hi := cap_grid_big_origin_injective ed x
  let cnt := fun v=>capGridSlotCount D (capGridMixedLoad ed x v)
  have hbv (v : V) : capGridVertexMass (ed ∘ b) (x ∘ b) v≤cap v*D :=
    (Nat.le_add_right _ _).trans ((cap_grid_mixed_load_balance ed x v).trans (hcap v))
  obtain ⟨L,S,hRun,hValid,hCnt,hMass,hS,hGrid,hBad,hLen,hMarg⟩ :=
    cap_grid_run_non_singleton_sharp (ed ∘ b) (fun e=>(cap_grid_big_rank_pos ed x e).1) D hD
      (x ∘ b) (fun e=>⟨(cap_grid_big_rank_pos ed x e).2,hx (b e)⟩) cap hbv
  refine ⟨capacityProjectedList b L,S,?_,?_,hCnt,?_,?_,hS,?_,?_,?_,?_⟩
  · simp [capGridRunMixedBase,b,hRun]
  · intro a ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    refine ⟨(hValid q hq).1,?_⟩
    intro v
    change projectedDegree ed (q.2.image b) v≤cnt v
    rw [cap_grid_big_projectedDegree]
    exact (hValid q hq).2 v
  · intro a ha e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact (capGridBigIndex ed x i).property
  · exact (capacity_projected_list_mass b L).trans hMass
  · intro a ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    exact hGrid q hq
  · intro v hv
    have H : capGridListEvent (capacityProjectedList b L) (fun T=>cnt v≤projectedDegree ed T v)=
        capGridListEvent L (fun T=>cnt v≤projectedDegree (ed ∘ b) T v) := by
      simp [capGridListEvent,capacityProjectedList,List.map_map,Function.comp_def,cap_grid_big_projectedDegree,b]
    rw [H]
    exact hBad v hv
  · simpa only [capacityProjectedList,List.length_map] using hLen
  · intro e
    by_cases he : e∈capGridBigSet ed x
    · let i := (capGridBigIndex ed x).symm ⟨e,he⟩
      have H : b i=e := congrArg Subtype.val ((capGridBigIndex ed x).apply_symm_apply ⟨e,he⟩)
      have hEquiv (T : Finset (Fin (capGridBigLabels ed x).length)) :
          e∈T.image b ↔ i∈T := by
        rw [←H]
        constructor
        · intro hh; obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hh; rwa [←hi hej]
        · exact Finset.mem_image_of_mem _
      have HH (M : List (SamplingAtom (Fin (capGridBigLabels ed x).length))) :
          LeanSuite.SamplingThinning.marginal e (capacityProjectedList b M)=
            LeanSuite.SamplingThinning.marginal i M := by
        induction M with
        | nil => rfl
        | cons a M ih =>
          simp only [capacityProjectedList,List.map_cons,LeanSuite.SamplingThinning.marginal]
          rw [show (if e∈a.2.image b then a.1 else 0)=(if i∈a.2 then a.1 else 0) by simp [hEquiv]]
          exact congrArg (fun t : ℚ=>(if i∈a.2 then a.1 else 0)+t) ih
      rw [HH L,if_pos he,hMarg i]
      change rationalDiscount (ed (b i)).card*((x (b i):ℚ)/(D:ℚ))=_
      rw [H]
    · rw [if_neg he]
      have hAbs (T : Finset (Fin (capGridBigLabels ed x).length)) : e∉T.image b := by
        intro h
        obtain ⟨i,_,h⟩ := Finset.mem_image.mp h
        exact he (h ▸ (capGridBigIndex ed x i).property)
      have HH (M : List (SamplingAtom (Fin (capGridBigLabels ed x).length))) :
          LeanSuite.SamplingThinning.marginal e (capacityProjectedList b M)=0 := by
        induction M with
        | nil => rfl
        | cons a M ih =>
          change (if e∈a.2.image b then a.1 else 0)+LeanSuite.SamplingThinning.marginal e (capacityProjectedList b M)=0
          rw [if_neg (hAbs a.2),ih,add_zero]
      exact HH L

#print axioms cap_grid_run_mixed_base_correct
end FKS
