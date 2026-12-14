import Suite.FKSSamplingPlaneListLift
import Suite.FKSSamplingRationalFaceDecomposition

namespace FKS
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3600000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def samplingScaleList (r : ℚ) (L : List (SamplingAtom E)) : List (SamplingAtom E) :=
  L.map (fun a => (r*a.1,a.2))

def samplingSpliceLists (Ls : List (ℚ×List (SamplingAtom E))) : List (SamplingAtom E) :=
  Ls.flatMap (fun a=>samplingScaleList a.1 a.2)

theorem sampling_splice_length (Ls : List (ℚ×List (SamplingAtom E))) (K : ℕ)
    (h : ∀ a∈Ls,a.2.length≤K) :
    (samplingSpliceLists Ls).length≤Ls.length*K := by
  induction Ls with
  | nil => simp [samplingSpliceLists]
  | cons a Ls ih =>
    have H := ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
    simp only [samplingSpliceLists,List.flatMap_cons,List.length_append,samplingScaleList,List.length_map,
      List.length_cons,Nat.succ_mul] at H ⊢
    have HA := h a List.mem_cons_self
    omega

private theorem sampling_mass_append (L R : List (SamplingAtom E)) :
    total (L++R)=total L+total R := by
  induction L with
  | nil => simp [total]
  | cons a L ih => simp [total,ih,add_assoc]

private theorem sampling_marginal_append (e : E) (L R : List (SamplingAtom E)) :
    LeanSuite.SamplingThinning.marginal e (L++R)=LeanSuite.SamplingThinning.marginal e L+LeanSuite.SamplingThinning.marginal e R := by
  induction L with
  | nil => simp [LeanSuite.SamplingThinning.marginal]
  | cons a L ih => simp [LeanSuite.SamplingThinning.marginal,ih,add_assoc]

theorem sampling_splice_total (Ls : List (ℚ×List (SamplingAtom E)))
    (h : ∀ a∈Ls,total a.2=1) :
    total (samplingSpliceLists Ls)=(Ls.map Prod.fst).sum := by
  induction Ls with
  | nil => rfl
  | cons a Ls ih =>
    have H := ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
    change total (samplingScaleList a.1 a.2++samplingSpliceLists Ls)=_
    rw [sampling_mass_append,H]
    unfold samplingScaleList
    rw [total_scaled,h a List.mem_cons_self,mul_one]
    rfl

theorem sampling_splice_marginal (Ls : List (ℚ×List (SamplingAtom E))) (e : E) :
    LeanSuite.SamplingThinning.marginal e (samplingSpliceLists Ls)=(Ls.map fun a=>a.1*LeanSuite.SamplingThinning.marginal e a.2).sum := by
  induction Ls with
  | nil => rfl
  | cons a Ls ih =>
    change LeanSuite.SamplingThinning.marginal e (samplingScaleList a.1 a.2++samplingSpliceLists Ls)=_
    rw [sampling_marginal_append,ih]
    unfold samplingScaleList
    rw [marginal_scaled]
    rfl

theorem sampling_splice_probability (ed : E→Finset V)
    (Ls : List (ℚ×List (SamplingAtom E))) (hLs : ∀ a∈Ls,0≤a.1 ∧ SamplingListProbability ed a.2)
    (hTotal : (Ls.map Prod.fst).sum=1) :
    SamplingListProbability ed (samplingSpliceLists Ls) := by
  refine ⟨?_,(sampling_splice_total Ls (fun a ha=>(hLs a ha).2.2)).trans hTotal⟩
  intro p hp
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hs,hl⟩ := hLs a ha
  exact ⟨mul_nonneg hs (hl.1 q hq).1,(hl.1 q hq).2⟩

theorem sampling_grid_mul (D C : ℕ) (a b : ℚ) (ha : denominatorGrid D a)
    (hb : denominatorGrid C b) : denominatorGrid (D*C) (a*b) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  refine ⟨p*q,?_⟩
  push_cast
  calc
    _ = (a*(D:ℚ))*(b*(C:ℚ)) := by ring
    _ = _ := by rw [hp,hq]

theorem sampling_splice_grid (Ls : List (ℚ×List (SamplingAtom E))) (D C : ℕ)
    (h : ∀ a∈Ls,denominatorGrid D a.1 ∧ ∀ p∈a.2,denominatorGrid C p.1) :
    ∀ p∈samplingSpliceLists Ls,denominatorGrid (D*C) p.1 := by
  intro p hp
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  exact sampling_grid_mul D C a.1 q.1 (h a ha).1 ((h a ha).2 q hq)

#print axioms sampling_splice_probability
#print axioms sampling_splice_grid
end FKS
