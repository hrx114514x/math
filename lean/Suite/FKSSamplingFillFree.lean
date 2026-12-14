import Suite.FKSSamplingTakeMass
import Suite.SamplingMixtureLaw

namespace LeanSuite.SamplingThinning
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
section
variable {E : Type*} [DecidableEq E]

def insertInAtom (e : E) (p : Atom E) : Atom E := (p.1,insert e p.2)

def fillFree : List (E×ℚ)→List (Atom E)→List (Atom E)
  | [],L => L
  | (e,z)::es,L =>
      let P := takeMass z L
      P.1.map (insertInAtom e) ++ fillFree es P.2

def fillDemand (f : E) : List (E×ℚ)→ℚ
  | [] => 0
  | (e,z)::es => (if f=e then z else 0)+fillDemand f es

theorem total_concat (L M : List (Atom E)) : total (L++M)=total L+total M := by
  induction L with
  | nil => simp [total]
  | cons a L ih => simp [total,ih,add_assoc]

theorem marginal_concat (f : E) (L M : List (Atom E)) : marginal f (L++M)=marginal f L+marginal f M := by
  induction L with
  | nil => simp [marginal]
  | cons a L ih => simp [marginal,ih,add_assoc]

theorem total_insert_map (e : E) (L : List (Atom E)) : total (L.map (insertInAtom e))=total L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [total,insertInAtom,ih]

theorem marginal_insert_map (e f : E) (L : List (Atom E)) (hAbsent : ∀ a∈L,e∉a.2) :
    marginal f (L.map (insertInAtom e))=marginal f L+if f=e then total L else 0 := by
  induction L with
  | nil => simp [marginal,total]
  | cons a L ih =>
    have hA := hAbsent a List.mem_cons_self
    have ih' := ih (fun p hp=>hAbsent p (List.mem_cons_of_mem _ hp))
    by_cases h : f=e
    · subst f
      simp only [List.map_cons,marginal,insertInAtom,Finset.mem_insert, true_or,if_true,if_neg hA,
        zero_add,total,ih']
      ring
    · simp [marginal,insertInAtom,Finset.mem_insert,h,ih']

def fillAdmissible (valid : Finset E→Prop) (requests : List (E×ℚ)) (s : Finset E) : Prop :=
  valid s ∧ ∀ p∈requests,p.1∉s ∧ valid (insert p.1 s)

/-- Exact sequential restoration on free atoms. Each list request
adds at most one atom and all original marginals are preserved
apart from the prescribed new edge masses. -/
theorem fillFree_exact (valid : Finset E→Prop) (requests : List (E×ℚ)) (L : List (Atom E))
    (hL : admissible (fillAdmissible valid requests) L) (hPos : ∀ p∈requests,0≤p.2)
    (hCap : (requests.map Prod.snd).sum≤total L) :
    admissible valid (fillFree requests L) ∧
      total (fillFree requests L)=total L ∧
      (∀ f,marginal f (fillFree requests L)=marginal f L+fillDemand f requests) ∧
      (fillFree requests L).length≤L.length+requests.length := by
  induction requests generalizing L with
  | nil =>
    refine ⟨fun p hp=>⟨(hL p hp).1,(hL p hp).2.1⟩,rfl,?_,by simp [fillFree]⟩
    intro f
    simp [fillFree,fillDemand]
  | cons request es ih =>
    obtain ⟨e,z⟩ := request
    have hz := hPos (e,z) List.mem_cons_self
    have hs (p : E×ℚ) (hp : p∈es) : 0≤p.2 := hPos p (List.mem_cons_of_mem _ hp)
    have ht : z+(es.map Prod.snd).sum≤total L := hCap
    have hSum : 0≤(es.map Prod.snd).sum := List.sum_nonneg (fun b hb=>by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
      exact hs p hp)
    have hzT : z≤total L := by linarith only [hSum,ht]
    let P := takeMass z L
    obtain ⟨hP,hQ,hZ,hT,hM,hLen⟩ :=
      takeMass_exact (fillAdmissible valid ((e,z)::es)) z L hL hz hzT
    have hTail : admissible (fillAdmissible valid es) P.2 := by
      intro p hp
      refine ⟨(hQ p hp).1,(hQ p hp).2.1,?_⟩
      intro a ha
      exact (hQ p hp).2.2 a (List.mem_cons_of_mem _ ha)
    have hc : (es.map Prod.snd).sum≤total P.2 := by
      change total P.1= z at hZ
      change total P.1+total P.2=total L at hT
      linarith only [ht,hZ,hT]
    obtain ⟨hV,hVtotal,hVmar,hVlen⟩ := ih P.2 hTail hs hc
    change admissible valid (P.1.map (insertInAtom e)++fillFree es P.2) ∧
      total (P.1.map (insertInAtom e)++fillFree es P.2)=total L ∧
      (∀ f,marginal f (P.1.map (insertInAtom e)++fillFree es P.2)=
        marginal f L+((if f=e then z else 0)+fillDemand f es)) ∧
      (P.1.map (insertInAtom e)++fillFree es P.2).length≤L.length+((e,z)::es).length
    refine ⟨?_,?_,?_,?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
        exact ⟨(hP a ha).1,((hP a ha).2.2 (e,z) List.mem_cons_self).2⟩
      · exact hV p hp
    · rw [total_concat,total_insert_map,hVtotal]
      exact hT
    · intro f
      have hAbsent (a : Atom E) (ha : a∈P.1) : e∉a.2 :=
        ((hP a ha).2.2 (e,z) List.mem_cons_self).1
      rw [marginal_concat,marginal_insert_map e f P.1 hAbsent,hVmar]
      change total P.1=z at hZ
      rw [hZ]
      have H := hM f
      change marginal f P.1+marginal f P.2=marginal f L at H
      linarith only [H]
    · change P.1.length+P.2.length≤L.length+1 at hLen
      simp only [List.length_append,List.length_map,List.length_cons]
      omega

theorem fillFree_grid (D : ℕ) (requests : List (E×ℚ)) (L : List (Atom E))
    (hr : ∀ r∈requests,denominatorGrid D r.2) (hL : ∀ p∈L,denominatorGrid D p.1) :
    ∀ p∈fillFree requests L,denominatorGrid D p.1 := by
  induction requests generalizing L with
  | nil => exact hL
  | cons r es ih =>
    obtain ⟨e,z⟩ := r
    obtain ⟨hP,hQ⟩ := takeMass_grid D z L (hr (e,z) List.mem_cons_self) hL
    intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      exact hP a ha
    · exact ih _ (fun a ha=>hr a (List.mem_cons_of_mem _ ha)) hQ p hp
end

#print axioms fillFree_exact
#print axioms fillFree_grid
end LeanSuite.SamplingThinning
