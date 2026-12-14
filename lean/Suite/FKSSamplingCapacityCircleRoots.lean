import Suite.FKSSamplingCapacitySingletonSweep

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 5500000
set_option linter.unusedSectionVars false
variable {E V : Type} [DecidableEq E] [DecidableEq V]

/-- The actual input and output states at each step of singleton
restoration, in order, including the final state. -/
def capGridSingletonRoots (ed : E→Finset V) (cap : V→ℕ) (labels : V→List E) (w : E→ℕ) :
    List V→List (ℕ×Finset E)→List (List (ℕ×Finset E))
  | [],L=>[L]
  | v::vs,L=>L::capGridSingletonRoots ed cap labels w vs (capGridSingletonVertex ed cap v (labels v) w L)

theorem cap_grid_singleton_roots_preserve_grid (ed : E→Finset V) (cap : V→ℕ)
    (labels : V→List E) (w : E→ℕ) (K : V→ℕ) (verts : List V) (hNd : verts.Nodup)
    (hLabel : ∀ v e,e∈labels v→ed e={v}) (hList : ∀ v,(labels v).Nodup)
    (L : List (ℕ×Finset E))
    (hD : 0<capGridTicketMass L)
    (hw : ∀ e,w e≤capGridTicketMass L)
    (hCap : ∀ a∈L,CapacityMatching ed cap a.2)
    (hAbsent : ∀ a∈L,∀ v∈verts,∀ e∈labels v,e∉a.2)
    (hLow : ∀ a∈L,∀ v∈verts,K v≤capGridFree ed cap v a.2)
    (hLoad : ∀ v∈verts, (labels v |>.map w).sum≤K v*capGridTicketMass L+
      ((L.filter (fun a=>decide (K v+1≤capGridFree ed cap v a.2))).map Prod.fst).sum) :
    ∀ Q∈capGridSingletonRoots ed cap labels w verts L,
      capGridTicketMass Q=capGridTicketMass L ∧
      Q.length≤L.length+(verts.map (fun v=>(labels v).length)).sum := by
  classical
  induction verts generalizing L with
  | nil =>
    intro Q hQ
    have H : Q=L := by simpa [capGridSingletonRoots] using hQ
    subst Q
    simp
  | cons v vs ih =>
    have hVS := List.nodup_cons.mp hNd
    let M := capGridSingletonVertex ed cap v (labels v) w L
    obtain ⟨hMlen,hMmass,hMcap,hMevent,hMnew,hMdesc⟩ :=
      cap_grid_singleton_vertex_correct ed cap v (labels v) (hList v) (hLabel v) w L
        (K v) hD (fun e _=>hw e) hCap
        (fun a ha=>hAbsent a ha v List.mem_cons_self)
        (fun a ha=>hLow a ha v List.mem_cons_self) (hLoad v List.mem_cons_self)
    have diff (u : V) (hu : u∈vs) : u≠v := by
      intro H
      exact hVS.1 (H ▸ hu)
    have diffLabel (u : V) (hu : u≠v) (e : E) (he : e∈labels u) : e∉labels v := by
      intro hh
      exact hu (Finset.singleton_inj.mp ((hLabel u e he).symm.trans (hLabel v e hh)))
    have hInv (u : V) (hu : u≠v) (T U : Finset E) (hU : ∀ e∈U,e∈labels v) :
        capGridFree ed cap u (T∪U)=capGridFree ed cap u T := by
      unfold capGridFree
      rw [cap_grid_ignore_disjoint_singletons ed u v hu T U (fun e he=>hLabel v e (hU e he))]
    have hAbsentM (a : ℕ×Finset E) (ha : a∈M) (u : V) (hu : u∈vs) (e : E)
        (he : e∈labels u) : e∉a.2 := by
      obtain ⟨b,hb,U,hU,h⟩ := hMdesc a ha
      rw [h,Finset.mem_union]
      exact not_or.mpr ⟨hAbsent b hb u (List.mem_cons_of_mem _ hu) e he,
        fun hm=>diffLabel u (diff u hu) e he (hU e hm)⟩
    have hLowM (a : ℕ×Finset E) (ha : a∈M) (u : V) (hu : u∈vs) :
        K u≤capGridFree ed cap u a.2 := by
      obtain ⟨b,hb,U,hU,h⟩ := hMdesc a ha
      rw [h,hInv u (diff u hu) _ _ hU]
      exact hLow b hb u (List.mem_cons_of_mem _ hu)
    have hLoadM (u : V) (hu : u∈vs) : (labels u |>.map w).sum≤K u*capGridTicketMass M+
        ((M.filter (fun a=>decide (K u+1≤capGridFree ed cap u a.2))).map Prod.fst).sum := by
      let f := fun T=>decide (K u+1≤capGridFree ed cap u T)
      have H := hMevent f (fun T U hU=>by simp only [f,hInv u (diff u hu) T U hU])
      rw [cap_grid_ticket_event_filter,cap_grid_ticket_event_filter] at H
      have HE : ((M.filter (fun a=>f a.2)).map Prod.fst).sum=
          ((L.filter (fun a=>f a.2)).map Prod.fst).sum := by exact_mod_cast H
      change _≤K u*capGridTicketMass M+((M.filter (fun a=>f a.2)).map Prod.fst).sum
      rw [hMmass,HE]
      exact hLoad u (List.mem_cons_of_mem _ hu)
    intro Q hQ
    simp only [capGridSingletonRoots,List.mem_cons] at hQ
    rcases hQ with rfl|hQ
    · exact ⟨rfl,Nat.le_add_right _ _⟩
    · obtain ⟨hR,hLen⟩ := ih hVS.2 M (hMmass.symm ▸ hD)
        (fun e=>hMmass.symm ▸ hw e) (fun a ha=>(hMcap a ha).2.2) hAbsentM hLowM hLoadM Q hQ
      refine ⟨hR.trans hMmass,?_⟩
      change M.length≤L.length+(labels v).length at hMlen
      simp only [List.map_cons,List.sum_cons]
      omega

#print axioms cap_grid_singleton_roots_preserve_grid
end FKS
