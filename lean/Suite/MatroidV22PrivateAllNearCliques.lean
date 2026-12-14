import Suite.MatroidV22PrivateNearRainbow
import Suite.MatroidV22PrivateHeavyFeasible

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E C G : Type} [Fintype E] [Fintype C] [Fintype G] [DecidableEq E] [DecidableEq C] [DecidableEq G]

/-- Private slots §3 on arbitrary finite loopless input matroids:
construct the actual simplification by quotienting parallel classes,
and use original feasibility to obtain all heavy-slot constraints. -/
theorem private_all_near_cliques_literal
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (A : G → Finset E) (hDis : Set.PairwiseDisjoint (Set.univ : Set G) A)
    (x : E → ℝ) (hx : ∀ e,0≤x e) (hFeas : ∀ c S,rankLoad x S≤r c S)
    (hMeet : ∀ g a,a∈A g → ∀ b,b∈A g → a≠b → ∃ c,r c {a,b}≤1)
    (d : ℝ) (hd : 1≤d) (hC : (Fintype.card C:ℝ)=d+1)
    (η : G → ℝ) (hη : ∀ g,0≤η g ∧ η g≤1/100)
    (hW : ∀ g,rankLoad x (A g)=d-η g) :
    ∃ L : G → Finset E,
      (∀ g,L g⊆A g ∧
        rankLoad x (A g)-4*((d+1)/d)*(rankLoad x (A g)*η g+1)-12300≤rankLoad x (L g)) ∧
      ∀ choice : Finset E, (∀ e∈choice,∃ g,e∈L g) →
        (∀ g,(choice∩L g).card≤1) → ∀ c,r c choice=choice.card := by
  classical
  by_cases hG : Nonempty G
  · letI : Nonempty G := hG
    have hGnon (g : G) : (A g).Nonempty := by
      by_contra h
      have hEmpty := Finset.not_nonempty_iff_eq_empty.mp h
      have hVol := hW g
      rw [hEmpty] at hVol
      simp [rankLoad] at hVol
      linarith only [hVol,hd,(hη g).2]
    choose f hf using hGnon
    let e₀ : E := f (Classical.choice hG)
    let V := Sigma (OriginalParallelSlot r hr)
    letI : Fintype V := Fintype.ofFinite V
    let color (v : V) := v.1
    let slot (c : C) (e : E) : V := ⟨c,originalParallelSlot r hr c e⟩
    let ed (e : E) := (Finset.univ : Finset C).image (fun c => slot c e)
    have hSlot (c : C) (e : E) : slot c e∈ed e := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hEd (v : V) (e : E) : v∈ed e ↔ slot (color v) e=v := by
      constructor
      · intro h
        obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
        rfl
      · intro h
        rw [← h]
        exact hSlot _ _
    have hColor' (a : E) : Set.InjOn color (↑(ed a) : Set V) := by
      intro v hv w hw he
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hw
      change c=b at he
      rw [he]
    have hEdCard (a : E) : ((ed a).card:ℝ)=d+1 := by
      have hInj : Function.Injective (fun c => slot c a) := fun _ _ he => congrArg color he
      rw [show (ed a).card=Fintype.card C by
        unfold ed; rw [Finset.card_image_of_injective _ hInj,Finset.card_univ],hC]
    have hMeet' (g : G) (a : E) (ha : a∈A g) (b : E) (hb : b∈A g) :
        (ed a∩ed b).Nonempty := by
      by_cases he : a=b
      · subst b
        have hP : 0<(ed a).card := by
          have hh : 0<((ed a).card:ℝ) := by rw [hEdCard]; linarith
          exact_mod_cast hh
        simpa using Finset.card_pos.mp hP
      · obtain ⟨c,hc⟩ := hMeet g a ha b hb he
        have hSlotEq := (original_parallel_slot_eq_iff r hr c a b).mpr hc
        have hh : slot c a=slot c b := by unfold slot; rw [hSlotEq]
        exact ⟨slot c a,Finset.mem_inter.mpr ⟨hSlot c a,hh.symm ▸ hSlot c b⟩⟩
    have hChoose (c : C) (v : OriginalParallelSlot r hr c) :
        ∃ e,originalParallelSlot r hr c e=v := original_parallel_slot_surjective r hr c v
    let select (c : C) (v : OriginalParallelSlot r hr c) := Classical.choose (hChoose c v)
    have hSel (c : C) (v : OriginalParallelSlot r hr c) : originalParallelSlot r hr c (select c v)=v :=
      Classical.choose_spec (hChoose c v)
    let rep (c : C) (v : V) : E := if h : v.1=c then select c (h ▸ v.2) else e₀
    let rc (c : C) (S : Finset V) := r c (S.image (rep c))
    have hRc : FiniteRankAxioms rc := by
      constructor
      · intro c; exact (sparse_parallel_copy_rank_axioms r hr (rep c)).zero c
      · intro c; exact (sparse_parallel_copy_rank_axioms r hr (rep c)).cardLe c
      · intro c; exact (sparse_parallel_copy_rank_axioms r hr (rep c)).singleton c
      · intro c; exact (sparse_parallel_copy_rank_axioms r hr (rep c)).mono c
      · intro c; exact (sparse_parallel_copy_rank_axioms r hr (rep c)).submod c
    have hPull (c : C) (S : Finset E) : r c S=rc c (S.image (slot c)) := by
      unfold rc
      rw [Finset.image_image]
      have h := original_slot_representatives_preserve_rank r hr c (select c) (hSel c) S
      simpa [Function.comp_def,rep,slot] using h
    let rr (u : Unit × C) := rc u.2
    have hRR : FiniteRankAxioms rr :=
      ⟨fun j => hRc.zero j.2,fun j => hRc.cardLe j.2,fun j => hRc.singleton j.2,
        fun j _ _ h => hRc.mono j.2 h,fun j => hRc.submod j.2⟩
    let rt := sparseDirectRank (fun (_ : Unit) => color) rr ()
    have hRt := sparse_direct_rank_axioms (fun (_ : Unit) => color) rr hRR
    obtain ⟨owner,y,hOwn,hy₀,hyOwn,hp,hy⟩ := private_heavy_owner_feasible A hDis ed slot color hEd x hx
      r rc hRc hPull hFeas
    exact private_near_cliques_retain_all_rainbows A ed x hx f hf color (fun _ a _ => hColor' a)
      (fun g v => ⟨slot (color v) (f g),hSlot _ _,rfl⟩)
      hMeet' d (by linarith) η hη (fun _ a _ => hEdCard a) hW _ (fun _ _ => rfl) hp
      owner hOwn y hy₀ hyOwn slot hSlot (fun _ _ => rfl)
      r rc rt hPull hRc (hRt.zero ()) (hRt.cardLe ()) (hRt.mono ()) (hRt.submod ())
      (fun _ => rfl) hy
  · have hFalse (g : G) : False := hG ⟨g⟩
    refine ⟨fun g => (hFalse g).elim,fun g => (hFalse g).elim,?_⟩
    intro choice hChoice hR c
    have hEmpty : choice=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun ⟨a,ha⟩ => by
      obtain ⟨g,_⟩ := hChoice a ha
      exact hFalse g)
    rw [hEmpty,hr.zero,Finset.card_empty]

#print axioms private_all_near_cliques_literal
end
end MatroidBounds
