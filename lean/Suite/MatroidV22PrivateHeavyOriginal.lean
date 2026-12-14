import Suite.MatroidV22PrivateHeavyRainbow
import Suite.MatroidV22PrivateHeavyFeasible

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E C G : Type} [Fintype E] [Fintype C] [Fintype G] [DecidableEq E] [DecidableEq C] [DecidableEq G]
  [Nonempty E] [Nonempty G]

/-- Private Slots §2 on literal input ranks, with an explicit finite
size condition supplying the source's "sufficiently large as a
function of C". The full groups need not be cliques. -/
theorem private_heavy_families_original
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (A : G → Finset E) (hDis : Set.PairwiseDisjoint (Set.univ : Set G) A)
    (x : E → ℝ) (hx : ∀ e,0≤x e) (hFeas : ∀ c S,rankLoad x S≤r c S)
    (C₀ : ℝ) (hC : 0≤C₀)
    (hCov : ∀ g a,a∈A g → (Fintype.card C:ℝ)-C₀≤
      rankLoad x ((A g).filter (fun b => ∃ c,r c {a,b}≤1)))
    (hMass : ∀ g,rankLoad x (A g)≤Fintype.card C)
    (hHeavy : ∀ g,(Fintype.card C:ℝ)/2≤rankLoad x ((A g).filter (fun a =>
      ∀ c,1/2<rankLoad x ((A g).filter (fun b => r c {a,b}≤1)))))
    (hLarge : ((⌈12*(1+2*C₀/(Real.exp (-2*C₀)/(64*(C₀+1)))^2)⌉₊:ℕ):ℝ)≤
      Real.exp (-2*C₀)*(Fintype.card C:ℝ)/8) :
    ∃ L : G → Finset E,
      (∀ g,L g⊆(A g).filter (fun a => ∀ c,1/2<rankLoad x ((A g).filter (fun b => r c {a,b}≤1))) ∧
        Real.exp (-2*C₀)*(Fintype.card C:ℝ)/4≤rankLoad x (L g)) ∧
      ∀ choice : Finset E, (∀ e∈choice,∃ g,e∈L g) →
        (∀ g,(choice∩L g).card≤1) → ∀ c,r c choice=choice.card := by
  classical
  let e₀ : E := Classical.choice inferInstance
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
  have hEdCard (a : E) : ((ed a).card:ℝ)=(Fintype.card C:ℝ) := by
    have hInj : Function.Injective (fun c => slot c a) := fun _ _ he => congrArg color he
    rw [show (ed a).card=Fintype.card C by
      unfold ed; rw [Finset.card_image_of_injective _ hInj,Finset.card_univ]]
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
  have hParallel (c : C) (a b : E) : slot c a=slot c b ↔ r c {a,b}≤1 := by
    rw [← original_parallel_slot_eq_iff r hr c a b]
    unfold slot
    exact ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2,congrArg (Sigma.mk c)⟩
  have hContact (a b : E) : (ed a∩ed b).Nonempty ↔ ∃ c,r c {a,b}≤1 := by
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hv
      exact ⟨color v,(hParallel _ _ _).mp (((hEd v a).mp ha).trans ((hEd v b).mp hb).symm)⟩
    · rintro ⟨c,hc⟩
      exact ⟨slot c a,Finset.mem_inter.mpr ⟨hSlot c a,((hParallel c a b).mpr hc).symm ▸ hSlot c b⟩⟩
  let rr (u : Unit × C) := rc u.2
  have hRR : FiniteRankAxioms rr :=
    ⟨fun j => hRc.zero j.2,fun j => hRc.cardLe j.2,fun j => hRc.singleton j.2,
      fun j _ _ h => hRc.mono j.2 h,fun j => hRc.submod j.2⟩
  let rt := sparseDirectRank (fun (_ : Unit) => color) rr ()
  have hRt := sparse_direct_rank_axioms (fun (_ : Unit) => color) rr hRR
  obtain ⟨owner,y,hOwn,hy₀,hyOwn,hp,hy⟩ := private_heavy_owner_feasible A hDis ed slot color hEd x hx
    r rc hRc hPull hFeas
  let p (g : G) (v : V) := rankLoad x ((A g).filter (fun a => v∈ed a))
  have hLocal (g : G) (c : C) (a : E) :
      p g (slot c a)=rankLoad x ((A g).filter (fun b => r c {a,b}≤1)) := by
    unfold p
    congr 1
    ext b
    simp only [Finset.mem_filter]
    rw [hEd]
    change (b∈A g ∧ slot c b=slot c a) ↔ _
    rw [eq_comm,(hParallel c a b)]
  have hHeavyIff (g : G) (a : E) : (∀ v∈ed a,1/2<p g v) ↔
      ∀ c,1/2<rankLoad x ((A g).filter (fun b => r c {a,b}≤1)) := by
    constructor
    · intro h c
      rw [← hLocal]
      exact h _ (hSlot c a)
    · intro h v hv
      rw [← (hEd v a).mp hv,hLocal]
      exact h _
  obtain ⟨L,hL,hChoice⟩ := private_heavy_families_rainbow A ed x hx color (fun _ a _ => hColor' a)
    (Fintype.card C:ℝ) C₀ (by positivity) hC (fun _ a _ => hEdCard a) hMass
    (fun g a ha => by simpa only [hContact] using hCov g a ha)
    p (fun _ _ => rfl) hp (fun g => by simpa only [hHeavyIff] using hHeavy g)
    owner hOwn y hy₀ hyOwn slot hSlot (fun _ _ => rfl)
    r rc rt hPull hRc (hRt.zero ()) (hRt.cardLe ()) (hRt.mono ()) (hRt.submod ()) (fun _ => rfl) hy hLarge
  exact ⟨L,fun g => ⟨fun a ha => by
      obtain ⟨ha',hheavy⟩ := Finset.mem_filter.mp ((hL g).1 ha)
      exact Finset.mem_filter.mpr ⟨ha',(hHeavyIff g a).mp hheavy⟩,(hL g).2⟩,hChoice⟩

#print axioms private_heavy_families_original
end
end MatroidBounds
