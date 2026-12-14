import Suite.MatroidV22PrivateSectionFiveLiteral
import Suite.MatroidV22PrivateNearData
import Suite.MatroidV22PrivateHeavyFeasible
import Suite.MatroidV10RyserGroupBudget

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E C G : Type} [Fintype E] [Fintype C] [Fintype G] [DecidableEq E] [DecidableEq C] [DecidableEq G]

/-- Private Slots §5 from actual finite input ranks, large genuinely
intersecting equal-price groups, and an optimal price bound. The rank
atlas, heavy data, all insertions, and the price ledger are constructed. -/
theorem private_section_five_literal
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (A : G → Finset E) (hDis : Set.PairwiseDisjoint (Set.univ : Set G) A)
    (x : E → ℝ) (hx : ∀ e,0<x e) (hFeas : ∀ c S,rankLoad x S≤r c S)
    (hMeet : ∀ g a,a∈A g → ∀ b,b∈A g → a≠b → ∃ c,r c {a,b}≤1)
    (d : ℕ) (hd : 100000≤d) (hC : Fintype.card C=d+1)
    (hWLow : ∀ g,(d:ℝ)-1/100≤rankLoad x (A g))
    (q : E → ℝ) (price : G → ℝ) (hq : ∀ e,0<q e) (hPr : ∀ g,0<price g)
    (hPrice : ∀ g e,e∈A g → q e=price g)
    (hOpt : ∀ S,commonRankIndependent r S → rankLoad q S≤∑ g : G,price g) :
    (∑ a : E,x a*q a)≤(d:ℝ)*(∑ g : G,price g) := by
  classical
  by_cases hE : Nonempty E
  · let e₀ : E := Classical.choice hE
    have hd' : (100000:ℝ)≤d := by exact_mod_cast hd
    obtain ⟨c₀,c₁,_,_,h01⟩ := Finset.one_lt_card_iff.mp
      (show 1<(Finset.univ : Finset C).card by rw [Finset.card_univ,hC]; omega)
    letI : Nonempty C := ⟨c₀⟩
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
    have hEdCard (a : E) : (ed a).card=d+1 := by
      have hInj : Function.Injective (fun c => slot c a) := fun _ _ he => congrArg color he
      unfold ed
      rw [Finset.card_image_of_injective _ hInj,Finset.card_univ,hC]
    have hEdCard' (a : E) : ((ed a).card:ℝ)=(d:ℝ)+1 := by exact_mod_cast hEdCard a
    have hMeet' (g : G) (a : E) (ha : a∈A g) (b : E) (hb : b∈A g) :
        (ed a∩ed b).Nonempty := by
      by_cases he : a=b
      · subst b
        have hP : 0<(ed a).card := by
          have hh : 0<((ed a).card:ℝ) := by rw [hEdCard']; positivity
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
    have hSlotColor (c : C) (a : E) : color (slot c a)=c := rfl
    have hMatch (a : E) (c : C) : ∃! v,v∈ed a ∧ color v=c := by
      refine ⟨slot c a,⟨hSlot c a,rfl⟩,?_⟩
      intro v hv
      have h := (hEd v a).mp hv.1
      rw [hv.2] at h
      exact h.symm
    have hParallel (c : C) (a b : E) : slot c a=slot c b ↔ r c {a,b}≤1 := by
      rw [← original_parallel_slot_eq_iff r hr c a b]
      unfold slot
      exact ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2,congrArg (Sigma.mk c)⟩
    have hRepSlot (c : C) (a : E) : r c {a,rep c (slot c a)}≤1 := by
      apply (original_parallel_slot_eq_iff r hr c a (rep c (slot c a))).mp
      simpa [rep,slot] using (hSel c (originalParallelSlot r hr c a)).symm
    have hCap (v : V) : rankLoad x (Finset.univ.filter (fun a => v∈ed a))≤1 := by
      let T := (Finset.univ : Finset E).filter (fun a => v∈ed a)
      have hV : T.image (slot (color v))⊆{v} := by
        intro w hw
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_singleton.mpr ((hEd v a).mp (Finset.mem_filter.mp ha).2)
      have h := hFeas (color v) T
      rw [hPull] at h
      exact h.trans (by exact_mod_cast (hRc.mono (color v) hV).trans (hRc.singleton _ _).le)
    have hUpper (g : G) : rankLoad x (A g)≤d := by
      let P := ({g} : Finset G)
      have hP : Set.PairwiseDisjoint (↑P : Set G) A := fun i _ j _ hne =>
        hDis (Set.mem_univ i) (Set.mem_univ j) hne
      have hBound := contracted_group_budget x (fun a => (hx a).le) P A hP
        ed color c₀ c₁ h01 (d+1) (by omega) (fun a _ => hEdCard a) (fun a _ => hMatch a)
        (fun j _ a ha b hb => by
          obtain ⟨v,hv⟩ := hMeet' j a ha b hb
          exact ⟨v,(Finset.mem_inter.mp hv).1,(Finset.mem_inter.mp hv).2⟩)
      have hO (v : V) : rankLoad x ((P.biUnion A).filter (fun e => v∈ed e))≤1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.subset_univ _)) (fun e _ _ => (hx e).le)).trans (hCap v)
      have hZ (v : V) : max 0 (rankLoad x ((P.biUnion A).filter (fun e => v∈ed e))-1)=0 :=
        max_eq_left (by linarith only [hO v])
      simp only [hZ,Finset.sum_const_zero,add_zero] at hBound
      simpa [P] using hBound
    let η (g : G) := (d:ℝ)-rankLoad x (A g)
    have hη (g : G) : 0≤η g ∧ η g≤1/100 := by
      dsimp [η]
      constructor <;> linarith only [hUpper g,hWLow g]
    have hW (g : G) : rankLoad x (A g)=(d:ℝ)-η g := by dsimp [η]; ring
    obtain ⟨owner,y,hOwn,hy₀,hyOwn,hp,hy⟩ := private_heavy_owner_feasible A hDis ed slot color hEd x
      (fun a => (hx a).le) r rc hRc hPull hFeas
    let p (g : G) (v : V) := rankLoad x ((A g).filter (fun a => v∈ed a))
    let Own (g : G) := (Finset.univ : Finset V).filter (fun v => 1/2<p g v)
    have hOwn' (g : G) (v : V) : v∈Own g ↔ owner v=some g := by
      simp only [Own,Finset.mem_filter,Finset.mem_univ,true_and]
      exact (hOwn g v).symm
    have hDisOwn : Set.PairwiseDisjoint (Set.univ : Set G) Own := by
      intro a _ b _ hab
      change Disjoint (Own a) (Own b)
      rw [Finset.disjoint_left]
      exact fun v ha hb => hab (Option.some.inj (((hOwn' a v).mp ha).symm.trans ((hOwn' b v).mp hb)))
    have hyFeas (c : C) (S : Finset V) (hS : ∀ v∈S,color v=c) :
        rankLoad y S≤r c (S.image (rep c)) := by
      have hh := hy S
      have hEq : (∑ j : C,rc j (S.filter (fun v => color v=j)))=rc c S := by
        rw [Finset.sum_eq_single c]
        · rw [Finset.filter_eq_self.mpr hS]
        · intro j _ hne
          rw [show S.filter (fun v => color v=j)=∅ by
            ext v; simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false]
            exact fun hv => hne (hv.2.symm.trans (hS v hv.1)),hRc.zero]
        · simp
      rw [hEq] at hh
      exact hh
    have hy₁ (v : V) : y v≤1 := by
      have hh := hyFeas (color v) {v} (fun e h => by rw [Finset.mem_singleton.mp h])
      simpa [rankLoad,hr.singleton] using hh
    have hΛ (g : G) : (∑ a∈A g,x a*(∑ v∈ed a,(1-p g v)))≤
        (((d:ℝ)+1)/d)*(rankLoad x (A g)*η g+1) := by
      have hNon : (A g).Nonempty := by
        apply Classical.byContradiction
        intro h
        have he := Finset.not_nonempty_iff_eq_empty.mp h
        have hL := hWLow g
        rw [he] at hL
        simp [rankLoad] at hL
        linarith only [hL,hd']
      obtain ⟨f,hf⟩ := hNon
      exact private_actual_clique_slack_bound (A g) ed x (fun a _ => (hx a).le) color
        (fun a _ => hColor' a) f hf (fun v => ⟨slot (color v) f,hSlot _ _,rfl⟩)
        (hMeet' g) d (η g) (by linarith) (fun a _ => hEdCard' a) (hW g) (hp g)
    obtain ⟨H,hSub,hGroup,hLoad,hSQ,hF,hPen⟩ := private_near_clique_rounding_data A ed x
      (fun a => (hx a).le) hMeet' d η hη (fun _ a _ => hEdCard' a) hW p (fun _ _ => rfl)
      hp owner hOwn y hyOwn
    exact private_section_five_actual_slots r hr slot rep color hSlotColor hRepSlot ed hSlot
      (fun a v => (hEd v a).mp) hParallel A H hSub
      (fun a b h => hDis (Set.mem_univ a) (Set.mem_univ b) h)
      Own hDisOwn owner hOwn' x hx hCap y hy₀ hy₁ hyFeas p (fun _ _ => rfl) hp
      (fun g v => by simp [Own]) (fun g v hv => hyOwn g v ((hOwn' g v).mp hv))
      hMeet' d hd hC hEdCard η hη hW hΛ hGroup (fun _ a _ => hColor' a) hLoad hSQ hF hPen
      q price hq hPr hPrice hOpt
  · letI : IsEmpty E := not_nonempty_iff.mp hE
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun g _ => (hPr g).le))

#print axioms private_section_five_literal
end
end MatroidBounds
