import Suite.MatroidV22PrivateOneContactClip
import Suite.MatroidV22PrivateRestrictGroups

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V C G : Type} [Fintype E] [Fintype V] [Fintype C] [Fintype G]
  [DecidableEq E] [DecidableEq V] [DecidableEq C] [DecidableEq G] [Nonempty C]

/-- Full one-prescribed-label §4 insertion on the already built
private slot representation. It explicitly handles a unique overloaded
owner, not just the case when all original owner caps hold. -/
theorem private_one_contact_insert_from_private_slots
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (slot : C → E → V) (rep : C → V → E) (color : V → C)
    (e : E) (hSlotColor : ∀ c a,color (slot c a)=c)
    (hPar : ∀ c a,r c {a,rep c (slot c a)}≤1)
    (ed : E → Finset V) (hSlot : ∀ c a,slot c a∈ed a)
    (hIdentify : ∀ a v,v∈ed a → slot (color v) a=v)
    (A H : G → Finset E) (hSub : ∀ g,H g⊆A g)
    (Own : G → Finset V) (hDis : Set.PairwiseDisjoint (Set.univ : Set G) Own)
    (owner : V → Option G) (hOwner : ∀ g v,v∈Own g ↔ owner v=some g)
    (hCompatible : ∀ g,∃ a∈A g,∀ c,r c {e,a}=2)
    (x : E → ℝ) (hx : ∀ a,0≤x a)
    (y : V → ℝ) (hy : ∀ v,0≤y v) (hy1 : ∀ v,y v≤1)
    (hFeas : ∀ c S,(∀ v∈S,color v=c) → rankLoad y S≤r c (S.image (rep c)))
    (p : G → V → ℝ) (hP : ∀ g v,p g v=rankLoad x ((A g).filter (fun a => v∈ed a)))
    (hp : ∀ g v,p g v≤1)
    (hOwn : ∀ g v,v∈Own g ↔ 1/2<p g v)
    (hyOwn : ∀ g v,v∈Own g → y v=p g v)
    (hClique : ∀ g a,a∈A g → ∀ b,b∈A g → (ed a∩ed b).Nonempty)
    (d : ℝ) (hd : 100000≤d) (hColors : (Fintype.card C:ℝ)=d+1)
    (hK : ∀ a,((ed a).card:ℝ)=d+1)
    (η : G → ℝ) (hη : ∀ g,0≤η g ∧ η g≤1/100)
    (hW : ∀ g,rankLoad x (A g)=d-η g)
    (hΛ : ∀ g,(∑ a∈A g,x a*(∑ v∈ed a,(1-p g v)))≤
      ((d+1)/d)*(rankLoad x (A g)*η g+1))
    (hGroup : ∀ g a,a∈H g → ed a⊆Own g)
    (hColor : ∀ g a,a∈H g → Set.InjOn color (↑(ed a) : Set V))
    (hLoad : ∀ g v,rankLoad x ((H g).filter (fun a => v∈ed a))≤1)
    (hSQ : ∀ v,(∑ u : V,(privateActualPairMass H ed x owner v u)^2)≤2)
    (hF : ∀ g,rankLoad x (A g)-3*(∑ a∈A g,x a*(∑ v∈ed a,(1-p g v)))≤
      ∑ a∈H g,x a*(∏ v∈ed a,y v))
    (hPen : ∀ g,(∑ v∈Own g,(1-(y v)^2))≤4*(∑ a∈A g,x a*(∑ v∈ed a,(1-p g v)))) :
    ∃ choice : G → E, (∀ g,choice g∈A g ∧ choice g≠e) ∧
      ∀ c,r c ((Finset.univ.image choice)∪{e})=((Finset.univ.image choice)∪{e}).card := by
  classical
  let Λ (g : G) := ∑ a∈A g,x a*(∑ v∈ed a,(1-p g v))
  let W (g : G) := rankLoad x (A g)
  have hΛ0 (g : G) : 0≤Λ g := Finset.sum_nonneg (fun a _ =>
    mul_nonneg (hx a) (Finset.sum_nonneg (fun v _ => sub_nonneg.mpr (hp g v))))
  have hΛ' (g : G) : Λ g≤2*((d+1)*η g+1) := by
    have hZ : 0≤W g*η g+1 := add_nonneg (mul_nonneg
      (Finset.sum_nonneg (fun a _ => hx a)) (hη g).1) zero_le_one
    have hRat : (d+1)/d≤2 := (div_le_iff₀ (show 0<d by linarith)).mpr (by linarith)
    have hMass : W g≤d+1 := by dsimp [W]; linarith only [hW g,(hη g).1]
    have hI := mul_le_mul_of_nonneg_right hMass (hη g).1
    have hR := (hΛ g).trans (mul_le_mul_of_nonneg_right hRat hZ)
    linarith only [hR,hI]
  obtain h|h := private_one_contact_clip_cases r hr slot rep color e hSlotColor hPar ed hSlot hIdentify
    A Own hDis hCompatible x hx y hy hFeas p hP hp hOwn hyOwn hClique d hd hColors hK η hη hW hΛ
  · obtain ⟨q,hQ,hCaps⟩ := h
    obtain ⟨chooseLabel,_,hMem,hInd⟩ := private_round_join_prescribed_when_caps r hr slot rep color
      hSlotColor hPar {e} (fun c => by simpa using hr.singleton c e) H ed x hSlot Own owner hOwner
      hGroup (fun _ a _ => hx a) hColor hLoad hSQ y q (fun v => (hQ.1 v).1) hy1
      (fun v => (hQ.1 v).2) hQ.2 d hd η W Λ hW hη hΛ0 hΛ' hF hPen hCaps
    refine ⟨chooseLabel,fun g => ⟨hSub g (hMem g).1,?_⟩,hInd⟩
    simpa using (hMem g).2
  · obtain ⟨g,a,ha,haComp,q,hQ,hCaps⟩ := h
    let P (j : G) := j≠g
    let T := {j : G // P j}
    have hau : e≠a := by
      intro h
      have hc := haComp (Classical.choice (inferInstance : Nonempty C))
      rw [← h,Finset.pair_comm] at hc
      simpa [hr.singleton] using hc
    have hJ (c : C) : r c {e,a}=({e,a}:Finset E).card := by
      rw [haComp,Finset.card_insert_of_not_mem (by simp [hau]),Finset.card_singleton]
    obtain ⟨select,_,hMem,hInd⟩ := private_round_join_prescribed_when_caps r hr slot rep color
      hSlotColor hPar {e,a} hJ (fun j : T => H j.val) ed x hSlot (fun j : T => Own j.val)
      (privateRestrictOwner owner P) (fun j v => (hOwner j.val v).trans (private_restrict_owner_iff owner P v j).symm)
      (fun j => hGroup j.val) (fun _ b _ => hx b) (fun j => hColor j.val) (fun j => hLoad j.val)
      (private_restrict_pair_mass_bound H ed x owner P 2 (by norm_num) hSQ)
      y q (fun v => (hQ.1 v).1) hy1 (fun v => (hQ.1 v).2) hQ.2
      d hd (fun j : T => η j.val) (fun j : T => W j.val) (fun j : T => Λ j.val)
      (fun j => hW j.val) (fun j => hη j.val) (fun j => hΛ0 j.val) (fun j => hΛ' j.val)
      (fun j => hF j.val) (fun j => hPen j.val) (fun j => hCaps j.val j.property)
    let pick (j : G) := if h : j=g then a else select ⟨j,h⟩
    have heq : ((Finset.univ : Finset G).image pick)∪{e}=
        ((Finset.univ : Finset T).image select)∪{e,a} := by
      ext b
      constructor
      · intro h
        rcases Finset.mem_union.mp h with h|h
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
          by_cases hj : j=g
          · simp [pick,hj]
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨⟨j,hj⟩,Finset.mem_univ _,by simp [pick,hj]⟩)
        · obtain rfl := Finset.mem_singleton.mp h
          exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · intro h
        rcases Finset.mem_union.mp h with h|h
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
          have hj : j.val≠g := j.property
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j.val,Finset.mem_univ _,by simp [pick,hj]⟩)
        · rcases Finset.mem_insert.mp h with rfl|h
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · obtain rfl := Finset.mem_singleton.mp h
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g,Finset.mem_univ _,by simp [pick]⟩)
    refine ⟨pick,?_ ,?_⟩
    · intro j
      by_cases hj : j=g
      · subst j
        exact ⟨by simpa [pick] using ha,by simpa [pick] using hau.symm⟩
      · have hh := hMem ⟨j,hj⟩
        refine ⟨by simpa [pick,hj] using hSub j hh.1,?_⟩
        intro hp
        apply hh.2
        have he : select ⟨j,hj⟩=e := by simpa [pick,hj] using hp
        simp [he]
    · intro c
      rw [heq]
      exact hInd c

#print axioms private_one_contact_insert_from_private_slots
end
end MatroidBounds
