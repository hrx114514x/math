import Suite.MatroidV22PrivateOneContactInsert
import Suite.MatroidV22PrivateMeetingOneInsert
import Suite.MatroidV22PrivateTwoContactInsert
import Suite.MatroidV10PrivateSectionFiveAssembly

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V C G : Type} [Fintype E] [Fintype V] [Fintype C] [Fintype G]
  [DecidableEq E] [DecidableEq V] [DecidableEq C] [DecidableEq G] [Nonempty C]

/-- Section 5 on the actual private-slot data from Sections 2--4. In
particular the three simultaneous insertion clauses are conclusions of
the checked clipping and rounding, not input assumptions. -/
theorem private_section_five_actual_slots
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (slot : C → E → V) (rep : C → V → E) (color : V → C)
    (hSlotColor : ∀ c a,color (slot c a)=c)
    (hPar : ∀ c a,r c {a,rep c (slot c a)}≤1)
    (ed : E → Finset V) (hSlot : ∀ c a,slot c a∈ed a)
    (hIdentify : ∀ a v,v∈ed a → slot (color v) a=v)
    (hParallel : ∀ c a b,slot c a=slot c b ↔ r c {a,b}≤1)
    (A H : G → Finset E) (hSub : ∀ g,H g⊆A g)
    (hDisA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (Own : G → Finset V) (hDis : Set.PairwiseDisjoint (Set.univ : Set G) Own)
    (owner : V → Option G) (hOwner : ∀ g v,v∈Own g ↔ owner v=some g)
    (x : E → ℝ) (hx : ∀ a,0<x a)
    (hCap : ∀ v,rankLoad x (Finset.univ.filter (fun a => v∈ed a))≤1)
    (y : V → ℝ) (hy : ∀ v,0≤y v) (hy1 : ∀ v,y v≤1)
    (hFeas : ∀ c S,(∀ v∈S,color v=c) → rankLoad y S≤r c (S.image (rep c)))
    (p : G → V → ℝ) (hP : ∀ g v,p g v=rankLoad x ((A g).filter (fun a => v∈ed a)))
    (hp : ∀ g v,p g v≤1)
    (hOwn : ∀ g v,v∈Own g ↔ 1/2<p g v)
    (hyOwn : ∀ g v,v∈Own g → y v=p g v)
    (hClique : ∀ g a,a∈A g → ∀ b,b∈A g → (ed a∩ed b).Nonempty)
    (d : ℕ) (hd : 100000≤d) (hColors : Fintype.card C=d+1)
    (hK : ∀ a,(ed a).card=d+1)
    (η : G → ℝ) (hη : ∀ g,0≤η g ∧ η g≤1/100)
    (hW : ∀ g,rankLoad x (A g)=(d:ℝ)-η g)
    (hΛ : ∀ g,(∑ a∈A g,x a*(∑ v∈ed a,(1-p g v)))≤
      (((d:ℝ)+1)/d)*(rankLoad x (A g)*η g+1))
    (hGroup : ∀ g a,a∈H g → ed a⊆Own g)
    (hColor : ∀ g a,a∈H g → Set.InjOn color (↑(ed a) : Set V))
    (hLoad : ∀ g v,rankLoad x ((H g).filter (fun a => v∈ed a))≤1)
    (hSQ : ∀ v,(∑ u : V,(privateActualPairMass H ed x owner v u)^2)≤2)
    (hF : ∀ g,rankLoad x (A g)-3*(∑ a∈A g,x a*(∑ v∈ed a,(1-p g v)))≤
      ∑ a∈H g,x a*(∏ v∈ed a,y v))
    (hPen : ∀ g,(∑ v∈Own g,(1-(y v)^2))≤4*(∑ a∈A g,x a*(∑ v∈ed a,(1-p g v))))
    (q : E → ℝ) (price : G → ℝ) (hq : ∀ a,0<q a) (hPr : ∀ g,0<price g)
    (hPrice : ∀ g e,e∈A g → q e=price g)
    (hOpt : ∀ S,commonRankIndependent r S → rankLoad q S≤∑ g : G,price g) :
    (∑ a : E,x a*q a)≤(d:ℝ)*(∑ g : G,price g) := by
  classical
  have hd' : 100000≤(d:ℝ) := by exact_mod_cast hd
  have hColors' : (Fintype.card C:ℝ)=(d:ℝ)+1 := by exact_mod_cast hColors
  have hK' (a : E) : ((ed a).card:ℝ)=(d:ℝ)+1 := by exact_mod_cast hK a
  have hMatch (a : E) (c : C) : ∃! v,v∈ed a ∧ color v=c := by
    refine ⟨slot c a,⟨hSlot c a,hSlotColor c a⟩,?_⟩
    intro v hv
    have hh := hIdentify a v hv.1
    rw [hv.2] at hh
    exact hh.symm
  have hNon (a : E) : (ed a).Nonempty :=
    ⟨slot (Classical.choice inferInstance) a,hSlot _ _⟩
  have hCompat (a b : E) (hab : Disjoint (ed a) (ed b)) (c : C) : r c {a,b}=2 := by
    have hNo : ¬r c {a,b}≤1 := fun hc => (Finset.disjoint_left.mp hab)
      (hSlot c a) (((hParallel c a b).mpr hc).symm ▸ hSlot c b)
    have hUp : r c {a,b}≤2 := calc
      _ ≤ ({a,b}:Finset E).card := hr.cardLe c _
      _ ≤ ({b}:Finset E).card+1 := Finset.card_insert_le _ _
      _ = 2 := by simp
    omega
  have hContact (a b : E) (h : ¬Disjoint (ed a) (ed b)) :
      ∃ v∈ed a,r (color v) {b,rep (color v) v}≤1 := by
    obtain ⟨v,hva,hvb⟩ := Finset.not_disjoint_iff.mp h
    exact ⟨v,hva,by rw [← hIdentify b v hvb,hSlotColor]; exact hPar _ _⟩
  let W (g : G) := rankLoad x (A g)
  let Λ (g : G) := ∑ a∈A g,x a*(∑ v∈ed a,(1-p g v))
  have hΛ0 (g : G) : 0≤Λ g := Finset.sum_nonneg (fun a _ =>
    mul_nonneg (hx a).le (Finset.sum_nonneg (fun v _ => sub_nonneg.mpr (hp g v))))
  have hΛ' (g : G) : Λ g≤2*(((d:ℝ)+1)*η g+1) := by
    have hZ : 0≤W g*η g+1 := add_nonneg (mul_nonneg
      (Finset.sum_nonneg (fun a _ => (hx a).le)) (hη g).1) zero_le_one
    have hRat : ((d:ℝ)+1)/d≤2 := (div_le_iff₀ (show (0:ℝ)<d by linarith)).mpr (by linarith)
    have hMass : W g≤(d:ℝ)+1 := by dsimp [W]; linarith only [hW g,(hη g).1]
    have hI := mul_le_mul_of_nonneg_right hMass (hη g).1
    have hR := (hΛ g).trans (mul_le_mul_of_nonneg_right hRat hZ)
    linarith only [hR,hI]
  have hPriceSet {T : Type} [Fintype T] [DecidableEq T]
      (gMap : T → G) (hInj : Function.Injective gMap) (choice : T → E)
      (hMem : ∀ j,choice j∈A (gMap j)) :
      rankLoad q (Finset.univ.image choice)=∑ j : T,price (gMap j) := by
    have hin (i j : T) (he : choice i=choice j) : i=j := by
      apply hInj
      apply Classical.byContradiction
      intro hn
      exact (Finset.disjoint_left.mp (hDisA _ _ hn)) (hMem i) (he.symm ▸ hMem j)
    unfold rankLoad
    rw [Finset.sum_image (fun i _ j _ h => hin i j h)]
    exact Finset.sum_congr rfl (fun i _ => hPrice _ _ (hMem i))
  refine private_section_five_from_insertion ed color d (by omega) hMatch hK x hx hCap
    A price q hq hPr hDisA (fun g => by
      have hh := hW g
      exact ⟨by linarith only [hh,hd',(hη g).2],by linarith only [hh,hd',(hη g).2]⟩) hPrice
    (fun g a ha b hb h => by
      obtain ⟨v,hv⟩ := hClique g a ha b hb
      exact (Finset.disjoint_left.mp h) (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2)
    (commonRankIndependent r) hOpt ?_ ?_ ?_
  · intro e hE
    have hComp (g : G) : ∃ a∈A g,∀ c,r c {e,a}=2 := by
      obtain ⟨a,ha,hda⟩ := hE g
      exact ⟨a,ha,hCompat e a hda⟩
    obtain ⟨choice,hMem,hInd⟩ := private_one_contact_insert_from_private_slots r hr slot rep color
      e hSlotColor hPar ed hSlot hIdentify A H hSub Own hDis owner hOwner hComp x (fun e => (hx e).le)
      y hy hy1 hFeas p hP hp hOwn hyOwn hClique d hd' hColors' hK' η hη hW hΛ hGroup hColor hLoad hSQ hF hPen
    have hD : Disjoint (Finset.univ.image choice) ({e}:Finset E) := by
      rw [Finset.disjoint_left]
      intro a ha he
      obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp ha
      exact (hMem g).2 (Finset.mem_singleton.mp he)
    refine ⟨_,hInd,?_⟩
    unfold rankLoad
    rw [Finset.sum_union hD,Finset.sum_singleton]
    have hh := hPriceSet id (fun _ _ h => h) choice (fun g => (hMem g).1)
    unfold rankLoad at hh
    rw [hh]
    simp [id,add_comm]
  · intro g e hE
    let P (j : G) := j≠g
    let T := {j : G // P j}
    have hSumPrices : (∑ j : T,price j.val)=∑ j∈Finset.univ.erase g,price j := by
      have hIm : (Finset.univ : Finset T).image Subtype.val=(Finset.univ : Finset G).erase g := by
        ext j
        simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_erase]
        exact ⟨fun ⟨t,ht⟩ => ⟨ht ▸ t.property,trivial⟩,fun h => ⟨⟨j,h.1⟩,rfl⟩⟩
      rw [← hIm,Finset.sum_image (fun _ _ _ _ e => Subtype.ext e)]
    obtain ⟨choice,_,hMem,hInd⟩ := private_meeting_one_insert_from_private_slots r hr slot rep color
      hSlotColor hPar e y hy hy1 hFeas (A g) ed x (fun v => (hx v).le)
      (Own g) (p g) (hP g) (hp g) (hyOwn g) (fun v => (hOwn g v).mpr)
      (fun a ha => hContact a e (fun h => hE a ha h.symm)) d (η g) hd' (hη g) hColors' (hW g) (hΛ g)
      (fun j : T => H j.val) hSlot (fun j : T => Own j.val) (privateRestrictOwner owner P)
      (fun j v => (hOwner j.val v).trans (private_restrict_owner_iff owner P v j).symm)
      (fun j => hDis (Set.mem_univ j.val) (Set.mem_univ g) j.property) (fun j => hGroup j.val)
      (fun j => hColor j.val) (fun j => hLoad j.val)
      (private_restrict_pair_mass_bound H ed x owner P 2 (by norm_num) hSQ)
      (fun j : T => η j.val) (fun j : T => W j.val) (fun j : T => Λ j.val)
      (fun j => hW j.val) (fun j => hη j.val) (fun j => hΛ0 j.val) (fun j => hΛ' j.val)
      (fun j => hF j.val) (fun j => hPen j.val)
    have hD : Disjoint (Finset.univ.image choice) ({e}:Finset E) := by
      rw [Finset.disjoint_left]
      intro a ha he
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
      exact (hMem j).2 he
    refine ⟨_,hInd,?_⟩
    unfold rankLoad
    rw [Finset.sum_union hD,Finset.sum_singleton]
    have hh := hPriceSet Subtype.val Subtype.val_injective choice (fun j => hSub j.val (hMem j).1)
    unfold rankLoad at hh
    rw [hh,hSumPrices]
    linarith
  · intro g e f he hf_e hf_f
    let P (j : G) := j≠g
    let T := {j : G // P j}
    have hSumPrices : (∑ j : T,price j.val)=∑ j∈Finset.univ.erase g,price j := by
      have hIm : (Finset.univ : Finset T).image Subtype.val=(Finset.univ : Finset G).erase g := by
        ext j
        simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_erase]
        exact ⟨fun ⟨t,ht⟩ => ⟨ht ▸ t.property,trivial⟩,fun h => ⟨⟨j,h.1⟩,rfl⟩⟩
      rw [← hIm,Finset.sum_image (fun _ _ _ _ e => Subtype.ext e)]
    have hef : e≠f := by
      intro hh
      subst f
      obtain ⟨v,hv⟩ := hNon e
      exact (Finset.disjoint_left.mp he) hv hv
    have hMeet (a : E) (ha : a∈A g) (b : E) (hb : b∈({e,f}:Finset E)) :
        ∃ v∈ed a,r (color v) {b,rep (color v) v}≤1 := by
      rcases Finset.mem_insert.mp hb with hh|hb
      · rw [hh]
        exact hContact a e (fun h => hf_e a ha h.symm)
      · rw [Finset.mem_singleton.mp hb]
        exact hContact a f (fun h => hf_f a ha h.symm)
    obtain ⟨choice,_,hMem,hInd⟩ := private_two_contact_insert_from_private_slots r hr slot rep color
      hSlotColor hPar e f hef (hCompat e f he) y hy hy1 hFeas (A g) ed x (fun v => (hx v).le)
      (Own g) (p g) (hP g) (hp g) (hyOwn g) (fun v => (hOwn g v).mpr)
      hMeet d (η g) hd' (hη g) hColors' (hW g) (hΛ g)
      (fun j : T => H j.val) hSlot (fun j : T => Own j.val) (privateRestrictOwner owner P)
      (fun j v => (hOwner j.val v).trans (private_restrict_owner_iff owner P v j).symm)
      (fun j => hDis (Set.mem_univ j.val) (Set.mem_univ g) j.property) (fun j => hGroup j.val)
      (fun j => hColor j.val) (fun j => hLoad j.val)
      (private_restrict_pair_mass_bound H ed x owner P 2 (by norm_num) hSQ)
      (fun j : T => η j.val) (fun j : T => W j.val) (fun j : T => Λ j.val)
      (fun j => hW j.val) (fun j => hη j.val) (fun j => hΛ0 j.val) (fun j => hΛ' j.val)
      (fun j => hF j.val) (fun j => hPen j.val)
    have hD : Disjoint (Finset.univ.image choice) ({e,f}:Finset E) := by
      rw [Finset.disjoint_left]
      intro a ha he
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
      exact (hMem j).2 he
    refine ⟨_,hInd,?_⟩
    unfold rankLoad
    rw [Finset.sum_union hD,Finset.sum_insert (by simp [hef]),Finset.sum_singleton]
    have hh := hPriceSet Subtype.val Subtype.val_injective choice (fun j => hSub j.val (hMem j).1)
    unfold rankLoad at hh
    rw [hh,hSumPrices]
    linarith

#print axioms private_section_five_actual_slots
end
end MatroidBounds
