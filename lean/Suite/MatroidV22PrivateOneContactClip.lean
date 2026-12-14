import Suite.MatroidV22PrivateSmallCompatible
import Suite.MatroidV22PrivateLabelSlack
import Suite.MatroidV22PrivateUniqueHighDeficit
import Suite.MatroidV22PrivateContractedPullback

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V C G : Type} [Fintype E] [Fintype V] [Fintype C]
  [DecidableEq E] [DecidableEq V] [DecidableEq C] [DecidableEq G] [Nonempty C]

/-- The first §4 insertion budget, including the exceptional owner:
actual first clipping either satisfies every cap, or it identifies a
literal compatible extra label and a real second clipping satisfying
every other group's cap. -/
theorem private_one_contact_clip_cases
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (slot : C → E → V) (rep : C → V → E) (color : V → C)
    (e : E) (hSlotColor : ∀ c a,color (slot c a)=c)
    (hPar : ∀ c a,r c {a,rep c (slot c a)}≤1)
    (ed : E → Finset V) (hSlot : ∀ c a,slot c a∈ed a)
    (hIdentify : ∀ a v,v∈ed a → slot (color v) a=v)
    (A : G → Finset E) (Own : G → Finset V)
    (hDis : Set.PairwiseDisjoint (Set.univ : Set G) Own)
    (hCompatible : ∀ g,∃ a∈A g,∀ c,r c {e,a}=2)
    (x : E → ℝ) (hx : ∀ a,0≤x a)
    (y : V → ℝ) (hy : ∀ v,0≤y v)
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
      ((d+1)/d)*(rankLoad x (A g)*η g+1)) :
    let feasible (J : Finset E) (q : V → ℝ) :=
      (∀ v,0≤q v ∧ q v≤y v) ∧
        ∀ c S,(∀ v∈S,color v=c) → rankLoad q S≤finiteContractRank (r c) J (S.image (rep c))
    (∃ q, feasible {e} q ∧ ∀ g,(∑ v∈Own g,(y v-q v))≤3*(d+1)/5) ∨
      ∃ g a, a∈A g ∧ (∀ c,r c {e,a}=2) ∧
        ∃ q, feasible {e,a} q ∧ ∀ j,j≠g → (∑ v∈Own j,(y v-q v))≤3*(d+1)/5 := by
  classical
  dsimp only
  obtain ⟨z,hz,hR,hCost,_⟩ := private_actual_original_contraction_clip r hr rep color {e}
    y hy hFeas
  let k := d+1
  let δ (v : V) := y v-z v
  have hδ (v : V) : 0≤δ v := sub_nonneg.mpr (hz v).2
  have hTotal : (∑ v : V,δ v)≤k := by
    unfold δ
    rw [Finset.sum_sub_distrib]
    change rankLoad y Finset.univ-rankLoad z Finset.univ≤k
    simpa [hColors,k] using hCost
  by_cases hAll : ∀ g,(∑ v∈Own g,δ v)≤3*k/5
  · exact Or.inl ⟨z,⟨hz,hR⟩,hAll⟩
  · push_neg at hAll
    obtain ⟨g,hBig⟩ := hAll
    let B := (A g).filter (fun a => ∀ c,r c {e,a}=2)
    have hA : ∃ a∈B,(∑ v∈ed a,δ v)≤k/20 := by
      by_cases hHeavy : 100≤rankLoad x B
      · apply private_choose_small_deficit_compatible B ed x (fun a _ => hx a) δ hδ _ k
            (by dsimp [k]; linarith) hTotal hHeavy
        intro v
        have hh : rankLoad x (B.filter (fun a => v∈ed a))≤p g v := by
          rw [hP]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) (fun a _ _ => hx a)
        exact hh.trans (hp g v)
      · let K := (Own g).filter (fun v => r (color v) {e,rep (color v) v}≤1)
        have hPair (c : C) (a : E) : r c {e,a}=r c {e,rep c (slot c a)} := by
          have hh := parallel_insert_rank_eq (r c) (hr.mono c) (hr.submod c)
            a (rep c (slot c a)) (hr.singleton c a) (hr.singleton c _) (hPar c a) ({e}:Finset E)
          simpa only [Finset.pair_comm] using hh
        have hForced (v : V) (hv : v∈K) : δ v=p g v := by
          have hZ := private_original_parallel_forced_zero r hr rep color {e} z (fun v => (hz v).1)
            hR e (Finset.mem_singleton_self _) v (Finset.mem_filter.mp hv).2
          simp [δ,hZ,hyOwn g v (Finset.mem_filter.mp hv).1]
        have hMeet (a : E) (ha : a∈A g\B) (hAll : ∀ v∈ed a,1/2<p g v) : (ed a∩K).Nonempty := by
          have hNot : ¬∀ c,r c {e,a}=2 :=
            fun hc => (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1,hc⟩)
          push_neg at hNot
          obtain ⟨c,hc⟩ := hNot
          have hLe : r c {e,a}≤1 := by
            have hh : r c {e,a}≤2 := calc
              _ ≤ ({e,a}:Finset E).card := hr.cardLe c _
              _ ≤ ({a}:Finset E).card+1 := Finset.card_insert_le _ _
              _ = 2 := by simp
            omega
          have hv := hSlot c a
          refine ⟨slot c a,Finset.mem_inter.mpr ⟨hv,Finset.mem_filter.mpr ⟨(hOwn g _).mpr (hAll _ hv),?_⟩⟩⟩
          rw [hSlotColor,← hPair]
          exact hLe
        have hAvoid (a : E) (ha : a∈B) : Disjoint (ed a) K := by
          rw [Finset.disjoint_left]
          intro v hv hVK
          have hPar' := (Finset.mem_filter.mp hVK).2
          have he := hIdentify a v hv
          rw [← he,hSlotColor,← hPair] at hPar'
          exact (not_le_of_gt (show 1<r (color v) {e,a} by rw [(Finset.mem_filter.mp ha).2]; decide)) hPar'
        have hBound := private_small_compatible_cost_from_forced_slots (A g) B
          (Finset.filter_subset _ _) ed x hx (p g) (hP g) (hp g) K δ hδ hForced
          hMeet hAvoid k hTotal
        have hN := (private_compatible_small_mass_deficit d (rankLoad x (A g)) (η g)
          _ (rankLoad x B) hd (hW g) (hη g) (hΛ g) (lt_of_not_ge hHeavy)).1
        obtain ⟨a,ha,hc⟩ := hCompatible g
        have hB : a∈B := Finset.mem_filter.mpr ⟨ha,hc⟩
        exact ⟨a,hB,(hBound a hB).trans (by simpa [k] using hN.le)⟩
    obtain ⟨a,ha,hLoss⟩ := hA
    have hAc : a∈A g := (Finset.mem_filter.mp ha).1
    have haComp : ∀ c,r c {e,a}=2 := (Finset.mem_filter.mp ha).2
    obtain ⟨q,hq,hQ,hSaving⟩ := private_second_original_label_saving r hr rep color {e} a
      (Own g) (fun c => slot c a) (fun c => hSlotColor c a) (fun c => hPar c a)
      z (fun v => (hz v).1) hR
    have hSlotInj : Function.Injective (fun c => slot c a) := by
      intro c c' hh
      have hx := congrArg color hh
      simpa [hSlotColor] using hx
    have hSlotImage : (Finset.univ : Finset C).image (fun c => slot c a)=ed a := by
      ext v
      constructor
      · intro hv
        obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hv
        exact hSlot c a
      · intro hv
        exact Finset.mem_image.mpr ⟨color v,Finset.mem_univ _,hIdentify a v hv⟩
    have hSumSlack : (∑ c : C,(1-p g (slot c a)))≤101/100 := by
      have he : (∑ c : C,(1-p g (slot c a)))=∑ v∈ed a,(1-p g v) := by
        rw [← hSlotImage]
        exact (Finset.sum_image (f := fun v => 1-p g v) (fun _ _ _ _ eq => hSlotInj eq)).symm
      rw [he]
      have hh := private_clique_label_slot_slack (A g) ed x (fun b _ => hx b) a (hClique g a hAc) (p g) (hP g)
      rw [hK a,hW g] at hh
      linarith only [hh,(hη g).2]
    have hLossHeavy : (∑ c∈Finset.univ.filter (fun c => slot c a∈Own g),
        (p g (slot c a)-z (slot c a)))≤k/20 := by
      apply le_trans _ hLoss
      have hh := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_image (f := fun c => slot c a) (Finset.filter_subset (fun c => slot c a∈Own g) (Finset.univ : Finset C)))
        (fun v _ _ => hδ v)
      rw [hSlotImage,Finset.sum_image (fun c _ f _ hh => hSlotInj hh)] at hh
      apply le_trans _ hh
      apply le_of_eq
      exact Finset.sum_congr rfl (fun c hc => by rw [show δ (slot c a)=y (slot c a)-z (slot c a) from rfl,
        hyOwn g _ (Finset.mem_filter.mp hc).2])
    have hSavingCap := (private_label_second_clip_from_slack (fun c => slot c a) (Own g)
      (p g) z (hp g) (fun c hc => le_of_not_gt (fun h => hc ((hOwn g _).mpr h)))
      (fun c hc => (hz _).2.trans_eq (hyOwn g _ hc)) hSumSlack k hLossHeavy).2
    have hSaving' := hSaving.trans hSavingCap
    have hOther := (private_unique_high_deficit_other_caps Own hDis δ (fun v => z v-q v)
      hδ (fun v => sub_nonneg.mpr (hq v).2) k (by dsimp [k]; linarith) hTotal g hBig hSaving').2
    have hJ : ({e}:Finset E)∪{a}=({e,a}:Finset E) := by ext u; simp
    rw [hJ] at hQ
    refine Or.inr ⟨g,a,hAc,haComp,q,⟨fun v => ⟨(hq v).1,(hq v).2.trans (hz v).2⟩,hQ⟩,?_⟩
    intro j hj
    have hh := hOther j hj
    have hEq : (∑ v∈Own j,(y v-q v))=(∑ v∈Own j,(δ v+(z v-q v))) :=
      Finset.sum_congr rfl (fun v _ => by unfold δ; ring)
    rw [hEq]
    exact hh.le

#print axioms private_one_contact_clip_cases
end
end MatroidBounds
