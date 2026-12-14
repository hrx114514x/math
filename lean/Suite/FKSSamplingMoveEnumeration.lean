import Suite.FKSSamplingActualMoveList

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def samplingThresholds (h : E→ℝ) : Finset ℝ := open Classical in
  insert ((∑ e,h e)+1) ((Finset.univ.image h).filter (fun t=>0<t))

theorem sampling_thresholds_card (h : E→ℝ) :
    (samplingThresholds h).card≤Fintype.card E+1 := by
  classical
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_filter_le _ _).trans
  simpa only [Finset.card_univ] using (Finset.card_image_le (f:=h) (s:=Finset.univ))

theorem representative_high_threshold (h : E→ℝ) (hh : ∀ e,0≤h e) (τ : ℝ) (hτ : 0<τ) :
    ∃ t∈samplingThresholds h, 0<t ∧ ∀ e,τ≤h e↔t≤h e := by
  classical
  let H := priceHigh h τ Finset.univ
  by_cases hH : H.Nonempty
  · obtain ⟨e,he,hmin⟩ := Finset.exists_min_image H h hH
    have he' : τ≤h e := (Finset.mem_filter.mp he).2
    have hpos := hτ.trans_le he'
    refine ⟨h e,Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),hpos⟩)),hpos,?_⟩
    intro f
    exact ⟨fun hf=>hmin f (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩),he'.trans⟩
  · have hSum : 0≤∑ e,h e := Finset.sum_nonneg (fun e _=>hh e)
    refine ⟨_,Finset.mem_insert_self _ _,by linarith only [hSum],?_⟩
    intro e
    have h₀ : ¬τ≤h e := fun H₁=> hH ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H₁⟩⟩
    have hs := Finset.single_le_sum (f:=h) (fun z _=>hh z) (Finset.mem_univ e)
    have h₁ : ¬(∑ e,h e)+1≤h e := by linarith only [hs]
    exact ⟨fun H₁=>(h₀ H₁).elim,fun H₂=>(h₁ H₂).elim⟩

theorem priceHigh_eq_of_representative (h : E→ℝ) (τ t : ℝ) (H : ∀ e,τ≤h e↔t≤h e)
    (s : Finset E) : priceHigh h τ s=priceHigh h t s := by
  ext e
  simp only [priceHigh,Finset.mem_filter,H]

theorem samplingFlip_eq_of_representative (ed : E→Finset V) (h : E→ℝ) (τ t : ℝ)
    (H : ∀ e,τ≤h e↔t≤h e) (s a b : Finset E) :
    samplingFlip ed h τ s a b=samplingFlip ed h t s a b := by
  have HL : priceLow h τ s=priceLow h t s := by
    ext e
    simp only [priceLow,Finset.mem_filter,← not_le,H]
  simp only [samplingFlip,samplingRemovedLow,HL]

def samplingSupportList (P : Finset E→ℝ) : Finset (Finset E) := open Classical in
  Finset.univ.filter (fun s=>0<P s)

def samplingInsertionChoices (ed : E→Finset V) : Finset (Finset E) := open Classical in
  ((Finset.range 4).biUnion (fun k=> (Finset.univ : Finset E).powersetCard k)).filter (Matching ed)

theorem mem_samplingInsertionChoices (ed : E→Finset V) (u : Finset E) :
    u∈samplingInsertionChoices ed↔u.card≤3 ∧ Matching ed u := by
  classical
  unfold samplingInsertionChoices
  simp only [Finset.mem_filter,Finset.mem_biUnion,Finset.mem_powersetCard,Finset.mem_range,
    Finset.subset_univ,true_and]
  constructor
  · rintro ⟨⟨k,hk,hu⟩,hm⟩
    exact ⟨by omega, hm⟩
  · rintro ⟨hu,hm⟩
    exact ⟨⟨u.card,by omega,rfl⟩,hm⟩

def samplingFlipPlusOne (ed : E→Finset V) (m : Finset E) : Finset (Finset E) :=
  insert m (Finset.univ.image (fun e=>insertionMove ed m {e}))

def flipsAtSamplingThreshold (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (s t : Finset E) :
    Finset (Finset E) :=
  (listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t)).biUnion
    (fun C=>samplingFlipPlusOne ed (samplingComponentFlip ed h τ s t C))

def samplingMoveEnumeration (ed : E→Finset V) (h : E→ℝ) (P : Finset E→ℝ) :
    Finset (Finset E) :=
  let S := samplingSupportList P
  S ∪ (S.biUnion (fun s=>(samplingInsertionChoices ed).image (insertionMove ed s))) ∪
    (S.biUnion (fun s=>S.biUnion (fun t=>(samplingThresholds h).biUnion
      (fun τ=>flipsAtSamplingThreshold ed h τ s t))))

theorem flipsAtSamplingThreshold_eq (ed : E→Finset V) (h : E→ℝ) (τ t : ℝ)
    (H : ∀ e,τ≤h e↔t≤h e) (s b : Finset E) :
    flipsAtSamplingThreshold ed h τ s b=flipsAtSamplingThreshold ed h t s b := by
  unfold flipsAtSamplingThreshold samplingComponentFlip
  rw [priceHigh_eq_of_representative h τ t H s,priceHigh_eq_of_representative h τ t H b]
  simp_rw [samplingFlip_eq_of_representative ed h τ t H]

theorem mem_samplingMoveEnumeration (ed : E→Finset V) (h : E→ℝ) (P : Finset E→ℝ)
    (hh : ∀ e,0≤h e) (m : Finset E) :
    m∈samplingMoveEnumeration ed h P↔InSamplingMoveList ed h P m := by
  classical
  have hm (s : Finset E) : s∈samplingSupportList P↔0<P s := by simp [samplingSupportList]
  have ht (τ : ℝ) (hτ : τ∈samplingThresholds h) : 0<τ := by
    rcases Finset.mem_insert.mp hτ with rfl|H
    · have hS : 0≤∑ e,h e := Finset.sum_nonneg (fun e _=>hh e)
      linarith only [hS]
    · exact (Finset.mem_filter.mp H).2
  have hF (τ : ℝ) (s t : Finset E) :
      m∈flipsAtSamplingThreshold ed h τ s t ↔
        ∃ C∈listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t),
          m=samplingComponentFlip ed h τ s t C ∨
          ∃ e,m=insertionMove ed (samplingComponentFlip ed h τ s t C) {e} := by
    unfold flipsAtSamplingThreshold samplingFlipPlusOne
    simp only [Finset.mem_biUnion,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨C,hC,HC|⟨e,he⟩⟩
      · exact ⟨C,hC,Or.inl HC⟩
      · exact ⟨C,hC,Or.inr ⟨e,he.symm⟩⟩
    · rintro ⟨C,hC,HC|⟨e,he⟩⟩
      · exact ⟨C,hC,Or.inl HC⟩
      · exact ⟨C,hC,Or.inr ⟨e,he.symm⟩⟩
  unfold samplingMoveEnumeration InSamplingMoveList
  simp only [Finset.mem_union,Finset.mem_biUnion,hm,Finset.mem_image,mem_samplingInsertionChoices]
  constructor
  · rintro ((HS|⟨s,hs,u,⟨hu,hM⟩,he⟩)|⟨s,hs,t,ht',τ,hτ,hM⟩)
    · exact Or.inl HS
    · exact Or.inr (Or.inl ⟨s,hs,u,hu,hM,he.symm⟩)
    · obtain ⟨c,hc,hm⟩ := (hF τ s t).mp hM
      exact Or.inr (Or.inr ⟨s,t,hs,ht',τ,ht τ hτ,c,hc,hm⟩)
  · rintro (HS|⟨s,hs,u,hu,hM,he⟩|⟨s,t,hs,ht',τ,hτ,c,hc,hM⟩)
    · exact Or.inl (Or.inl HS)
    · exact Or.inl (Or.inr ⟨s,hs,u,⟨hu,hM⟩,he.symm⟩)
    · obtain ⟨r,hr,_,hR⟩ := representative_high_threshold h hh τ hτ
      have HM := (hF τ s t).mpr ⟨c,hc,hM⟩
      rw [flipsAtSamplingThreshold_eq ed h τ r hR s t] at HM
      exact Or.inr ⟨s,hs,t,ht',r,hr,HM⟩

#print axioms representative_high_threshold
#print axioms mem_samplingMoveEnumeration
end
end FKS
