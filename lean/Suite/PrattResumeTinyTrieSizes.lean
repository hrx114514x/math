import Suite.PrattResumeTinyTrieActual

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

def prattWordTailPrefixes (h : ℕ) (w : List ℕ) : Finset (List ℕ) :=
  (Finset.Ioc (w.length-h) w.length).image w.take

private theorem wordTailPrefix_card (h : ℕ) (w : List ℕ) (hh : h≤w.length) :
    (prattWordTailPrefixes h w).card=h := by
  unfold prattWordTailPrefixes
  rw [Finset.card_image_of_injOn]
  · rw [Nat.card_Ioc]
    omega
  · intro a ha b hb E
    have Ha := (Finset.mem_Ioc.mp ha).2
    have Hb := (Finset.mem_Ioc.mp hb).2
    have H := congrArg List.length E
    rwa [List.length_take,Nat.min_eq_left Ha,List.length_take,Nat.min_eq_left Hb] at H

private theorem all_prefixes_finite (w p : List ℕ) (hp : p≠[]) (hP : p <+: w) :
    p∈(Finset.Ioc 0 w.length).image w.take := by
  obtain ⟨t,ht⟩ := hP
  have H := congrArg List.length ht
  rw [List.length_append] at H
  refine Finset.mem_image.mpr ⟨p.length,Finset.mem_Ioc.mpr ⟨List.length_pos_iff.mpr hp,by omega⟩,?_⟩
  rw [←ht,List.take_left]

/-- The exact canonical shape has at most n*k nonroot vertices, and
    distinct first ancestors force h completely disjoint postfrontier
    prefixes per selected path. -/
theorem pratt_tiny_canonical_size_bounds (P : ℕ→Bool) (q n k h : ℕ)
    (S : Finset (List ℕ)) (l : List (List ℕ))
    (hl : l∈prattDistinctWords (prattTinyWordFirst P q) k S) (hk : 0<k)
    (hLen : ∀ w∈S,w.length≤n)
    (hNon : ∀ w∈S,w≠[])
    (hTail : ∀ w∈S,h≤w.length)
    (hFront : ∀ w∈S,∃ r,
      prattTinyWordFirst P q (w.take (w.length-h))=some r) :
    let T := prattBuildTrie n l.toFinset
    h*k≤T.shape.nodes ∧ T.shape.nodes≤n*k ∧ T.shape.leaves=k := by
  classical
  have hF (w : List ℕ) (hw : w∈S) : ∃ r,prattTinyWordFirst P q w=some r := by
    obtain ⟨r,hr⟩:=hFront w hw
    exact ⟨r,pratt_tiny_first_prefix P q _ _ _ (List.take_prefix _ _) hr⟩
  have HC := pratt_tiny_tuple_canonical_shape P q n k S l hl hk hLen hNon hF
  dsimp only at HC ⊢
  let T := prattBuildTrie n l.toFinset
  let W := l.toFinset
  have hN : T≠.empty := by
    intro E
    have H := HC.2.1
    change T.shape.leaves=k at H
    simp [E,PrattLabelledForest.shape,PlaneForest.leaves] at H
    omega
  have HE : T.leafWords=W := by
    have H := HC.1
    change T.rootWords=W at H
    rwa [PrattLabelledForest.rootWords,if_neg hN] at H
  obtain ⟨hL,hS,hP⟩:=(pratt_mem_distinct_words _ _ _ _).mp hl
  have hND : l.Nodup := hP.imp (fun h E=>h (congrArg _ E))
  have hInj := List.inj_on_of_nodup_map (List.pairwise_map.mpr hP :
    (l.map (prattTinyWordFirst P q)).Nodup)
  have hW (w : List ℕ) (hw : w∈W) : w∈S:=hS _ (List.mem_toFinset.mp hw)
  have hWC : W.card=k := by simpa [W,hL] using List.toFinset_card_of_nodup hND
  have hSub (w : List ℕ) (hw : w∈W) : prattWordTailPrefixes h w ⊆ T.prefixWords := by
    intro p hp
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
    have hi' := Finset.mem_Ioc.mp hi
    apply (T.prefix_words_exact _).mpr
    exact ⟨by
      intro E
      have H := congrArg List.length E
      rw [List.length_take,Nat.min_eq_left hi'.2,List.length_nil] at H
      omega,
      w,HE.symm ▸ hw,List.take_prefix _ _⟩
  have hDisj (u : List ℕ) (hu : u∈W) (v : List ℕ) (hv : v∈W) (hne : u≠v) :
      Disjoint (prattWordTailPrefixes h u) (prattWordTailPrefixes h v) := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hp
    obtain ⟨j,hj,he'⟩:=Finset.mem_image.mp hp'
    have hI := (Finset.mem_Ioc.mp hi).1.le
    have hJ := (Finset.mem_Ioc.mp hj).1.le
    have hpre (w : List ℕ) (s : ℕ) (hs : w.length-h≤s) : w.take (w.length-h) <+: w.take s := by
      have H : (w.take s).take (w.length-h)=w.take (w.length-h) := by
        rw [List.take_take,Nat.min_eq_left hs]
      exact H ▸ List.take_prefix _ _
    obtain ⟨a,ha⟩:=hFront u (hW u hu)
    obtain ⟨b,hb⟩:=hFront v (hW v hv)
    have Ha := pratt_tiny_first_prefix P q a _ _ (hpre u i hI) ha
    have Hb := pratt_tiny_first_prefix P q b _ _ (hpre v j hJ) hb
    rw [he] at Ha
    rw [he'] at Hb
    have Hab : a=b := Option.some.inj (Ha.symm.trans Hb)
    have Hu := pratt_tiny_first_prefix P q a _ _ (List.take_prefix _ u) ha
    have Hv := pratt_tiny_first_prefix P q b _ _ (List.take_prefix _ v) hb
    exact hne (hInj (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv) (by rw [Hu,Hv,Hab]))
  have Hlow : h*k≤T.prefixWords.card := by
    have HD := Finset.card_biUnion hDisj
    rw [Finset.sum_congr rfl (fun w hw=>wordTailPrefix_card h w (hTail w (hW w hw)))] at HD
    simp only [Finset.sum_const,nsmul_eq_mul,hWC] at HD
    have H : (W.biUnion (prattWordTailPrefixes h)).card≤T.prefixWords.card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr hSub)
    rw [HD] at H
    change k*h≤T.prefixWords.card at H
    exact (Nat.mul_comm h k).le.trans H
  have Hup : T.prefixWords.card≤n*k := by
    have HS : T.prefixWords⊆W.biUnion (prattWordTailPrefixes n) := by
      intro p hp
      obtain ⟨hpn,w,hw,hpre⟩:=(T.prefix_words_exact p).mp hp
      have hwW := HE ▸ hw
      have hwl := hLen w (hW w hwW)
      have H := all_prefixes_finite w p hpn hpre
      exact Finset.mem_biUnion.mpr ⟨w,hwW,by simpa [prattWordTailPrefixes,Nat.sub_eq_zero_of_le hwl] using H⟩
    calc
      _ ≤ (W.biUnion (prattWordTailPrefixes n)).card := Finset.card_le_card HS
      _ ≤ ∑ w∈W,(prattWordTailPrefixes n w).card := Finset.card_biUnion_le
      _ ≤ ∑ w∈W,n := by
        apply Finset.sum_le_sum
        intro w hw
        have H := Finset.card_image_le (s:=Finset.Ioc (w.length-n) w.length) (f:=w.take)
        unfold prattWordTailPrefixes
        rw [Nat.card_Ioc] at H
        exact H.trans (hLen w (hW w hw) |> le_trans (Nat.sub_le _ _))
      _ = _ := by simp [hWC,Nat.mul_comm]
  exact ⟨Hlow.trans_eq HC.2.2,HC.2.2 ▸ Hup,HC.2.1⟩

#print axioms pratt_tiny_canonical_size_bounds
end
end Pratt
