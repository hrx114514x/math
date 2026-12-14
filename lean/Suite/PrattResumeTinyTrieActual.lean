import Suite.PrattResumeTriePrefixes
import Suite.PrattResumeActualRouteWords
import Suite.PrattResumeDistinctTupleEncoding

namespace Pratt
noncomputable section
set_option maxHeartbeats 900000

def prattPrimeWordVertices (q : ℕ) (w : List ℕ) : List ℕ :=
  (primePathTrace q w).reverse++[readPrimePath q w]

theorem pratt_prime_word_prefix (q : ℕ) (a b : List ℕ) (h : a <+: b) :
    prattPrimeWordVertices q a <+: prattPrimeWordVertices q b := by
  obtain ⟨c,E⟩:=h
  rw [←E]
  obtain ⟨t,Et⟩ := List.head?_eq_some_iff.mp (primePathTrace_root (readPrimePath q a) c)
  refine ⟨t,?_⟩
  unfold prattPrimeWordVertices
  rw [primePathTrace_append,readPrimePath_append,List.reverse_append]
  simp only [List.append_assoc]
  rw [Et]
  rfl

def prattTinyWordFirst (P : ℕ→Bool) (q : ℕ) (w : List ℕ) : Option ℕ :=
  (prattPrimeWordVertices q w).find? P

theorem pratt_tiny_first_prefix (P : ℕ→Bool) (q r : ℕ) (a b : List ℕ) (h : a <+: b)
    (ha : prattTinyWordFirst P q a=some r) : prattTinyWordFirst P q b=some r := by
  obtain ⟨t,Et⟩:=pratt_prime_word_prefix q a b h
  unfold prattTinyWordFirst at *
  rw [←Et,List.find?_append,ha]
  rfl

/-- Different first-frontier ancestors make the k chosen terminal words
    prefix-free, so their canonical trie has exactly k leaves. -/
theorem pratt_tiny_tuple_canonical_shape (P : ℕ→Bool) (q n k : ℕ)
    (S : Finset (List ℕ)) (l : List (List ℕ))
    (hl : l∈prattDistinctWords (prattTinyWordFirst P q) k S) (hk : 0<k)
    (hLen : ∀ w∈S,w.length≤n)
    (hNon : ∀ w∈S,w≠[])
    (hFront : ∀ w∈S,∃ r,prattTinyWordFirst P q w=some r) :
    let W := l.toFinset
    let T := prattBuildTrie n W
    T.rootWords=W ∧ T.shape.leaves=k ∧ T.prefixWords.card=T.shape.nodes := by
  classical
  obtain ⟨hL,hS,hP⟩:=(pratt_mem_distinct_words _ _ _ _).mp hl
  have hND : l.Nodup := by
    refine hP.imp ?_
    intro a b H E
    exact H (congrArg _ E)
  let W := l.toFinset
  have hWS (w : List ℕ) (hw : w∈W) : w∈S := hS w (List.mem_toFinset.mp hw)
  have hWI : (W.card)=k := by
    simpa [W,hL] using List.toFinset_card_of_nodup hND
  have hW : W.Nonempty := Finset.card_pos.mp (by rw [hWI]; exact hk)
  have hWl : ∀ w∈W,w.length≤n := fun w hw=>hLen w (hWS w hw)
  have hWn : []∉W := fun H=>hNon [] (hWS [] H) rfl
  have hPF : prattPrefixFree W := by
    intro a ha b hb H
    obtain ⟨r,hr⟩:=hFront a (hWS a ha)
    have Hr := pratt_tiny_first_prefix P q r a b H hr
    have Hl : (l.map (prattTinyWordFirst P q)).Nodup :=
      List.pairwise_map.mpr hP
    exact List.inj_on_of_nodup_map Hl (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) (hr.trans Hr.symm)
  exact ⟨pratt_build_trie_exact n W hW hWl hPF,
    (pratt_canonical_trie_exact_leaf_count n W hW hWn hWl hPF).trans hWI,
    (prattBuildTrie n W).prefix_card (pratt_canonical_trie_distinct n W)⟩

#print axioms pratt_tiny_tuple_canonical_shape
end
end Pratt
