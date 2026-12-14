import Suite.MatroidV22PrivateMonochromeBlocks
import Suite.MatroidV10PrivatePairDirections
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E C : Type} [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C]

/-- Produce the manuscript's n/3 directions as concrete, disjoint
one- or two-element supports respecting every actual tight row. -/
theorem private_monochrome_tangent_support_density
    (r : Finset E → ℕ) (h0 : r ∅=0)
    (hm : ∀ ⦃A B⦄,A⊆B → r A≤r B)
    (hs : ∀ A B,r (A∪B)+r (A∩B)≤r A+r B)
    (x : E → ℝ) (hBox : ∀ e,0≤x e ∧ x e≤1)
    (hx : ∀ A,rankLoad x A≤r A)
    (rc : C → Finset E → ℕ) (color : E → C)
    (hSplit : ∀ A,r A=∑ c,rc c (A.filter (fun e => color e=c)))
    (hFeas : ∀ c (A : Finset E),rankLoad x (A.filter (fun e => color e=c))≤rc c (A.filter (fun e => color e=c))) :
    ∃ D : Finset (Finset E), Set.PairwiseDisjoint (↑D : Set (Finset E)) id ∧
      ((Finset.univ : Finset E).filter (fun v => 0<x v ∧ x v<1)).card≤3*D.card ∧
      ∀ P∈D, (P.card=1 ∨ P.card=2) ∧
        (∀ v∈P,0<x v ∧ x v<1) ∧
        (∀ A,Tight x r A → Disjoint P A ∨ (P.card=2 ∧ P⊆A)) ∧
        (∀ u∈P,∀ v∈P,color u=color v) := by
  classical
  obtain ⟨n,B,hPart,hOut,hInner⟩ := private_actual_fractional_monochrome_tight_blocks r h0 hm hs x hBox hx rc color hSplit hFeas
  let live (v : E) := 0<x v ∧ x v<1
  let X (i : Fin (n+1)) := (B i).filter live
  have hDisX : ∀ i j : Fin (n+1),i≠j → Disjoint (X i) (X j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨k,hk,hUni⟩ := hPart v
    exact hij ((hUni i (Finset.mem_filter.mp hi).1).trans (hUni j (Finset.mem_filter.mp hj).1).symm)
  have hLive (i : Fin (n+1)) : ∃ P : Finset (Finset E),
      (∀ A∈P,A⊆X i ∧ (A.card=1 ∨ A.card=2) ∧ (A.card=1 → i=Fin.last n) ∧ (i=Fin.last n → A.card=1)) ∧
      Set.PairwiseDisjoint (↑P : Set (Finset E)) id ∧ (X i).card≤3*P.card := by
    by_cases hLast : i=Fin.last n
    · subst i
      refine ⟨(X (Fin.last n)).image singleton,?_,?_,?_⟩
      · intro A hA
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hA
        exact ⟨Finset.singleton_subset_iff.mpr hv,Or.inl (by simp),fun _ => rfl,fun _ => by simp⟩
      · intro A hA B hB hne
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hB
        have hne' : v≠u := fun h => hne (congrArg singleton h)
        change Disjoint ({v} : Finset E) {u}
        simp [Ne.symm hne']
      · rw [Finset.card_image_of_injective _ Finset.singleton_injective]
        omega
    · have hi : i.val<n := by
        have hle := i.isLt
        have hne : i.val≠n := fun h => hLast (Fin.ext h)
        omega
      let j : Fin n := ⟨i.val,hi⟩
      have hj : j.castSucc=i := Fin.ext rfl
      by_cases hn : (X i).Nonempty
      · have hSmall : 2≤(X i).card := (hInner j).2.1 (by rwa [hj])
        obtain ⟨P,hP,hP2,hDis,hCount⟩ := private_block_direction_density (X i) hSmall
        exact ⟨P,fun A hA => ⟨Finset.mem_powerset.mp (hP hA),Or.inr (hP2 A hA),
          fun h => by have he := hP2 A hA; omega, fun hh => (hLast hh).elim⟩,hDis,hCount⟩
      · have hEmpty : X i=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        exact ⟨∅,by simp,by simp,by simp [hEmpty]⟩
  choose P hP using hLive
  let D := (Finset.univ : Finset (Fin (n+1))).biUnion P
  have hPairs : Set.PairwiseDisjoint (Set.univ : Set (Fin (n+1))) P := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro A ha hb
    have hA := (hP i).1 A ha
    have hB := (hP j).1 A hb
    have hNon : A.Nonempty := Finset.card_pos.mp (by rcases hA.2.1 with h|h <;> omega)
    obtain ⟨a,ha⟩ := hNon
    exact (Finset.disjoint_left.mp (hDisX i j hij)) (hA.1 ha) (hB.1 ha)
  have hSet : (Finset.univ : Finset E).filter live =
      (Finset.univ : Finset (Fin (n+1))).biUnion X := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      obtain ⟨i,hi,_⟩ := hPart v
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,Finset.mem_filter.mpr ⟨hi,h⟩⟩
    · intro h
      obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp hv).2
  have hCardX : ((Finset.univ : Finset (Fin (n+1))).biUnion X).card = ∑ i,(X i).card := by
    simpa using (Finset.sum_biUnion (f := fun _ : E => (1:ℕ))
      (fun i _ j _ hne => hDisX i j hne))
  have hCardD : D.card=∑ i,(P i).card := by
    simpa [D] using (Finset.sum_biUnion (f := fun _ : Finset E => (1:ℕ))
      (fun i _ j _ hne => hPairs (Set.mem_univ i) (Set.mem_univ j) hne))
  refine ⟨D,?_,?_,?_⟩
  · intro A ha B hB hne
    obtain ⟨i,hi,hA⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j,hj,hB⟩ := Finset.mem_biUnion.mp hB
    by_cases h : i=j
    · subst j
      exact (hP i).2.1 hA hB hne
    · exact Finset.disjoint_left.mpr (fun v hv hv' =>
        (Finset.disjoint_left.mp (hDisX i j h)) ((hP i).1 A hA |>.1 hv) ((hP j).1 B hB |>.1 hv'))
  · rw [hSet,hCardX,hCardD,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (hP i).2.2)
  · intro A ha
    obtain ⟨i,hi,hA⟩ := Finset.mem_biUnion.mp ha
    have hs := (hP i).1 A hA
    have hSub : A⊆B i := hs.1.trans (Finset.filter_subset _ _)
    refine ⟨hs.2.1,fun v hv => (Finset.mem_filter.mp (hs.1 hv)).2,?_,?_⟩
    · intro T ht
      by_cases h : i=Fin.last n
      · subst i; exact Or.inl (Finset.disjoint_of_subset_left hSub (hOut T ht))
      · have hiLt : i.val<n := by
          have hLe := i.isLt
          have hn : i.val≠n := fun hn => h (Fin.ext hn)
          omega
        let j : Fin n := ⟨i.val,hiLt⟩
        have hj : j.castSucc=i := Fin.ext rfl
        have hRow := ((hInner j).1 T ht)
        rw [hj] at hRow
        rcases hRow with hRow|hRow
        · exact Or.inr ⟨hs.2.1.resolve_left (fun hOne => h (hs.2.2.1 hOne)),hSub.trans hRow⟩
        · exact Or.inl (Finset.disjoint_of_subset_left hSub hRow)
    · intro u hu v hv
      by_cases h : i=Fin.last n
      · subst i
        obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (hs.2.2.2 rfl)
        rw [ha] at hu hv
        rw [Finset.mem_singleton.mp hu,Finset.mem_singleton.mp hv]
      · have hiLt : i.val<n := by
          have hLe := i.isLt
          have hn : i.val≠n := fun hn => h (Fin.ext hn)
          omega
        let j : Fin n := ⟨i.val,hiLt⟩
        have hj : j.castSucc=i := Fin.ext rfl
        have hMono := (hInner j).2.2
        rw [hj] at hMono
        exact hMono u (hSub hu) v (hSub hv)

#print axioms private_monochrome_tangent_support_density
end
end MatroidBounds
