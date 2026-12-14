import Suite.PrattResumePlaneTreeRuns
import Mathlib.Data.Finset.Sort

namespace Pratt
noncomputable section
set_option maxHeartbeats 1600000

inductive PrattLabelledForest where
  | empty
  | branch (mult : ℕ) (children siblings : PrattLabelledForest)
deriving DecidableEq

def PrattLabelledForest.shape : PrattLabelledForest→PlaneForest
  | .empty => .empty
  | .branch _ a b => .branch a.shape b.shape

def PrattLabelledForest.leafWords : PrattLabelledForest→Finset (List ℕ)
  | .empty => ∅
  | .branch m a b =>
    (if a=.empty then ({[m]} : Finset (List ℕ)) else a.leafWords.image (List.cons m)) ∪ b.leafWords

def PrattLabelledForest.rootWords (F : PrattLabelledForest) : Finset (List ℕ) :=
  if F=.empty then {[]} else F.leafWords

def prattTrieGroup (W : Finset (List ℕ)) (m : ℕ) : Finset (List ℕ) :=
  (W.filter (fun a=>a.head?=some m)).image List.tail

def prattTrieHeads (W : Finset (List ℕ)) : Finset ℕ :=
  (W.filter (fun a=>a≠[])).image (fun a=>a.head?.getD 0)

def prattTrieFold (F : ℕ→PrattLabelledForest) : List ℕ→PrattLabelledForest
  | [] => .empty
  | m::ms => .branch m (F m) (prattTrieFold F ms)

def prattBuildTrie : ℕ→Finset (List ℕ)→PrattLabelledForest
  | 0,_ => .empty
  | n+1,W => prattTrieFold (fun m=>prattBuildTrie n (prattTrieGroup W m))
      ((prattTrieHeads W).sort (·≤·))

def prattPrefixFree (W : Finset (List ℕ)) : Prop :=
  ∀ a∈W,∀ b∈W,a <+: b→a=b

private theorem cons_mem_if_head (W : Finset (List ℕ)) (m : ℕ) :
    ∀ w∈prattTrieGroup W m,m::w∈W := by
  intro w hw
  unfold prattTrieGroup at hw
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hw
  obtain ⟨hl,hH⟩:=Finset.mem_filter.mp hl
  cases l with
  | nil => simp at hH
  | cons z l =>
    simp only [List.head?_cons,Option.some.injEq] at hH
    subst z
    exact hl

private theorem prattTrieGroup_prefixFree (W : Finset (List ℕ)) (m : ℕ)
    (h : prattPrefixFree W) : prattPrefixFree (prattTrieGroup W m) := by
  intro a ha b hb hab
  have HAB : m::a <+: m::b := by
    obtain ⟨t,E⟩ := hab
    refine ⟨t,?_⟩
    simp [E]
  exact (List.cons.inj (h _ (cons_mem_if_head _ _ a ha) _ (cons_mem_if_head _ _ b hb) HAB)).2

private theorem mem_heads_iff (W : Finset (List ℕ)) (m : ℕ) :
    m∈prattTrieHeads W ↔ (prattTrieGroup W m).Nonempty := by
  constructor
  · intro h
    obtain ⟨l,hl,E⟩:=Finset.mem_image.mp h
    obtain ⟨hl,hn⟩:=Finset.mem_filter.mp hl
    cases l with
    | nil => contradiction
    | cons b l =>
      have H : b=m := E
      subst b
      exact ⟨l,Finset.mem_image.mpr ⟨m::l,Finset.mem_filter.mpr ⟨hl,rfl⟩,rfl⟩⟩
  · rintro ⟨l,hl⟩
    exact Finset.mem_image.mpr ⟨m::l,Finset.mem_filter.mpr ⟨cons_mem_if_head _ _ l hl,by simp⟩,rfl⟩

private theorem trieFold_empty (F : ℕ→PrattLabelledForest) (M : List ℕ) :
    prattTrieFold F M=.empty ↔ M=[] := by
  cases M <;> simp [prattTrieFold]

private theorem trieFold_members (F : ℕ→PrattLabelledForest) (M : List ℕ) (w : List ℕ) :
    w∈(prattTrieFold F M).leafWords ↔
      ∃ m∈M,∃ a∈(F m).rootWords,m::a=w := by
  induction M with
  | nil => simp [prattTrieFold,PrattLabelledForest.leafWords]
  | cons m L ih =>
    have hBranch :
      (if F m = .empty then ({[m]} : Finset (List ℕ))
        else (F m).leafWords.image (List.cons m))=((F m).rootWords).image (List.cons m) := by
      unfold PrattLabelledForest.rootWords
      split <;> simp
    simp only [prattTrieFold,PrattLabelledForest.leafWords,hBranch,Finset.mem_union,Finset.mem_image,ih,List.mem_cons]
    constructor
    · rintro (⟨a,ha,rfl⟩|⟨x,hx,a,ha,rfl⟩)
      · exact ⟨m,Or.inl rfl,a,ha,rfl⟩
      · exact ⟨x,Or.inr hx,a,ha,rfl⟩
    · rintro ⟨x,(rfl|hx),a,ha,rfl⟩
      · exact Or.inl ⟨a,ha,rfl⟩
      · exact Or.inr ⟨x,hx,a,ha,rfl⟩

/-- The canonical sorted multiplier trie decodes exactly the original
    prefix-free leaf words; construction does not assume a ready-made
    tree or disjoint paths. -/
theorem pratt_build_trie_exact (n : ℕ) (W : Finset (List ℕ)) (hW : W.Nonempty)
    (hLen : ∀ w∈W,w.length≤n) (hPrefix : prattPrefixFree W) :
    (prattBuildTrie n W).rootWords=W := by
  induction n generalizing W with
  | zero =>
    have E (w : List ℕ) (hw : w∈W) : w=[] :=
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hLen w hw))
    obtain ⟨w,hw⟩:=hW
    have Hempty : []∈W := E w hw ▸ hw
    ext z
    simp only [prattBuildTrie,PrattLabelledForest.rootWords,if_true,Finset.mem_singleton]
    exact ⟨fun hz=>hz ▸ Hempty,E z⟩
  | succ n ih =>
    by_cases hE : []∈W
    · have E : W={[]} := by
        ext w
        exact ⟨fun hw=>Finset.mem_singleton.mpr (hPrefix [] hE w hw List.nil_prefix).symm,
          fun hw=>by simpa [Finset.mem_singleton.mp hw] using hE⟩
      subst W
      have E : prattTrieHeads ({[]} : Finset (List ℕ))=∅ := by
        unfold prattTrieHeads
        have H : ({[]} : Finset (List ℕ)).filter (fun a=>a≠[]) = ∅ := by ext a; simp
        rw [H,Finset.image_empty]
      simp [prattBuildTrie,E,prattTrieFold,PrattLabelledForest.rootWords]
    · have HE : (prattTrieHeads W).Nonempty := by
        obtain ⟨w,hw⟩:=hW
        exact ⟨_,Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,fun E=>hE (E ▸ hw)⟩,rfl⟩⟩
      have Hne : prattBuildTrie (n+1) W≠.empty := by
        simp only [prattBuildTrie,ne_eq,trieFold_empty]
        intro E
        obtain ⟨m,hm⟩:=HE
        have H := (Finset.mem_sort (fun a b : ℕ=>a≤b)).mpr hm
        simp [E] at H
      ext w
      rw [PrattLabelledForest.rootWords,if_neg Hne,prattBuildTrie,trieFold_members]
      have hChild (m : ℕ) (hm : m∈prattTrieHeads W) :
          (prattBuildTrie n (prattTrieGroup W m)).rootWords=prattTrieGroup W m := by
        apply ih _ ((mem_heads_iff _ _).mp hm) _ (prattTrieGroup_prefixFree _ _ hPrefix)
        intro a ha
        have H := hLen _ (cons_mem_if_head _ _ a ha)
        simp only [List.length_cons] at H
        omega
      constructor
      · rintro ⟨m,hm,a,ha,rfl⟩
        rw [Finset.mem_sort] at hm
        rw [hChild m hm] at ha
        exact cons_mem_if_head _ _ _ ha
      · intro hw
        cases w with
        | nil => contradiction
        | cons m w =>
          have hwG : w∈prattTrieGroup W m :=
            Finset.mem_image.mpr ⟨m::w,Finset.mem_filter.mpr ⟨hw,rfl⟩,rfl⟩
          have hm := (mem_heads_iff W m).mpr ⟨w,hwG⟩
          exact ⟨m,(Finset.mem_sort (fun a b : ℕ=>a≤b)).mpr hm,w,by rwa [hChild m hm],rfl⟩

#print axioms pratt_build_trie_exact
end
end Pratt
