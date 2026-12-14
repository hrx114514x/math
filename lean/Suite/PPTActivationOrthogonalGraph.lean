import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
namespace PPTActivationOrthogonal
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def GraphWords (Q : Type) : ℕ→Type
  | 0=>Unit
  | n+1=>Q×GraphWords Q n

noncomputable instance graphWordsFintype (Q : Type) [Fintype Q] : (n : ℕ)→Fintype (GraphWords Q n)
  | 0=>inferInstanceAs (Fintype Unit)
  | n+1=>letI := graphWordsFintype Q n; inferInstanceAs (Fintype (Q×GraphWords Q n))

instance graphWordsDecEq (Q : Type) [DecidableEq Q] : (n : ℕ)→DecidableEq (GraphWords Q n)
  | 0=>inferInstanceAs (DecidableEq Unit)
  | n+1=>letI := graphWordsDecEq Q n; inferInstanceAs (DecidableEq (Q×GraphWords Q n))

theorem graphWords_card (Q : Type) [Fintype Q] (n : ℕ) :
    Fintype.card (GraphWords Q n)=Fintype.card Q^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Q×GraphWords Q n)=_
    rw [Fintype.card_prod,ih,pow_succ']
    
def graphWordAdjacency (e : Q→Q→Prop) : (n : ℕ)→GraphWords Q n→GraphWords Q n→Prop
  | 0,_,_=>False
  | n+1,q,r=>e q.1 r.1 ∨ graphWordAdjacency e n q.2 r.2

def DenseClique {W : Type} (e : W→W→Prop) (C : Finset W) : Prop :=
  ∀ x∈C,∀ y∈C,x≠y→e x y

def graphFiber {W : Type} [DecidableEq W] (S : Finset (Q×W)) (q : Q) : Finset W :=
  (S.filter (fun p=>p.1=q)).image Prod.snd

theorem mem_graphFiber {W : Type} [DecidableEq W] (S : Finset (Q×W)) (q : Q) (w : W) :
    w∈graphFiber S q ↔ (q,w)∈S := by
  simp [graphFiber,Finset.mem_image,Finset.mem_filter,Prod.exists,and_left_comm,and_assoc]

theorem graphFiber_sum {W : Type} [DecidableEq W] (S : Finset (Q×W)) :
    (∑ q,(graphFiber S q).card)=S.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro q _
  unfold graphFiber
  apply Finset.card_image_of_injOn
  intro x hx y hy hv
  exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hv

theorem graph_join_two_cliques {W : Type} [DecidableEq W]
    (e : Q→Q→Prop) (d : W→W→Prop) (q r : Q) (qr : q≠r)
    (ef : e q r) (eb : e r q) (S : Finset (Q×W)) (C D : Finset W)
    (cS : C⊆graphFiber S q) (dS : D⊆graphFiber S r)
    (cC : DenseClique d C) (dC : DenseClique d D) :
    ∃ Z⊆S, Z.card=C.card+D.card ∧
      DenseClique (fun x y=>e x.1 y.1∨d x.2 y.2) Z := by
  classical
  let lift (x : Q) : W↪Q×W := ⟨Prod.mk x,fun _ _ h=>congrArg Prod.snd h⟩
  let CC := C.map (lift q)
  let DD := D.map (lift r)
  have dis : Disjoint CC DD := by
    apply Finset.disjoint_left.mpr
    intro t tc td
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp tc
    obtain ⟨y,hy,eq⟩ := Finset.mem_map.mp td
    exact qr (congrArg Prod.fst eq.symm)
  refine ⟨CC∪DD,?_,?_,?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with ht|ht
    · obtain ⟨x,hx,e⟩ := Finset.mem_map.mp ht
      rw [←e]
      exact (mem_graphFiber S q x).mp (cS hx)
    · obtain ⟨x,hx,e⟩ := Finset.mem_map.mp ht
      rw [←e]
      exact (mem_graphFiber S r x).mp (dS hx)
  · rw [Finset.card_union_of_disjoint dis,Finset.card_map,Finset.card_map]
  · intro t ht s hs ne
    rcases Finset.mem_union.mp ht with ht|ht <;>
      rcases Finset.mem_union.mp hs with hs|hs <;>
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp ht <;>
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hs
    · exact Or.inr (cC a ha b hb (fun h=>ne (congrArg (lift q) h)))
    · exact Or.inl ef
    · exact Or.inl eb
    · exact Or.inr (dC a ha b hb (fun h=>ne (congrArg (lift r) h)))

theorem graph_words_no_clique_bound (e : Q→Q→Prop) (es : Symmetric e) (a : ℕ)
    (base : ∀ S : Finset Q,(∀ x∈S,∀ y∈S,x≠y→¬e x y)→S.card≤a)
    (n : ℕ) (S : Finset (GraphWords Q n))
    (no : ¬ ∃ C⊆S,C.card=2^n ∧ DenseClique (graphWordAdjacency e n) C) :
    S.card*Fintype.card Q≤n*a*(Fintype.card Q)^n := by
  classical
  induction n with
  | zero =>
    have z : S=∅ := by
      by_contra ne
      obtain ⟨x,h⟩ := Finset.nonempty_iff_ne_empty.mpr ne
      apply no
      refine ⟨{x},Finset.singleton_subset_iff.mpr h,by simp,?_⟩
      intro u hu v hv e
      have eu := Finset.mem_singleton.mp hu
      have ev := Finset.mem_singleton.mp hv
      exact False.elim (e (eu.trans ev.symm))
    simp [z]
  | succ n ih =>
    let W := GraphWords Q n
    change Finset (Q×W) at S
    let b := Fintype.card Q
    let f : Q→Finset W := graphFiber S
    let large := Finset.univ.filter (fun q : Q=>∃ C⊆f q,C.card=2^n ∧ DenseClique (graphWordAdjacency e n) C)
    have large_card : large.card≤a := by
      apply base
      intro q hq r hr ne er
      obtain ⟨C,cS,cc,cp⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨D,dS,dc,dp⟩ := (Finset.mem_filter.mp hr).2
      obtain ⟨Z,zS,zC,zP⟩:=graph_join_two_cliques e (graphWordAdjacency e n) q r ne er (es er) S C D cS dS cp dp
      exact no ⟨Z,zS,by rw [zC,cc,dc,pow_succ]; omega,zP⟩
    have bnd (q : Q) : (f q).card*b≤
        (if q∈large then b^n*b else 0)+n*a*b^n := by
      by_cases mem : q∈large
      · have card : (f q).card≤b^n := by
          rw [←graphWords_card Q n]
          exact Finset.card_le_univ _
        simpa only [if_pos mem] using
          (Nat.le_add_right_of_le (Nat.mul_le_mul_right b card) : (f q).card*b≤b^n*b+n*a*b^n)
      · have no0 : ¬∃ C⊆f q,C.card=2^n ∧ DenseClique (graphWordAdjacency e n) C := by
          intro h
          exact mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        simpa only [if_neg mem,zero_add] using ih (f q) no0
    have count : (∑ q : Q, (if q∈large then b^n*b else 0))=large.card*(b^n*b) := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Finset.filter_mem_eq_inter,Finset.univ_inter]
      rfl
    calc
      S.card*b = ∑ q,(f q).card*b := by
        rw [←Finset.sum_mul,graphFiber_sum S]
      _≤∑ q,((if q∈large then b^n*b else 0)+n*a*b^n) := Finset.sum_le_sum (fun q _=>bnd q)
      _=large.card*(b^n*b)+b*(n*a*b^n) := by
        simp only [Finset.sum_add_distrib,count,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,b]
        rfl
      _≤a*(b^n*b)+b*(n*a*b^n) := Nat.add_le_add_right (Nat.mul_le_mul_right _ large_card) _
      _=(n+1)*a*b^(n+1) := by rw [pow_succ]; ring

#print axioms graph_words_no_clique_bound
end
end PPTActivationOrthogonal
