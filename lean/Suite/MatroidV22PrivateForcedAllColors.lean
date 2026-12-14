import Suite.MatroidV22SparseClipPointwise
import Suite.MatroidV10SparseInsertionClip
import Suite.MatroidV10PrivateSimplification

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E I : Type} [Fintype E] [Fintype I] [DecidableEq E]

/-- Private Slots §6 forced loss, counted before taking minima. Each
prescribed label meets every candidate in A in some residual parallel
class. Independently prescribed labels choose distinct colors for
each fixed candidate, so all of those losses are genuinely additive. -/
theorem private_all_color_forced_clipping
    (r : I→Finset E→ℕ)
    (hm : ∀ i,∀ ⦃S T⦄,S⊆T → r i S≤r i T)
    (hs : ∀ i S T,r i (S∪T)+r i (S∩T)≤r i S+r i T)
    (hc : ∀ i S,r i S≤S.card)
    (x : E→ℝ) (hx : ∀ e,0≤x e) (hFeas : ∀ i S,rankLoad x S≤r i S)
    (L A : Finset E) (hL : ∀ i,r i L=L.card) (hxA : ∀ a∈A,0<x a)
    (hContacts : ∀ e∈L,∀ a∈A,∃ i,r i {e,a}≤1) :
    ∃ y : E→ℝ, (∀ a,0≤y a ∧ y a≤x a) ∧
      (∀ i S,rankLoad y S≤finiteContractRank (r i) L S) ∧
      (∑ a∈Finset.univ\A,(x a-y a))≤(L.card:ℝ)*((Fintype.card I:ℝ)-rankLoad x A) := by
  classical
  have h0 (i : I) : r i ∅=0 := by simpa using hc i ∅
  have hStep (i : I) (S : Finset E) (a : E) : r i (insert a S)≤r i S+1 := by
    have h := hs i S {a}
    have hh := hc i ({a}:Finset E)
    rw [show S∪({a}:Finset E)=insert a S by ext a; simp [or_comm]] at h
    simp only [Finset.card_singleton] at hh
    omega
  have hExist (i : I) : ∃ w : E→ℝ, (∀ a,0≤w a ∧ w a≤x a) ∧
      (∀ S,rankLoad w S≤finiteContractRank (r i) L S) ∧
      (∑ a : E,(x a-w a))≤L.card := by
    obtain ⟨w,hw,hW,hLoss⟩ := sparse_insertion_actual_rank_clipping
      (Finset.univ : Finset Unit) (fun _ => r i) (fun _ => ∅) (fun _ => L)
      (fun _ => hm i) (fun _ => hs i) (fun _ => hc i) x hx
      (fun _ S => by simpa [finiteContractRank,h0] using hFeas i S)
    refine ⟨w,hw,fun S => by simpa using hW () (Finset.mem_univ ()) S,?_⟩
    rw [Finset.sum_sub_distrib]
    simpa [rankLoad] using hLoss
  choose w hw using hExist
  let δ (i : I) (a : E) := x a-w i a
  have hδ (i : I) (a : E) : 0≤δ i a := sub_nonneg.mpr ((hw i).1 a).2
  have hxSingle (i : I) (a : E) (ha : a∈A) : r i {a}=1 := by
    have hl : x a≤r i {a} := by simpa [rankLoad] using hFeas i {a}
    have hp : 0<r i {a} := by exact_mod_cast (hxA a ha).trans_le hl
    have hh := hc i ({a}:Finset E)
    simp only [Finset.card_singleton] at hh
    omega
  have hLSingle (i : I) (e : E) (he : e∈L) : r i {e}=1 := by
    have hh := independent_rank_subsets (r i) (hc i) (hStep i) L {e}
      (Finset.singleton_subset_iff.mpr he) (hL i)
    simpa using hh
  have hZero (i : I) (e : E) (he : e∈L) (a : E) (ha : a∈A) (hPair : r i {e,a}≤1) : w i a=0 := by
    have hh := parallel_insert_rank_eq (r i) (hm i) (hs i) e a
      (hLSingle i e he) (hxSingle i a ha) hPair L
    rw [Finset.insert_eq_of_mem he] at hh
    have hR : finiteContractRank (r i) L {a}=0 := by
      unfold finiteContractRank
      rw [show ({a}:Finset E)∪L=insert a L by ext e; simp,← hh,Nat.sub_self]
    have hhW := (hw i).2.1 {a}
    rw [hR] at hhW
    exact le_antisymm (by simpa [rankLoad] using hhW) ((hw i).1 a).1
  have hOne (a : E) (ha : a∈A) : (L.card:ℝ)*x a≤∑ i : I,δ i a := by
    let col (e : {e // e∈L}) := (hContacts e.val e.property a ha).choose
    have hPar (e : {e // e∈L}) : r (col e) {e.val,a}≤1 :=
      (hContacts e.val e.property a ha).choose_spec
    have hInj : Function.Injective col := by
      intro e f h
      apply Subtype.ext
      apply Classical.byContradiction
      intro hne
      let j := col e
      have hf : r j {f.val,a}≤1 := by change r (col e) {f.val,a}≤1; rw [h]; exact hPar f
      have he := parallel_insert_rank_eq (r j) (hm j) (hs j) e.val a
        (hLSingle j e.val e.property) (hxSingle j a ha) (hPar e) {f.val}
      have hR : r j {e.val,f.val}≤1 := he.trans_le (by simpa only [Finset.pair_comm] using hf)
      have hInd := independent_rank_subsets (r j) (hc j) (hStep j) L {e.val,f.val}
        (Finset.insert_subset e.property (Finset.singleton_subset_iff.mpr f.property)) (hL j)
      rw [Finset.card_insert_of_not_mem (by simpa using hne),Finset.card_singleton] at hInd
      omega
    have hD0 (e : {e // e∈L}) : δ (col e) a=x a := by
      unfold δ
      rw [hZero (col e) e.val e.property a ha (hPar e),sub_zero]
    calc
      _ = ∑ e∈L.attach,δ (col e) a := by
        rw [Finset.sum_congr rfl (fun e _ => hD0 e),Finset.sum_const,nsmul_eq_mul,Finset.card_attach]
      _ = ∑ i∈L.attach.image col,δ i a :=
        (Finset.sum_image (f := fun i => δ i a) (fun _ _ _ _ he => hInj he)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hδ i a)
  have hInside : (L.card:ℝ)*rankLoad x A≤∑ i : I,∑ a∈A,δ i a := by
    unfold rankLoad
    rw [Finset.mul_sum,Finset.sum_comm]
    exact Finset.sum_le_sum (fun a ha => hOne a ha)
  obtain ⟨y,hy,hyW,hMerge⟩ := sparse_merge_clips_pointwise
    (Finset.univ : Finset I) x hx w (fun i _ => (hw i).1)
  refine ⟨y,hy,fun i S => (Finset.sum_le_sum (fun a _ => hyW i (Finset.mem_univ i) a)).trans
    ((hw i).2.1 S),?_⟩
  have hOut : (∑ a∈Finset.univ\A,(x a-y a))≤∑ i : I,∑ a∈Finset.univ\A,δ i a := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun a _ => hMerge a)
  have hTotal : (∑ i : I,∑ a : E,δ i a)≤(Fintype.card I:ℝ)*L.card := by
    calc
      _ ≤ ∑ _i : I,(L.card:ℝ) := Finset.sum_le_sum (fun i _ => (hw i).2.2)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  have hPart :
      (∑ i : I,∑ a∈A,δ i a)+(∑ i : I,∑ a∈Finset.univ\A,δ i a)=∑ i : I,∑ a : E,δ i a := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hd : Disjoint A ((Finset.univ : Finset E)\A) :=
      Finset.disjoint_left.mpr (fun a ha hb => (Finset.mem_sdiff.mp hb).2 ha)
    rw [← Finset.sum_union hd,show A∪((Finset.univ : Finset E)\A)=Finset.univ by ext a; simp]
  linarith only [hInside,hOut,hTotal,hPart,mul_sub (L.card:ℝ) (Fintype.card I:ℝ) (rankLoad x A)]

#print axioms private_all_color_forced_clipping
end
end MatroidBounds
