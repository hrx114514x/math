import Suite.MatroidV22RainbowActualAnchors
import Suite.MatroidV22RainbowDistinctAnchors
import Suite.MatroidV10SparseExpectedAccounting

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- A real large single-anchor family covers all but at most 5H+1 of
a client's ordinary neighborhood capacity. The proof uses the actual
two-for-one exchange and rank capacities of the residual slots. -/
theorem sparse_rainbow_actual_cross_degree
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (S : Finset E) (hS : commonRankIndependent r S)
    (x w q : E→ℝ) (hx : x∈commonRankSet r) (hw : ∀ e,0≤w e ∧ w e≤x e)
    (hq : ∀ e,0<q e)
    (hOpt : ∀ T,commonRankIndependent r T → rankLoad q T≤rankLoad q S)
    (f : E) (hf : f∈S) (A : Finset E) (anchor : E→C)
    (hFam : ∀ a∈A,a∉S ∧ q a=q f ∧
      sparseActualOrdinary part loc (anchor a,part (anchor a) f) ∧
      part (anchor a) a=part (anchor a) f ∧
      ∀ c,c≠anchor a → a∉actualRankClosure (r c) S)
    (hFeas : ∀ c T,(∀ a∈T,a∉actualRankClosure (r c) S) →
      rankLoad w T≤finiteContractRank (r c) S T)
    (k H : ℝ) (hK : (Fintype.card C:ℝ)=k)
    (hMass : k-4*H≤rankLoad w A)
    (a : E) (ha : a∈A)
    (hExc : (((Finset.univ : Finset C).filter (fun c =>
      ¬sparseActualOrdinary part loc (c,part c a))).card:ℝ)≤H) :
    rankLoad w (sparseOrdinaryNeighbors part (sparseActualOrdinary part loc) a\A)≤5*H+1 := by
  classical
  let ord := sparseActualOrdinary part loc
  let N := sparseOrdinaryNeighbors part ord
  let Ecut := (Finset.univ : Finset C).filter (fun c => ¬ord (c,part c a))
  let Same := A.filter (fun b => anchor b=anchor a)
  let Par (c : C) := A.filter (fun b => c≠anchor b ∧ finiteContractRank (r c) S {a,b}≤1)
  have hOrd (c : C) (b : B) (h : ord (c,b)) (T : Finset E) (hT : ∀ a∈T,part c a=b) :
      loc (c,b) T≤1 := (hm (c,b) (show T⊆Finset.univ.filter (fun e => part c e=b) from
        fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT a ha⟩)).trans h
  have hEq (b : E) (hb : b∈A) : realParallel (r (anchor b)) f b := by
    have hi := (hFam b hb).2.2.1
    have hpart (e : E) (he : e∈({f,b}:Finset E)) : part (anchor b) e=part (anchor b) f := by
      rcases Finset.mem_insert.mp he with rfl|he
      · rfl
      · rw [Finset.mem_singleton.mp he,(hFam b hb).2.2.2.1]
    exact ⟨hr.singleton _ _,hr.singleton _ _,
      (direct_sum_same_part_rank (part (anchor b)) (fun j => loc (anchor b,j))
        (r (anchor b)) (hR (anchor b)) (fun j => h0 (anchor b,j)) _ _ hpart).trans_le
        (hOrd _ _ hi _ hpart)⟩
  have hfree (b : E) (hb : b∈A) (c : C) (hc : c≠anchor b) :
      r c (insert b S)=r c S+1 := by
    have h := (hFam b hb).2.2.2.2 c hc
    have hne : r c (insert b S)≠r c S := fun h' => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
    have hlo := hr.mono c (Finset.subset_insert b S)
    have hhi := hr.step c S b
    omega
  have hNonloop (b : E) (hb : b∈A) (c : C) (hc : c≠anchor b) :
      finiteContractRank (r c) S {b}=1 := by
    unfold finiteContractRank
    rw [show ({b}:Finset E)∪S=insert b S by ext e; simp [or_comm],hfree b hb c hc]
    omega
  have hFeas' (c : C) (T : Finset E) (hT : ∀ e∈T,finiteContractRank (r c) S {e}=1) :
      rankLoad w T≤finiteContractRank (r c) S T := by
    apply hFeas c T
    intro e he hh
    have hC := (Finset.mem_filter.mp hh).2
    have h := hT e he
    unfold finiteContractRank at h
    rw [show ({e}:Finset E)∪S=insert e S by ext a; simp [or_comm],hC,Nat.sub_self] at h
    contradiction
  have hCapP (c : C) (hc : c≠anchor a) : rankLoad w (Par c)≤1 := by
    apply sparse_rank_load_retained_class r hr c S w hFeas' a (hNonloop a ha c hc)
    intro b hb
    obtain ⟨hb,hc',hr'⟩ := Finset.mem_filter.mp hb
    exact ⟨hNonloop b hb c hc',hr'⟩
  have hSame : rankLoad w Same≤1 := by
    have hSub : Same⊆sparseOrdinaryFiber part ord (anchor a) f := by
      intro b hb
      obtain ⟨hb,hj⟩ := Finset.mem_filter.mp hb
      exact (sparse_mem_ordinary_fiber part ord _ _ _).mpr
        ⟨(hFam a ha).2.2.1,hj ▸ (hFam b hb).2.2.2.1⟩
    exact (Finset.sum_le_sum (s := Same) (fun e _ => (hw e).2)).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => hx.1 e)).trans
        (sparse_ordinary_fiber_unit r part loc hR h0 ord hOrd x hx.2 _ _))
  let Xc := Ecut.erase (anchor a)
  have hCov : A⊆(N a∩A)∪Same∪Xc.biUnion Par := by
    intro b hb
    by_cases he : anchor b=anchor a
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,he⟩))
    have hne : a≠b := fun h => he (h ▸ rfl)
    obtain ⟨c,hc,hc',h⟩ := sparse_rainbow_distinct_anchors_meet r hr S hS q hOpt f a b hf
      (hFam a ha).1 (hFam b hb).1 hne (hFam a ha).2.1 (hq b)
      (anchor a) (anchor b) (Ne.symm he) (hEq a ha) (hEq b hb) (hfree a ha) (hfree b hb)
    by_cases ho : ord (c,part c a)
    · have h' := sparse_parallel_contracted_same_summand r hr part loc hR hm S c a b
        (hNonloop a ha c hc) (hNonloop b hb c hc') h
      have hb' : b∈N a := (sparse_mem_ordinary_neighbors part ord b a).mpr
        (Or.inr ⟨c,h'.symm,ho⟩)
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hb',hb⟩))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,
        Finset.mem_erase.mpr ⟨hc,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩⟩,
        Finset.mem_filter.mpr ⟨hb,hc',h⟩⟩)
  have hException : rankLoad w (Xc.biUnion Par)≤H := by
    calc
      _ ≤ ∑ c∈Xc,rankLoad w (Par c) := sparse_load_biUnion_le Xc Par w (fun e => (hw e).1)
      _ ≤ ∑ _∈Xc,(1:ℝ) := Finset.sum_le_sum (fun c hc => hCapP c (Finset.ne_of_mem_erase hc))
      _ = (Xc.card:ℝ) := by simp
      _ ≤ (Ecut.card:ℝ) := by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
      _ ≤ _ := hExc
  have hM := Finset.sum_le_sum_of_subset_of_nonneg hCov (fun e _ _ => (hw e).1)
  change rankLoad w A≤rankLoad w ((N a∩A)∪Same∪Xc.biUnion Par) at hM
  have hUnion1 := rank_load_union_le w (fun e => (hw e).1) ((N a∩A)∪Same) (Xc.biUnion Par)
  have hUnion2 := rank_load_union_le w (fun e => (hw e).1) (N a∩A) Same
  have hCap := (sparse_ordinary_contact_cap part ord loc r hr hR h0 hOrd w (fun e => (hw e).1)
    (fun c T => (Finset.sum_le_sum (s := T) (fun e _ => (hw e).2)).trans (hx.2 c T)) a).trans_eq hK
  have hPart : rankLoad w (N a\A)+rankLoad w (N a∩A)=rankLoad w (N a) := by
    have h := Finset.sum_sdiff (f := w) (show N a∩A⊆N a from Finset.inter_subset_left)
    have hEq : N a \ (N a∩A)=N a\A := by
      ext v
      simp only [Finset.mem_sdiff,Finset.mem_inter]
      tauto
    rw [hEq] at h
    exact h
  change rankLoad w (N a\A)≤5*H+1
  linarith only [hM,hUnion1,hUnion2,hMass,hSame,hException,hCap,hPart]

#print axioms sparse_rainbow_actual_cross_degree
end
end MatroidBounds
