import Suite.MatroidV22SparseLinkObstruction
import Suite.MatroidV22SparseChainCone
import Suite.MatroidV22SparseFrugalInput

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E]

/-- Residual independence complex after selecting P, restricting to U,
and retaining the listed original forbidden edges. -/
def sparseResidualFaces (P U : Finset E) (edges : Finset (Finset E)) (S : Finset E) : Prop :=
  S⊆U ∧ ∀ A∈edges,¬A⊆P∪S

theorem sparse_residual_faces_down
    (P U A B : Finset E) (edges : Finset (Finset E)) (h : A⊆B) :
    sparseResidualFaces P U edges B → sparseResidualFaces P U edges A :=
  fun hb => ⟨h.trans hb.1,fun F hF hSub => hb.2 F hF
    (hSub.trans (Finset.union_subset_union Finset.Subset.rfl h))⟩

theorem sparse_trace_subset_union (P S A : Finset E) : A⊆P∪S ↔ A\P⊆S := by
  classical
  constructor
  · intro h e he
    exact (Finset.mem_union.mp (h (Finset.mem_sdiff.mp he).1)).resolve_left (Finset.mem_sdiff.mp he).2
  · intro h e he
    by_cases hP : e∈P
    · exact Finset.mem_union_left _ hP
    · exact Finset.mem_union_right _ (h (Finset.mem_sdiff.mpr ⟨he,hP⟩))

/-- A real obstruction produces a frugal dominating sequence. This is
the finite recursive proof: discard a singleton loop, delete a
forbidden trace if obstruction persists, or take its link and charge
exactly |trace|-1 to the obstruction degree. -/
theorem sparse_frugal_from_unfilled_cycle :
    ∀ fuel : ℕ,∀ P U : Finset E,∀ edges : Finset (Finset E),
      Disjoint P U → U.card+edges.card≤fuel →
      ∀ n z,sparseUnfilledCycle (sparseResidualFaces P U edges) n z →
      ∃ es : List (Finset E),∃ T : Finset E,
        T=es.foldl (·∪·) P ∧ P⊆T ∧ sparseFrugalFrom P es ∧
        (∀ A∈es,A∈edges) ∧ ((T\P).card≤n+es.length) ∧
        ∀ e∈U,e∉T → ∃ A∈edges,e∈A ∧ A.erase e⊆T := by
  classical
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro P U edges hPU hFuel n z hz
    by_cases hEligible : ∃ E₀∈edges,E₀⊆P∪U
    · obtain ⟨F,hF,hAvail⟩ := hEligible
      let B := F\P
      have hBU : B⊆U := (sparse_trace_subset_union P U F).mp hAvail
      have hNE : B.Nonempty := by
        by_contra h
        have hEmpty : B=∅ := Finset.not_nonempty_iff_eq_empty.mp h
        have hFP : F⊆P := by
          intro e he
          by_contra hn
          have hh : e∈B := Finset.mem_sdiff.mpr ⟨he,hn⟩
          rw [hEmpty] at hh
          exact Finset.not_mem_empty _ hh
        have hZ : z=0 := by
          funext S
          by_contra hS
          have ht := (hz.1 S hS).1
          exact ht.2 F hF (hFP.trans Finset.subset_union_left)
        exact hz.2.2 0 (fun S h => (h rfl).elim) (by rw [hZ,map_zero])
      by_cases hSingleton : B.card=1
      · obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hSingleton
        have hbU : b∈U := hBU (hb.symm ▸ Finset.mem_singleton_self b)
        let U' := U.erase b
        have hFaces : sparseResidualFaces P U edges=sparseResidualFaces P U' edges := by
          funext S
          apply propext
          constructor
          · intro hs
            refine ⟨?_,hs.2⟩
            intro e he
            apply Finset.mem_erase.mpr
            refine ⟨?_,hs.1 he⟩
            intro h
            have hBT : B⊆S := by rw [hb]; exact Finset.singleton_subset_iff.mpr (h ▸ he)
            exact hs.2 F hF ((sparse_trace_subset_union P S F).mpr hBT)
          · intro hs
            exact ⟨hs.1.trans (Finset.erase_subset _ _),hs.2⟩
        have hSmall : U'.card+edges.card<fuel := by
          change (U.erase b).card+edges.card<fuel
          rw [Finset.card_erase_of_mem hbU]
          have hh := Finset.card_pos.mpr ⟨b,hbU⟩
          omega
        obtain ⟨es,T,hT,hP,hFr,hEs,hN,hDom⟩ := ih _ hSmall P U' edges
          (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hPU) le_rfl n z (hFaces ▸ hz)
        refine ⟨es,T,hT,hP,hFr,hEs,hN,?_⟩
        intro e he hn
        by_cases h : e=b
        · subst e
          have hbF : b∈F := (Finset.mem_sdiff.mp (show b∈B from hb.symm ▸ Finset.mem_singleton_self b)).1
          refine ⟨F,hF,hbF,?_⟩
          intro a ha
          apply hP
          apply Classical.byContradiction
          intro hNp
          have hh : a∈B := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp ha).2,hNp⟩
          rw [hb] at hh
          exact (Finset.mem_erase.mp ha).1 (Finset.mem_singleton.mp hh)
        · exact hDom e (Finset.mem_erase.mpr ⟨h,he⟩) hn
      · let E' := edges.filter (fun A => A\P≠B)
        have hE'sub : E'⊆edges := Finset.filter_subset _ _
        have hE'strict : E'⊂edges := Finset.ssubset_iff_subset_ne.mpr
          ⟨hE'sub,fun heq => by
            have hb : F∈E' := heq.symm ▸ hF
            have hn : F\P≠B := (Finset.mem_filter.mp hb).2
            exact hn rfl⟩
        have hE'small : E'.card<edges.card := Finset.card_lt_card hE'strict
        have hValid (S : Finset E) :
            sparseResidualFaces P U edges S ↔ sparseResidualFaces P U E' S ∧ ¬B⊆S := by
          constructor
          · intro hs
            exact ⟨⟨hs.1,fun A hA => hs.2 A (hE'sub hA)⟩,fun h =>
              hs.2 F hF ((sparse_trace_subset_union P S F).mpr h)⟩
          · intro ⟨hs,hB⟩
            refine ⟨hs.1,fun A ha hh => ?_⟩
            by_cases h : A\P=B
            · exact hB (h ▸ (sparse_trace_subset_union P S A).mp hh)
            · exact hs.2 A (Finset.mem_filter.mpr ⟨ha,h⟩) hh
        rcases sparse_deletion_link_obstruction (sparseResidualFaces P U edges)
          (sparseResidualFaces P U E') (fun A B h => sparse_residual_faces_down P U A B E' h)
          B hValid n z hz with hDel|⟨m,q,hm,hLink⟩
        · obtain ⟨es,T,hT,hP,hFr,hEs,hN,hDom⟩ := ih (U.card+E'.card) (by omega)
            P U E' hPU le_rfl n z hDel
          exact ⟨es,T,hT,hP,hFr,fun A ha => hE'sub (hEs A ha),hN,fun e he h =>
            by obtain ⟨A,ha,hA,hB⟩ := hDom e he h; exact ⟨A,hE'sub ha,hA,hB⟩⟩
        · let P' := P∪B
          let U' := U\B
          have hP' : P'=P∪F := by
            ext e
            simp only [P',B,Finset.mem_union,Finset.mem_sdiff]
            tauto
          have hDis' : Disjoint P' U' := by
            rw [Finset.disjoint_left]
            intro e hP hU
            rcases Finset.mem_union.mp hP with h|h
            · exact (Finset.disjoint_left.mp hPU) h (Finset.mem_sdiff.mp hU).1
            · exact (Finset.mem_sdiff.mp hU).2 h
          have hLinkEq : (fun T => Disjoint T B ∧ sparseResidualFaces P U E' (T∪B)) =
              sparseResidualFaces P' U' E' := by
            funext T
            apply propext
            have he : P∪(T∪B)=P'∪T := by unfold P'; ac_rfl
            constructor
            · intro ⟨hd,hV⟩
              refine ⟨?_,fun A hA hSu => hV.2 A hA (he.symm ▸ hSu)⟩
              intro e heT
              exact Finset.mem_sdiff.mpr ⟨hV.1 (Finset.mem_union_left _ heT),
                fun h => (Finset.disjoint_left.mp hd) heT h⟩
            · intro hV
              refine ⟨Finset.disjoint_left.mpr (fun e heT heB => (Finset.mem_sdiff.mp (hV.1 heT)).2 heB),
                ⟨?_,fun A hA hSu => hV.2 A hA (he ▸ hSu)⟩⟩
              intro e heT
              exact (Finset.mem_union.mp heT).elim (fun he => (Finset.mem_sdiff.mp (hV.1 he)).1) (fun h => hBU h)
          have hU' : U'.card≤U.card := Finset.card_le_card Finset.sdiff_subset
          obtain ⟨es,T,hT,hPT,hFr,hEs,hN,hDom⟩ := ih (U'.card+E'.card) (by omega)
            P' U' E' hDis' le_rfl m q (hLinkEq ▸ hLink)
          have h2 : 2≤B.card := by
            have hp := Finset.card_pos.mpr hNE
            omega
          have hAdd : (T\P).card=B.card+(T\P').card := by
            have hEq : B∪(T\P')=T\P := by
              ext e
              simp only [P',B,Finset.mem_union,Finset.mem_sdiff]
              have hBp : e∈F → e∉P → e∈T := fun hf hp => hPT (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hf,hp⟩))
              tauto
            have hd : Disjoint B (T\P') := by
              rw [Finset.disjoint_left]
              exact fun e he hT => (Finset.mem_sdiff.mp hT).2 (Finset.mem_union_right _ he)
            rw [← hEq,Finset.card_union_of_disjoint hd]
          refine ⟨F::es,T,?_,(Finset.subset_union_left : P⊆P').trans hPT,?_,?_,?_,?_⟩
          · simpa only [List.foldl_cons,hP'] using hT
          · exact ⟨h2,hP' ▸ hFr⟩
          · intro A hA
            simp only [List.mem_cons] at hA
            exact hA.elim (fun h => h.symm ▸ hF) (fun h => hE'sub (hEs A h))
          · rw [hAdd,List.length_cons]; omega
          · intro e he hn
            have heU' : e∈U' := Finset.mem_sdiff.mpr ⟨he,fun hb => hn (hPT (Finset.mem_union_right _ hb))⟩
            obtain ⟨A,ha,hA,hErase⟩ := hDom e heU' hn
            exact ⟨A,hE'sub ha,hA,hErase⟩
    · have hNo (A : Finset E) (hA : A∈edges) : ¬A⊆P∪U := fun hn => hEligible ⟨A,hA,hn⟩
      have hSimple (S : Finset E) : sparseResidualFaces P U edges S ↔ S⊆U := by
        exact ⟨And.left,fun h => ⟨h,fun A hA hh => hNo A hA
          (hh.trans (Finset.union_subset_union Finset.Subset.rfl h))⟩⟩
      by_cases hU : U.Nonempty
      · obtain ⟨a,ha⟩ := hU
        exfalso
        exact sparse_cone_no_obstruction (sparseResidualFaces P U edges) a (fun S hs =>
          (hSimple _).mpr (Finset.insert_subset ha ((hSimple _).mp hs))) n z hz
      · refine ⟨[],P,rfl,Finset.Subset.rfl,by trivial,by simp, by simp,?_⟩
        intro a ha
        exact (hU ⟨a,ha⟩).elim

#print axioms sparse_frugal_from_unfilled_cycle
end
end MatroidBounds
