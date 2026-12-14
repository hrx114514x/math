import Suite.MatroidV22SparseLiteralAssignment
import Suite.MatroidV10SlotCapacity

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C : Type} [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C]

/-- Actual same-color parallel-class atlas of P-contraction, retaining
one slot exactly in the colors in which the label is not blocked. -/
theorem sparse_literal_residual_slot_atlas
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r) (P : Finset E)
    (z : E→ℝ) (hFeas : ∀ c S,(∀ e∈S,finiteContractRank (r c) P {e}=1) →
      rankLoad z S≤finiteContractRank (r c) P S) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (ed : E→Finset V) (color : V→C),
      (∀ e c,(∃! v,v∈ed e ∧ color v=c) ↔ finiteContractRank (r c) P {e}=1) ∧
      (∀ e,(ed e).card=(Finset.univ.filter (fun c => finiteContractRank (r c) P {e}=1)).card) ∧
      (∀ e f c,(∃ v,v∈ed e ∧ v∈ed f ∧ color v=c) ↔
        finiteContractRank (r c) P {e}=1 ∧ finiteContractRank (r c) P {f}=1 ∧
        finiteContractRank (r c) P {e,f}≤1) ∧
      ∀ v,rankLoad z (Finset.univ.filter (fun e => v∈ed e))≤1 := by
  classical
  let rel (c : C) := contractedParallel (r c) P (hr.mono c) (hr.submod c)
  let V := Sigma (fun c => Quotient (rel c))
  letI : Fintype V := Fintype.ofFinite V
  let ed (e : E) : Finset V := Finset.univ.filter
    (fun v => ∃ h : r v.1 (insert e P)=r v.1 P+1,Quotient.mk (rel v.1) ⟨e,h⟩=v.2)
  let color (v : V) := v.1
  have hFree (e : E) (c : C) :
      finiteContractRank (r c) P {e}=1 ↔ r c (insert e P)=r c P+1 := by
    unfold finiteContractRank
    rw [show ({e}:Finset E)∪P=insert e P by ext a; simp]
    omega
  have hMem (e : E) (c : C) (v : Quotient (rel c)) :
      (⟨c,v⟩:V)∈ed e ↔ ∃ h : r c (insert e P)=r c P+1,Quotient.mk (rel c) ⟨e,h⟩=v := by
    simp [ed]
  have hMatched (e : E) (c : C) : (∃! v,v∈ed e ∧ color v=c) ↔
      finiteContractRank (r c) P {e}=1 := by
    rw [hFree]
    constructor
    · rintro ⟨⟨d,v⟩,⟨hmem,hc⟩,_⟩
      change d=c at hc
      subst d
      exact ((hMem e c v).mp hmem).choose
    · intro h
      refine ⟨⟨c,Quotient.mk (rel c) ⟨e,h⟩⟩,⟨(hMem _ _ _).mpr ⟨h,rfl⟩,rfl⟩,?_⟩
      rintro ⟨d,v⟩ ⟨hmem,hc⟩
      change d=c at hc
      subst d
      obtain ⟨h',he⟩ := (hMem e c v).mp hmem
      exact congrArg (Sigma.mk c) he.symm
  have hRel (c : C) (e f : {e : E // r c (insert e P)=r c P+1}) :
      Quotient.mk (rel c) e=Quotient.mk (rel c) f ↔ finiteContractRank (r c) P {e.val,f.val}≤1 := by
    rw [contracted_slots_eq_iff]
    unfold finiteContractRank
    rw [show ({e.val,f.val}:Finset E)∪P=insert e.val (insert f.val P) by ext a; simp [or_assoc]]
    omega
  refine ⟨V,inferInstance,inferInstance,ed,color,hMatched,?_,?_,?_⟩
  · intro e
    have hInj : Set.InjOn color (↑(ed e) : Set V) := by
      rintro ⟨c,v⟩ h ⟨d,w⟩ h' hC
      change c=d at hC
      subst d
      obtain ⟨he,hv⟩ := (hMem e c v).mp h
      obtain ⟨he',hw⟩ := (hMem e c w).mp h'
      exact congrArg (Sigma.mk c) (hv.symm.trans hw)
    rw [← Finset.card_image_of_injOn hInj]
    congr 1
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro ⟨⟨d,v⟩,he,hD⟩
      change d=c at hD
      subst d
      exact (hFree e c).mpr ((hMem e c v).mp he).choose
    · intro h
      obtain ⟨v,hv,_⟩ := (hMatched e c).mpr h
      exact ⟨v,hv.1,hv.2⟩
  · intro e f c
    constructor
    · rintro ⟨⟨d,v⟩,he,hf,hD⟩
      change d=c at hD
      subst d
      obtain ⟨hE,hv⟩ := (hMem e c v).mp he
      obtain ⟨hF,hw⟩ := (hMem f c v).mp hf
      exact ⟨(hFree e c).mpr hE,(hFree f c).mpr hF,(hRel c ⟨e,hE⟩ ⟨f,hF⟩).mp (hv.trans hw.symm)⟩
    · rintro ⟨hE,hF,hP⟩
      have he := (hFree e c).mp hE
      have hf := (hFree f c).mp hF
      let v := Quotient.mk (rel c) ⟨e,he⟩
      exact ⟨⟨c,v⟩,(hMem e c v).mpr ⟨he,rfl⟩,
        (hMem f c v).mpr ⟨hf,((hRel c ⟨e,he⟩ ⟨f,hf⟩).mpr hP).symm⟩,rfl⟩
  · rintro ⟨c,v⟩
    let U := (Finset.univ : Finset E).filter (fun e => (⟨c,v⟩:V)∈ed e)
    have hU (e : E) (he : e∈U) : ∃ h : r c (insert e P)=r c P+1,
        Quotient.mk (rel c) ⟨e,h⟩=v := (hMem e c v).mp (Finset.mem_filter.mp he).2
    obtain ⟨a,ha⟩ := Quotient.exists_rep v
    have hRank := rank_of_actual_contracted_slot (r c) P (hr.mono c) (hr.submod c) a U
      (fun e he => (hU e he).imp (fun _ h => h.trans ha.symm))
    have hRank' : finiteContractRank (r c) P U≤1 := by
      unfold finiteContractRank
      rw [Finset.union_comm]
      omega
    exact (hFeas c U (fun e he => (hFree e c).mpr (hU e he).choose)).trans (by exact_mod_cast hRank')

#print axioms sparse_literal_residual_slot_atlas
end
end MatroidBounds
