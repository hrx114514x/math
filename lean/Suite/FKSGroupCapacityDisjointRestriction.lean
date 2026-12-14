import Suite.FKSGroupCapacityZeroPrice
import Suite.FKSGroupCapacityOptimalFace

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacityMatching_union_separated (ed : E→Finset V) (b : V→ℕ)
    (m n : Finset E) (hm : CapacityMatching ed b m) (hn : CapacityMatching ed b n)
    (hdis : ∀ e∈m,∀ f∈n,Disjoint (ed e) (ed f)) :
    CapacityMatching ed b (m∪n) := by
  classical
  intro v
  have HS : ((m∪n).filter (fun e => v∈ed e))=
      m.filter (fun e => v∈ed e)∪n.filter (fun e => v∈ed e) := by
    ext e; simp only [Finset.mem_filter,Finset.mem_union]; tauto
  rw [HS]
  by_cases HE : (m.filter (fun e => v∈ed e)).Nonempty
  · obtain ⟨e,he⟩ := HE
    obtain ⟨hem,hev⟩ := Finset.mem_filter.mp he
    have HN : n.filter (fun e => v∈ed e)=∅ := by
      ext f
      simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false]
      rintro ⟨hfn,hfv⟩
      exact (Finset.disjoint_left.mp (hdis e hem f hfn)) hev hfv
    simpa [HN] using hm v
  · rw [Finset.not_nonempty_iff_eq_empty.mp HE,Finset.empty_union]
    exact hn v

theorem capacity_support_restrict_disjoint (ed : E→Finset V) (b : V→ℕ)
    (x w : E→ℝ) (P : E→Prop) [DecidablePred P]
    (hne : ∀ e,(ed e).Nonempty) (hF : CapacityFeasible ed b x)
    (hDis : ∀ e f,P e→¬P f→Disjoint (ed e) (ed f))
    (hS : SupportsCapacityPrice ed b w (fun e => discount (ed e).card*x e)) :
    SupportsCapacityPrice (fun e : {e // P e} => ed e.1) b (fun e => w e.1)
      (fun e => discount (ed e.1).card*x e.1) := by
  classical
  intro m hm
  let N := {e // ¬P e}
  let edN (e : N) := ed e.1
  let wN (e : N) := w e.1
  let xN (e : N) := x e.1
  let wL (e : {e // P e}) := w e.1
  let φ (e : E) := w e*(discount (ed e).card*x e)
  let M₁ := ∑ e : {e // P e},φ e.1
  let M₂ := ∑ e : N,φ e.1
  have hT : (∑ e,φ e)=M₁+M₂ := by
    unfold M₁ M₂
    rw [← Finset.sum_subtype (Finset.univ.filter P) (fun e => by simp) φ,
      ← Finset.sum_subtype (Finset.univ.filter (fun e => ¬P e)) (fun e => by simp) φ]
    simp only [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : P e <;> simp [H]
  obtain ⟨p,hp,hy⟩ := general_integer_capacity_FKS edN b xN (fun e => hne e.1)
    (capacityFeasible_restrict ed b (fun e => ¬P e) x hF)
  let a := m.image Subtype.val
  have hA : CapacityMatching ed b a := (capacityMatching_subtype_image ed b P m).mp hm
  have H (n : Finset N) (hn : CapacityMatching edN b n) :
      capacityPrice wN n≤M₁+M₂-capacityPrice wL m := by
    let d := n.image Subtype.val
    have Hlegal : CapacityMatching ed b (a∪d) := by
      apply capacityMatching_union_separated ed b a d hA ((capacityMatching_subtype_image ed b (fun e => ¬P e) n).mp hn)
      intro e he f hf
      obtain ⟨e',_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨f',_,rfl⟩ := Finset.mem_image.mp hf
      exact hDis _ _ e'.2 f'.2
    have HD : Disjoint a d := by
      apply Finset.disjoint_left.mpr
      intro e he hf
      obtain ⟨e',_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨f',_,hfe⟩ := Finset.mem_image.mp hf
      exact f'.2 (hfe.symm ▸ e'.2)
    have HS := hS (a∪d) Hlegal
    change (∑ e∈a∪d,w e)≤∑ e,φ e at HS
    rw [Finset.sum_union HD,hT] at HS
    have HA : (∑ e∈a,w e)=capacityPrice wL m := Finset.sum_image Subtype.val_injective.injOn
    have HF : (∑ e∈d,w e)=capacityPrice wN n := Finset.sum_image Subtype.val_injective.injOn
    rw [HA,HF] at HS
    linarith only [HS]
  have HH := capacity_law_price_upper_bound edN b wN _ p hp H
  have hMean : (∑ e,wN e*marginal p e)=M₂ := by simp only [hy,wN,edN,xN,M₂,φ]
  rw [hMean] at HH
  change capacityPrice wL m≤M₁
  linarith only [HH]

#print axioms capacity_support_restrict_disjoint
end
end FKS
