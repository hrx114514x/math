import Suite.FKSSamplingTolerantCliques
import Suite.FKSSamplingPlaneKernelAssemble
import Suite.FKSPartitionOrdinary

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- One nonexceptional old draw and the actual tested high-edge insertion
    budgets of size at most three. Active labels can omit zero targets. -/
structure TolerantSamplingDraw (ed : E→Finset V) (h : E→ℝ) (s : Finset E) (τ σ ℓ : ℝ) where
  active : Finset E
  τpos : 0<τ
  σpos : 0<σ
  σsmall : σ≤1/1000
  ℓnonneg : 0≤ℓ
  ℓsmall : ℓ≤1/50
  inhabitedEdges : ∀ e,(ed e).Nonempty
  price_nonneg : ∀ e,0≤h e
  price_high : ∀ e∈active,τ≤h e
  insertion_test : ∀ U⊆active, U.card≤3 → Matching ed U →
    (∑ e∈insertionMove ed s U,h e)≤(∑ e∈s,h e)+σ*τ

variable {ed : E→Finset V} {h : E→ℝ} {s : Finset E} {τ σ ℓ : ℝ}

def TolerantSamplingDraw.usable (D : TolerantSamplingDraw ed h s τ σ ℓ) (e : E) : Prop :=
  e∈D.active ∧ lowInterference ed h τ s e≤σ*τ

theorem TolerantSamplingDraw.pivot_exists (D : TolerantSamplingDraw ed h s τ σ ℓ)
    (e : E) (he : D.usable e) :
    ∃ f∈blockers ed (priceHigh h τ s) e, ∀ g∈blockers ed (priceHigh h τ s) e,h g≤h f := by
  classical
  have H : Matching ed ({e}:Finset E) := by
    intro a ha b hb hn
    exact (hn ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  have HT := D.insertion_test {e} (Finset.singleton_subset_iff.mpr he.1) (by simp) H
  exact Finset.exists_max_image _ h
    (tolerant_low_client_has_high_blocker ed h s e τ σ D.τpos
      (lt_of_le_of_lt D.σsmall (by norm_num)) D.inhabitedEdges (D.price_high e he.1) he.2 HT)

def TolerantSamplingDraw.pivot (D : TolerantSamplingDraw ed h s τ σ ℓ) (e : E) : E := open Classical in
  if he : D.usable e then (D.pivot_exists e he).choose else e

theorem TolerantSamplingDraw.pivot_spec (D : TolerantSamplingDraw ed h s τ σ ℓ)
    (e : E) (he : D.usable e) :
    D.pivot e∈blockers ed (priceHigh h τ s) e ∧
      ∀ g∈blockers ed (priceHigh h τ s) e,h g≤h (D.pivot e) := by
  classical
  unfold TolerantSamplingDraw.pivot
  rw [dif_pos he]
  exact (D.pivot_exists e he).choose_spec

def TolerantSamplingDraw.offset (D : TolerantSamplingDraw ed h s τ σ ℓ) (e : E) : ℝ :=
  loss ed (priceHigh h τ s) h e-h (D.pivot e)/2

def TolerantSamplingDraw.isStrict (D : TolerantSamplingDraw ed h s τ σ ℓ) (e : E) : Prop :=
  D.usable e ∧ D.offset e < -(ℓ+6*σ)*τ

def TolerantSamplingDraw.isTied (D : TolerantSamplingDraw ed h s τ σ ℓ) (e : E) : Prop :=
  D.usable e ∧ -(ℓ+6*σ)*τ ≤ D.offset e ∧ D.offset e ≤ ℓ*τ

def TolerantSamplingDraw.ties (D : TolerantSamplingDraw ed h s τ σ ℓ) (f : E) : Finset E :=
  open Classical in D.active.filter (fun e => D.pivot e=f ∧ D.isTied e)

theorem TolerantSamplingDraw.strict_weak (D : TolerantSamplingDraw ed h s τ σ ℓ)
    (e : E) (he : D.isStrict e) : D.offset e≤ℓ*τ := by
  have H : -(ℓ+6*σ)*τ≤ℓ*τ := by
    apply mul_le_mul_of_nonneg_right _ D.τpos.le
    linarith only [D.ℓnonneg,D.σpos]
  exact he.2.le.trans H

theorem TolerantSamplingDraw.tied_matching_card (D : TolerantSamplingDraw ed h s τ σ ℓ)
    (f : E) (U : Finset E) (hU : U⊆D.ties f) (hM : Matching ed U) : U.card≤2 := by
  classical
  by_contra! H
  obtain ⟨T,hTU,hT⟩ := Finset.exists_subset_card_eq (by omega : 3≤U.card)
  have ht (e : E) (he : e∈T) : D.pivot e=f ∧ D.isTied e :=
    (Finset.mem_filter.mp (hU (hTU he))).2
  have hsub : T⊆D.active := fun e he => (ht e he).2.1.1
  have hpiv (e : E) (he : e∈T) : f∈blockers ed (priceHigh h τ s) e := by
    have ⟨hEq,hWall⟩ := ht e he
    simpa only [hEq] using (D.pivot_spec e hWall.1).1
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0<T.card by rw [hT]; decide)
  have hf : τ≤h f :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hpiv e he)).1).2
  have Ht := tolerant_ties_no_three ed h s T f τ σ ℓ hT D.τpos D.σsmall D.ℓsmall
    D.inhabitedEdges D.price_nonneg hf hpiv (fun j hj => (ht j hj).2.1.2)
    (fun j hj => by
      have ⟨hEq,hWall⟩ := ht j hj
      have Hv := hWall.2.2
      simpa only [TolerantSamplingDraw.offset,hEq] using Hv)
    (fun hTMatch => D.insertion_test T hsub (by rw [hT]) hTMatch)
  exact Ht (fun e he f hf hnf => hM e (hTU he) f (hTU hf) hnf)

def TolerantSamplingDraw.shortest (D : TolerantSamplingDraw ed h s τ σ ℓ) (f : E) : E := open Classical in
  if H : (D.ties f).Nonempty then (Finset.exists_min_image (D.ties f) (fun e => (ed e).card) H).choose
  else f

theorem TolerantSamplingDraw.shortest_spec (D : TolerantSamplingDraw ed h s τ σ ℓ)
    (f e : E) (he : e∈D.ties f) :
    D.shortest f∈D.ties f ∧ (ed (D.shortest f)).card≤(ed e).card := by
  classical
  have H : (D.ties f).Nonempty := ⟨e,he⟩
  unfold TolerantSamplingDraw.shortest
  rw [dif_pos H]
  exact ⟨(Finset.exists_min_image _ _ H).choose_spec.1,
    (Finset.exists_min_image (D.ties f) (fun q => (ed q).card) H).choose_spec.2 e he⟩

def TolerantSamplingDraw.kept (D : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V)
    (e : E) : Prop :=
  D.isStrict e ∨ (D.isTied e ∧ tieGroup ed (D.shortest (D.pivot e)) e=c (D.pivot e))

def TolerantSamplingDraw.label (D : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V) (e : E) : E⊕E :=
  open Classical in if D.kept c e then Sum.inl (D.pivot e) else Sum.inr e

theorem TolerantSamplingDraw.strict_meets_weak (D : TolerantSamplingDraw ed h s τ σ ℓ)
    (e g : E) (he : D.isStrict e) (hg : D.usable g) (hgW : D.offset g≤ℓ*τ)
    (hEq : D.pivot e=D.pivot g) : (ed e∩ed g).Nonempty := by
  classical
  let f := D.pivot e
  have hfE := (D.pivot_spec e he.1).1
  have hfG : f∈blockers ed (priceHigh h τ s) g := by
    change D.pivot e∈blockers ed (priceHigh h τ s) g
    rw [hEq]
    exact (D.pivot_spec g hg).1
  have hEg := he.2
  have hG : loss ed (priceHigh h τ s) h g-h f/2≤ℓ*τ := by simpa [TolerantSamplingDraw.offset,f,hEq] using hgW
  apply tolerant_strict_tied_conflict ed h s e g f τ σ ℓ D.τpos D.σpos D.inhabitedEdges
    D.price_nonneg hfE hfG he.1.2 hg.2 hEg hG
  intro hd
  have hSub : ({e,g}:Finset E)⊆D.active := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact he.1.1
    · exact hg.1
  have hmG : Matching ed ({g}:Finset E) := by
    intro a ha b hb hn
    exact (hn ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  have hAllow : planeLineAvailable ed ({g}:Finset E) e := by
    intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact hd
  exact D.insertion_test {e,g} hSub ((Finset.card_insert_le _ _).trans (by simp))
    (plane_available_insert_matching ed {g} e hmG hAllow)

/-- The actual tolerant draw supplies a genuine clique partition for
    each combination of retained tie groups. -/
theorem TolerantSamplingDraw.partition (D : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V) :
    CliquePartition ed (D.label c) := by
  classical
  intro e g hEq
  by_cases he : D.kept c e <;> by_cases hg : D.kept c g <;>
    simp only [TolerantSamplingDraw.label,he,hg,if_true,if_false,
      Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at hEq
  · rcases he with hs|⟨ht,htc⟩ <;> rcases hg with hs'|⟨ht',htc'⟩
    · exact D.strict_meets_weak e g hs hs'.1 (D.strict_weak g hs') hEq
    · exact D.strict_meets_weak e g hs ht'.1 ht'.2.2 hEq
    · rw [Finset.inter_comm]
      exact D.strict_meets_weak g e hs' ht.1 ht.2.2 hEq.symm
    · let f := D.pivot e
      have heT : e∈D.ties f := Finset.mem_filter.mpr ⟨ht.1.1,rfl,ht⟩
      have hgT : g∈D.ties f := Finset.mem_filter.mpr ⟨ht'.1.1,hEq.symm,ht'⟩
      have HC : tieGroup ed (D.shortest f) e=tieGroup ed (D.shortest f) g := by
        simpa [f,hEq] using htc.trans (by simpa [hEq] using htc'.symm)
      exact tieGroup_clique ed (D.ties f) (D.shortest f) (D.shortest_spec f e heT).1
        (fun j _ => D.inhabitedEdges j) (fun i hi hm => D.tied_matching_card f i hi hm) e g heT hgT HC
  · subst g
    simpa only [Finset.inter_self] using D.inhabitedEdges e

#print axioms TolerantSamplingDraw.pivot_spec
#print axioms TolerantSamplingDraw.partition
end
end FKS
