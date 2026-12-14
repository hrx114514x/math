import Suite.MatroidV22SparseHotCharge
import Suite.MatroidV10SparsePivotOverlap

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

theorem sparse_counted_support_charge
    (F : Finset (E×C)) (hit : E×C→E→Prop) (S : Finset E)
    (w : E→ℝ) (hw : ∀ e,0≤w e) (W : ℝ)
    (hM : ∀ a∈S,((F.filter (fun i => hit i a)).card:ℝ)≤W)
    (hZero : ∀ a, a∉S → ((F.filter (fun i => hit i a)).card:ℝ)=0) :
    (∑ i∈F,rankLoad w (Finset.univ.filter (hit i)))≤W*rankLoad w S := by
  rw [sparse_real_client_incidence_sum]
  have hh : (∑ e : E,((F.filter (fun i => hit i e)).card:ℝ)*w e)=
      ∑ e∈S,((F.filter (fun i => hit i e)).card:ℝ)*w e := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    rw [hZero e he,zero_mul]
  rw [hh,rankLoad,Finset.mul_sum]
  exact Finset.sum_le_sum (fun e he => mul_le_mul_of_nonneg_right (hM e he) (hw e))

theorem sparse_true_ordinary_multiplicity
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0) (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (P : Finset E) (hP : ∀ c,r c P=P.card)
    (F : Finset (E×C)) (hF : ∀ i∈F,i.1∈P)
    (hit : E×C→E→Prop) (a : E)
    (hHit : ∀ i∈F,hit i a → a∈sparseOrdinaryFiber part ordinary i.2 i.1) :
    (F.filter (fun i => hit i a)).card≤(sparseBlockedColors r P a).card := by
  have h := sparse_client_count_le_blocking_colors F hit (fun c a => a∈actualRankClosure (r c) P) a
    (fun i hi ha => (Finset.mem_filter.mp (sparse_ordinary_hit_is_blocked r hr part loc hR h0
      ordinary hOrd P i.2 i.1 (hF i hi) a (hHit i hi ha))).2)
    (fun i hi j hj hI hJ hh => by
      apply sparse_ordinary_rows_unique_per_color r hr part loc hR h0 ordinary hOrd P hP
        i.2 i.1 j.1 (hF i hi) (hF j hj) a (hHit i hi hI)
      simpa only [hh] using hHit j hj hJ)
  convert h using 2 <;> ext c <;> simp only [sparseBlockedColors,Finset.mem_filter]

theorem sparse_blocked_nonempty_iff (r : C→Finset E→ℕ) (P : Finset E) (a : E) :
    (sparseBlockedColors r P a).Nonempty ↔ a∈sparseLiteralClosure r P := by
  constructor
  · rintro ⟨c,hc⟩
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,(Finset.mem_filter.mp hc).2⟩
  · intro h
    obtain ⟨c,hc,he⟩ := Finset.mem_biUnion.mp h
    exact ⟨c,Finset.mem_filter.mpr ⟨hc,he⟩⟩

theorem sparse_true_ordinary_count_excluding_noncontacts
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0) (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (P : Finset E) (hP : ∀ c,r c P=P.card)
    (F : Finset (E×C)) (hF : ∀ i∈F,i.1∈P)
    (hit : E×C→E→Prop)
    (hHit : ∀ i∈F,∀ a,hit i a → a∈sparseOrdinaryFiber part ordinary i.2 i.1)
    (w : E→ℝ) (hw : ∀ e,0≤w e) :
    (∀ T : Finset E,(∀ i∈F,∀ a,hit i a → a∈T ∧ (sparseBlockedColors r P a).card=1) →
      (∑ i∈F,rankLoad w (Finset.univ.filter (hit i)))≤rankLoad w T) ∧
    ((∀ i∈F,∀ a,hit i a → 2≤(sparseBlockedColors r P a).card) →
      (∑ i∈F,rankLoad w (Finset.univ.filter (hit i)))≤2*sparseLiteralOverlap r P w) := by
  classical
  have hDeg (a : E) := sparse_true_ordinary_multiplicity r hr part loc hR h0 ordinary hOrd P hP
    F hF hit a (fun i hi => hHit i hi a)
  constructor
  · intro T hT
    simpa only [one_mul] using sparse_counted_support_charge F hit T w hw 1
      (fun a ha => by
        by_cases h : (F.filter (fun i => hit i a)).Nonempty
        · obtain ⟨i,hi⟩ := h
          have hh := Finset.mem_filter.mp hi
          have hD := (hT i hh.1 a hh.2).2
          rw [← Nat.cast_one, Nat.cast_le]
          exact (hDeg a).trans_eq hD
        · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero]
          norm_num)
      (fun a ha => by
        rw [Finset.filter_eq_empty_iff.mpr (fun i hi hh => ha (hT i hi a hh).1),
          Finset.card_empty,Nat.cast_zero])
  · intro hM
    let U := sparseLiteralClosure r P
    let deg (a : E) := (sparseBlockedColors r P a).card
    let count (a : E) := (F.filter (fun i => hit i a)).card
    rw [sparse_real_client_incidence_sum]
    have hF : ∀ a,a∉U → count a=0 := by
      intro a ha
      have hn : ¬(sparseBlockedColors r P a).Nonempty := fun hh => ha ((sparse_blocked_nonempty_iff r P a).mp hh)
      have hz : deg a=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
      exact le_antisymm ((hDeg a).trans_eq hz) (Nat.zero_le _)
    have hL := sparse_client_multi_or_single_bound U deg count w hw (∅:Finset E) hDeg hF (by
      intro a ha h1 h2
      obtain ⟨i,hi⟩ := Finset.card_pos.mp h2
      have hh := Finset.mem_filter.mp hi
      have h := hM i hh.1 a hh.2
      change (sparseBlockedColors r P a).card=1 at h1
      omega)
    simpa [rankLoad,sparseLiteralOverlap,U,deg,count] using hL

#print axioms sparse_true_ordinary_multiplicity
#print axioms sparse_true_ordinary_count_excluding_noncontacts
end
end MatroidBounds
