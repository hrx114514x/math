import Suite.FKSPseudoforest
import Suite.FKSOrdinaryCharges

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E P : Type} [DecidableEq V] [DecidableEq E] [DecidableEq P] [Fintype V] [Fintype E]

/-- Section 8's pseudoforest charge budget. Distinct retained low-rank
leaf-clients use only their pivots' centers and points covered by the
chosen low-rank side. Rank need not be at most four for the abstract
budget; the application selects that side before using this theorem. -/
theorem component_pseudoforest_budget (edges : E → Finset V) (pivots : Finset P)
    (clients : P → Finset E) (center : P → V) (side : Finset E)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence edges v e))
    (hd : pivots.toSet.PairwiseDisjoint clients)
    (hsize : ∀ p ∈ pivots, (clients p).Nonempty)
    (hpoints : ∀ p ∈ pivots, ∀ e ∈ clients p, edges e ⊆ insert (center p) (side.biUnion edges)) :
    (∑ p ∈ pivots, ((clients p).card - 1)) ≤ ∑ e ∈ side, (edges e).card := by
  let C := pivots.biUnion clients
  let W := (pivots.image center) ∪ (side.biUnion edges)
  have hsub : C.biUnion edges ⊆ W := by
    intro v hv
    obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨p,hp,hep⟩ := Finset.mem_biUnion.mp he
    rcases Finset.mem_insert.mp (hpoints p hp e hep hve) with rfl | hh
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
    · exact Finset.mem_union_right _ hh
  have hC : C.card ≤ W.card :=
    (independent_incidence_support_card edges C hli).trans (Finset.card_le_card hsub)
  have hW : W.card ≤ pivots.card + ∑ e ∈ side, (edges e).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_biUnion_le)
  have hsum : C.card = ∑ p ∈ pivots, (clients p).card := Finset.card_biUnion hd
  have hsubOne : (∑ p ∈ pivots, ((clients p).card - 1)) = C.card-pivots.card := by
    have H := Finset.sum_tsub_distrib pivots
      (f := fun p => (clients p).card) (g := fun _ => (1:ℕ))
      (fun p hp => (show 1 ≤ (clients p).card from Finset.card_pos.mpr (hsize p hp)))
    simpa [← hsum] using H
  rw [hsubOne]
  omega

/-- A single star can use at most p+1 leaves covered by p two-edges.
Both the client and covering sets count as independent columns, and all
their points lie in the covering side plus the one star center. This is
the nontrivial half of the min(2p,p+1) bound in Section 8. -/
theorem component_two_cover_leaf_count (edges : E → Finset V) (center : V)
    (twoCover clients : Finset E)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence edges v e))
    (hd : Disjoint twoCover clients)
    (hcover : ∀ e ∈ twoCover, (edges e).card = 2)
    (hclient : ∀ e ∈ clients, edges e ⊆ insert center (twoCover.biUnion edges)) :
    clients.card ≤ twoCover.card+1 := by
  let W := insert center (twoCover.biUnion edges)
  have hs : ((twoCover ∪ clients).biUnion edges) ⊆ W := by
    intro v hv
    obtain ⟨e,he,hev⟩ := Finset.mem_biUnion.mp hv
    rcases Finset.mem_union.mp he with he | he
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e,he,hev⟩)
    · exact hclient e he hev
  have hC := (independent_incidence_support_card edges (twoCover∪clients) hli).trans
    (Finset.card_le_card hs)
  have hW : W.card ≤ 2*twoCover.card+1 := by
    have h := (Finset.card_biUnion_le (s := twoCover) (t := edges)).trans_eq
      (show (∑ e ∈ twoCover, (edges e).card) = twoCover.card*2 by
        calc
          _ = ∑ _e ∈ twoCover, (2:ℕ) := Finset.sum_congr rfl hcover
          _ = _ := by simp [nsmul_eq_mul])
    have H := Finset.card_insert_le (a := center) (s := twoCover.biUnion edges)
    change (insert center (twoCover.biUnion edges)).card ≤ 2*twoCover.card+1
    omega
  rw [Finset.card_union_of_disjoint hd] at hC
  omega

/-- By allocating the verified per-star cost against that same forest
budget, obtain the real-valued charge inequality R(B) ≤ L(B)/42. -/
theorem component_coverlist_first (edges : E → Finset V) (pivots : Finset P)
    (clients : P → Finset E) (center : P → V) (side : Finset E) (rho : P → ℝ)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence edges v e))
    (hd : pivots.toSet.PairwiseDisjoint clients)
    (hsize : ∀ p ∈ pivots, (clients p).Nonempty)
    (hpoints : ∀ p ∈ pivots, ∀ e ∈ clients p, edges e ⊆ insert (center p) (side.biUnion edges))
    (hcost : ∀ p ∈ pivots, rho p ≤ (((clients p).card : ℝ)-1)/42) :
    (∑ p ∈ pivots, rho p) ≤ (∑ e ∈ side, ((edges e).card : ℝ))/42 := by
  have hh := component_pseudoforest_budget edges pivots clients center side hli hd hsize hpoints
  have hcast : (∑ p ∈ pivots, (((clients p).card : ℝ)-1)) ≤
      ∑ e ∈ side, ((edges e).card : ℝ) := by
    have h1 (p : P) (hp : p ∈ pivots) : 1 ≤ (clients p).card := Finset.card_pos.mpr (hsize p hp)
    have hconv : (∑ p ∈ pivots, (((clients p).card : ℝ)-1)) =
        ((∑ p ∈ pivots, ((clients p).card-1) : ℕ) : ℝ) := by
      calc
        _ = ∑ p ∈ pivots, (((clients p).card-1 : ℕ):ℝ) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [Nat.cast_sub (h1 p hp),Nat.cast_one]
        _ = _ := (Nat.cast_sum pivots (fun p => (clients p).card-1)).symm
    rw [hconv]
    have H : ((∑ p ∈ pivots, ((clients p).card-1) : ℕ):ℝ) ≤
        ((∑ e ∈ side, (edges e).card : ℕ):ℝ) := by exact_mod_cast hh
    simpa only [Nat.cast_sum] using H
  calc
    _ ≤ ∑ p ∈ pivots, (((clients p).card : ℝ)-1)/42 := Finset.sum_le_sum hcost
    _ = (∑ p ∈ pivots, (((clients p).card : ℝ)-1))/42 := by rw [Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right hcast (by norm_num)

#print axioms component_pseudoforest_budget
#print axioms component_two_cover_leaf_count
#print axioms component_coverlist_first
end
end FKS
