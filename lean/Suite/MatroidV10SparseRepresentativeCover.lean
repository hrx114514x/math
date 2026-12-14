import Suite.MatroidV10ActualClosure
import Suite.MatroidTightExceptionBudget

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E I : Type} [Fintype E] [DecidableEq E] [Fintype I]

/-- Literal weighted domination estimate in exact_sparse Lemma 1.
    A dominating union T pays for its own mass, ordinary graph
    neighborhoods, and matroid closure spans, counting per-label
    incidences rather than counting the total number of matroids.
    The topological step turning this estimate into a transversal is
    not included in this statement. -/
theorem sparse_weighted_representative_domination
    (A T : Finset E) (neighbors : E → Finset E)
    (dom : I → Finset E) (r : I → Finset E → ℕ)
    (hm : ∀ i, ∀ ⦃S U⦄, S⊆U → r i S≤r i U)
    (hs : ∀ i S U, r i (S∪U)+r i (S∩U)≤r i S+r i U)
    (hc : ∀ i S, r i S≤S.card)
    (x : E → ℝ) (hx : ∀ e,0≤x e ∧ x e≤1)
    (hFeas : ∀ i F, F⊆dom i → rankLoad x F≤r i F)
    (D c : ℝ)
    (hD : ∀ e∈T,rankLoad x (neighbors e)≤D)
    (hC : ∀ e∈T, ((Finset.univ.filter (fun i => e∈dom i)).card:ℝ)≤c)
    (hCover : ∀ e∈A, e∈T ∨ (∃ f∈T,e∈neighbors f) ∨
      (∃ i,e∈dom i ∧ e∈actualRankClosure (r i) (T∩dom i))) :
    rankLoad x A≤(1+D+c)*(T.card:ℝ) := by
  classical
  let close (i : I) := (actualRankClosure (r i) (T∩dom i))∩dom i
  let U := T ∪ T.biUnion neighbors ∪ (Finset.univ : Finset I).biUnion close
  have hSub : A⊆U := by
    intro e he
    rcases hCover e he with h|⟨f,hf,hev⟩|⟨i,hi,hev⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f,hf,hev⟩))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
        Finset.mem_inter.mpr ⟨hev,hi⟩⟩)
  have hT : rankLoad x T≤(T.card:ℝ) := by
    calc
      _ ≤ ∑ e ∈ T,(1:ℝ) := Finset.sum_le_sum (fun e _ => (hx e).2)
      _ = _ := by simp
  have hN : rankLoad x (T.biUnion neighbors)≤(T.card:ℝ)*D := by
    calc
      _ ≤ ∑ e ∈ T,rankLoad x (neighbors e) := rank_load_biUnion_le x (fun e => (hx e).1) T neighbors
      _ ≤ ∑ e ∈ T,D := Finset.sum_le_sum (fun e he => hD e he)
      _ = _ := by simp
  have hR (i : I) : rankLoad x (close i)≤((T∩dom i).card:ℝ) := by
    have hS : close i⊆actualRankClosure (r i) (T∩dom i) := Finset.inter_subset_left
    have hRank : r i (close i)≤(T∩dom i).card := by
      calc
        _ ≤ r i (actualRankClosure (r i) (T∩dom i)) := hm i hS
        _ = r i (T∩dom i) := actualRankClosure_rank (r i) (hm i) (hs i) _
        _ ≤ _ := hc i _
    exact (hFeas i _ Finset.inter_subset_right).trans (by exact_mod_cast hRank)
  have hCCount : (∑ i : I,((T∩dom i).card:ℝ))≤(T.card:ℝ)*c := by
    have hCard (i : I) : ((T∩dom i).card:ℝ)=∑ e ∈ T,if e∈dom i then (1:ℝ) else 0 := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter]
      simp
    simp_rw [hCard]
    rw [Finset.sum_comm]
    have he (e : E) : (∑ i : I,if e∈dom i then (1:ℝ) else 0) =
        ((Finset.univ.filter (fun i => e∈dom i)).card:ℝ) := by rw [← Finset.sum_filter]; simp
    simp_rw [he]
    have hh := Finset.sum_le_sum (s := T) (fun e he => hC e he)
    simpa [nsmul_eq_mul] using hh
  have hClose : rankLoad x ((Finset.univ : Finset I).biUnion close)≤(T.card:ℝ)*c :=
    (rank_load_biUnion_le x (fun e => (hx e).1) Finset.univ close).trans
      ((Finset.sum_le_sum (fun i _ => hR i)).trans hCCount)
  have hMass : rankLoad x A≤rankLoad x U :=
    Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => (hx e).1)
  have hCap : rankLoad x U≤rankLoad x T+rankLoad x (T.biUnion neighbors)+
      rankLoad x ((Finset.univ : Finset I).biUnion close) :=
    (rank_load_union_le x (fun e => (hx e).1) _ _).trans
      (add_le_add_right (rank_load_union_le x (fun e => (hx e).1) _ _) _)
  nlinarith only [hMass,hCap,hT,hN,hClose]

#print axioms sparse_weighted_representative_domination
end
end MatroidBounds
