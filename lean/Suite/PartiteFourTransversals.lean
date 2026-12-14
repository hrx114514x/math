import Suite.PartiteExactTransversal
import Suite.PartiteCliqueBudget

open scoped BigOperators
namespace LeanSuite.PartiteVectorMoment

/-- The nonnegative diagonal correction for actual pairwise intersecting
edges, including a nonempty diagonal edge. -/
theorem clique_whole_second_moment {β V : Type*} [Fintype β] [Fintype V] [DecidableEq V]
    (E : β → Finset V) (y : β → ℝ) (hy : ∀ e, 0 ≤ y e)
    (meet : ∀ e f, ∃ v ∈ E e, v ∈ E f) :
    (∑ e, y e)^2 ≤ ∑ v, (∑ e, if v ∈ E e then y e else 0)^2 := by
  let w (v : V) (e : β) := if v ∈ E e then y e else 0
  have nw (v : V) (e : β) : 0 ≤ w v e := by unfold w; split <;> simp [hy]
  calc
    (∑ e, y e)^2 = ∑ e, ∑ f, y e * y f := by
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum]
    _ ≤ ∑ e, ∑ f, ∑ v, w v e * w v f := by
      apply Finset.sum_le_sum
      intro e _
      apply Finset.sum_le_sum
      intro f _
      obtain ⟨v,he,hf⟩ := meet e f
      simpa [w,he,hf] using
        (Finset.single_le_sum (s := Finset.univ) (f := fun v => w v e * w v f)
          (fun v _ => mul_nonneg (nw v e) (nw v f)) (Finset.mem_univ v))
    _ = ∑ v, ∑ e, ∑ f, w v e * w v f := by
      calc
        _ = ∑ e, ∑ v, ∑ f, w v e * w v f := by
          apply Finset.sum_congr rfl
          intro e _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      change (∑ e, ∑ f, w v e * w v f) = (∑ e, w v e)^2
      symm
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum]

/-- Unit-capacity clique lemma of partite.tex, for actual finite incidence
sets with four chosen, pairwise disjoint exact transversals. -/
theorem clique_four_exact_transversals {β V : Type*} [Fintype β] [Fintype V] [DecidableEq V]
    (E : β → Finset V) (T : Fin 4 → Finset V) (hit : Fin 4 → β → V)
    (x g : β → ℝ)
    (hx : ∀ e, 0 ≤ x e) (hg : ∀ e, 0 ≤ g e ∧ g e ≤ 1/3)
    (cap : ∀ v, (∑ e, if v ∈ E e then x e else 0) ≤ 1)
    (denom : ∀ e, (((E e).card : ℝ)-1) * g e = 1)
    (meet : ∀ e f, ∃ v ∈ E e, v ∈ E f)
    (disjoint : Pairwise fun i j => Disjoint (T i) (T j))
    (exact_hit : ∀ i e, E e ∩ T i = {hit i e}) :
    let y (e : β) := g e * x e
    let Y := ∑ e, y e
    let G := ∑ e, g e * y e
    let d := (∑ v, (∑ e, if v ∈ E e then y e else 0)^2) - Y^2
    Y ≤ 1 ∧ G-d ≤ (1-Y)/3 := by
  classical
  dsimp only
  let y (e : β) := g e * x e
  let Y := ∑ e, y e
  let G := ∑ e, g e * y e
  let Z (v : V) := ∑ e, if v ∈ E e then y e else 0
  let D := (∑ v, (Z v)^2) - Y^2
  let L (i : Fin 4) := ∑ v ∈ T i, (Z v)^2
  let allT := Finset.univ.biUnion T
  let P := Finset.univ \ allT
  let R := ∑ v ∈ P, (Z v)^2
  change Y ≤ 1 ∧ G-D ≤ (1-Y)/3
  have hy (e : β) : 0 ≤ y e := mul_nonneg (hg e).1 (hx e)
  have hY : 0 ≤ Y := Finset.sum_nonneg fun e _ => hy e
  have hD : 0 ≤ D := sub_nonneg.mpr (clique_whole_second_moment E y hy meet)
  have hG : G ≤ Y/3 := by
    have q := Finset.sum_le_sum (s := Finset.univ)
      (fun e _ => mul_le_mul_of_nonneg_right (hg e).2 (hy e))
    rw [← Finset.mul_sum] at q
    change G ≤ (1/3)*Y at q
    linarith only [q]
  have hit_eq (i : Fin 4) (e : β) (v : V) :
      hit i e = v ↔ v ∈ E e ∧ v ∈ T i := by
    rw [← Finset.mem_inter, exact_hit, Finset.mem_singleton, eq_comm]
  have hm (i : Fin 4) (v : V) : (∑ e, if hit i e = v then y e else 0) ≤ 1/3 := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun e _ => show (if hit i e = v then y e else 0) ≤
        (1/3) * (if v ∈ E e then x e else 0) from by
        by_cases he : hit i e = v
        · simp only [if_pos he, if_pos ((hit_eq i e v).mp he).1]
          exact mul_le_mul_of_nonneg_right (hg e).2 (hx e)
        · rw [if_neg he]
          exact mul_nonneg (by norm_num) (by split; exact hx e; exact le_rfl))
    rw [← Finset.mul_sum] at h
    exact h.trans (by have hc := cap v; linarith)
  have moments (i : Fin 4) : L i ≤ D+(max (2/3-Y) 0)^2 := by
    have hc (e f : β) (hn : hit i e ≠ hit i f) :
        ∃ v ∈ E e \ T i, v ∈ E f \ T i := by
      obtain ⟨v,he,hf⟩ := meet e f
      have hv : v ∉ T i := by
        intro hv
        exact hn (((hit_eq i e v).mpr ⟨he,hv⟩).trans
          ((hit_eq i f v).mpr ⟨hf,hv⟩).symm)
      exact ⟨v,Finset.mem_sdiff.mpr ⟨he,hv⟩,Finset.mem_sdiff.mpr ⟨hf,hv⟩⟩
    have h := transversal_incidence_moment (hit i) (fun e => E e \ T i) y (1/3) hy (hm i) hc
    have hout : (∑ v, (∑ e, if v ∈ E e \ T i then y e else 0)^2) =
        ∑ v ∈ Finset.univ \ T i, (Z v)^2 := by
      calc
        _ = ∑ v, if v ∉ T i then (Z v)^2 else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          by_cases hv : v ∈ T i <;> simp [Z,Finset.mem_sdiff,hv]
        _ = _ := by
          rw [← Finset.sum_filter]
          congr 1
          ext v; simp
    rw [hout] at h
    have hd := Finset.sum_sdiff (f := fun v => (Z v)^2) (Finset.subset_univ (T i))
    have heq : (2*(1/3:ℝ)-Y) = 2/3-Y := by ring
    change Y^2 ≤ (∑ v ∈ Finset.univ \ T i, (Z v)^2)+(max (2*(1/3)-Y) 0)^2 at h
    rw [heq] at h
    dsimp [L,D]
    linarith
  have hT : (Finset.univ : Finset (Fin 4)).toSet.PairwiseDisjoint T :=
    fun i _ j _ h => disjoint h
  have hsumT : (∑ v ∈ allT, (Z v)^2) = ∑ i, L i := Finset.sum_biUnion hT
  have hpartition : Y^2+D = (∑ i, L i)+R := by
    have h := Finset.sum_sdiff (f := fun v => (Z v)^2) (Finset.subset_univ allT)
    change R + (∑ v ∈ allT, (Z v)^2) = ∑ v, (Z v)^2 at h
    rw [hsumT] at h
    dsimp [D]
    linarith
  have count (e : β) : (P ∩ E e).card + 4 = (E e).card := by
    have hte : allT ∩ E e = Finset.univ.biUnion (fun i => T i ∩ E e) := by
      ext v
      simp only [allT, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨i,hi⟩,he⟩ => ⟨i,hi,he⟩, fun ⟨i,hi,he⟩ => ⟨⟨i,hi⟩,he⟩⟩
    have hdt : (Finset.univ : Finset (Fin 4)).toSet.PairwiseDisjoint (fun i => T i ∩ E e) :=
      fun i _ j _ h => (disjoint h).mono Finset.inter_subset_left Finset.inter_subset_left
    have ht4 : (allT ∩ E e).card = 4 := by
      rw [hte, Finset.card_biUnion hdt]
      simp_rw [Finset.inter_comm (T _) (E e), exact_hit, Finset.card_singleton]
      simp
    have he : P ∩ E e = E e \ (allT ∩ E e) := by
      ext v
      simp [P]
      tauto
    rw [he, ← ht4]
    exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
  have outside : R ≤ Y-3*G := by
    have h := incidence_capacity_shifted_budget x g E P 4 hx (fun v _ => cap v) count denom
    change R ≤ Y+(1-(4:ℝ))*G at h
    linarith
  have whole : Y^2+D ≤ Y+G := by
    have hn (e : β) : ((Finset.univ : Finset V) ∩ E e).card + 0 = (E e).card := by simp
    have h := incidence_capacity_shifted_budget x g E Finset.univ 0 hx (fun v _ => cap v) hn denom
    simp only [Nat.cast_zero] at h
    change (∑ v, (Z v)^2) ≤ Y+(1-(0:ℝ))*G at h
    dsimp [D]
    linarith
  exact clique_budget_from_four_moments Y G D R L hY hD hG hpartition moments outside whole

#print axioms clique_whole_second_moment
#print axioms clique_four_exact_transversals
end LeanSuite.PartiteVectorMoment
