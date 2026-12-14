import Suite.FKSGroupComponentFace

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {edges : E → Finset V} {h : E → ℝ} {s t a b : Finset E}

/-- The common neighbor of a literal two-vertex side is obtained from
the exact degree count under the actual tree cardinality. -/
theorem ComponentFace.two_vertex_data (F : ComponentFace edges h s t a b)
    {e f : E} (hef : e ≠ f) (ha : a = {e,f})
    (htree : a.card+b.card = (componentLinks edges a b).card+1) :
      blockers edges t e ∪ blockers edges t f = b ∧
      (∃ g, blockers edges t e ∩ blockers edges t f = {g}) ∧
      (∑ g ∈ b,h g) = h e+h f := by
  classical
  have hM : ({e,f}:Finset E).card = 2 := by simp [hef]
  have he : e ∈ a := by simp [ha]
  have hf : f ∈ a := by simp [ha]
  have H := F.left_union
  rw [ha,Finset.biUnion_insert,Finset.singleton_biUnion] at H
  have HW := F.balance.symm
  rw [ha,Finset.sum_insert (by simpa using hef),Finset.sum_singleton] at HW
  refine ⟨H,?_,HW⟩
  have HD := componentLinks_card_left_degrees edges a b
  rw [ha,Finset.sum_insert (by simpa using hef),Finset.sum_singleton,
    ← F.left_blockers he,← F.left_blockers hf] at HD
  have HC := Finset.card_union_add_card_inter (blockers edges t e) (blockers edges t f)
  rw [H] at HC
  have HH : a.card = 2 := ha ▸ hM
  rw [HH,ha] at htree
  have H1 : (blockers edges t e ∩ blockers edges t f).card = 1 := by omega
  exact Finset.card_eq_one.mp H1

theorem ComponentFace.two_side_ordinary (F : ComponentFace edges h s t a b)
    (A : BlockerAssignment edges h t) (hA : a.card = 2)
    (htree : a.card+b.card = (componentLinks edges a b).card+1)
    (hrank : ∀ e, 2 ≤ (edges e).card) :
    (∑ e ∈ a, ordinaryChoiceMean A e) ≤ 13/14 := by
  obtain ⟨e,f,hef,ha⟩ := Finset.card_eq_two.mp hA
  obtain ⟨H,⟨g,HG⟩,HW⟩ := F.two_vertex_data hef ha htree
  rw [ha,Finset.sum_insert (by simpa using hef),Finset.sum_singleton]
  exact actual_two_vertex_ordinary A b e f g H HG HW (hrank e) (hrank f)

theorem ComponentFace.two_side_both_tied (F : ComponentFace edges h s t a b)
    (A : BlockerAssignment edges h t) (hA : a.card = 2)
    (htree : a.card+b.card = (componentLinks edges a b).card+1)
    (hns : ∀ e ∈ a, h (A.pivot e) ≤ 2*loss edges t h e) :
    ∀ e ∈ a, 2*loss edges t h e = h (A.pivot e) := by
  obtain ⟨e,f,hef,ha⟩ := Finset.card_eq_two.mp hA
  obtain ⟨H,⟨g,HG⟩,HW⟩ := F.two_vertex_data hef ha htree
  obtain ⟨he,hf⟩ :=
    actual_two_vertex_both_tied A b e f g H HG HW (hns e (by simp [ha])) (hns f (by simp [ha]))
  intro r hr
  have H' : r=e ∨ r=f := by simpa [ha] using hr
  rcases H' with rfl | rfl <;> assumption

theorem ordinary_sum_le_two_thirds (edges : E → Finset V) (h : E → ℝ) (s a : Finset E)
    (A : BlockerAssignment edges h s) (hrank : ∀ e, 2 ≤ (edges e).card) :
    (∑ e ∈ a, ordinaryChoiceMean A e) ≤ (2/3)*(a.card:ℝ) := by
  calc
    _ ≤ ∑ _e ∈ a,(2:ℝ)/3 :=
      Finset.sum_le_sum (fun e _ => ordinary_means_le_two_thirds A e (hrank e))
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem ordinary_sum_le_rank_base (edges : E → Finset V) (h : E → ℝ) (s a : Finset E)
    (A : BlockerAssignment edges h s) (hrank : ∀ e, 2 ≤ (edges e).card) :
    (∑ e ∈ a, ordinaryChoiceMean A e) ≤ ∑ e ∈ a, (1/3+starSurcharge ((edges e).card:ℝ)) :=
  Finset.sum_le_sum (fun e _ => ordinary_means_le_full A e (hrank e))

/-- A nonrejected selected vertex costs at most 13/28. Its saving
can be charged against the (rank-independent) two-thirds cost of all
remaining vertices. -/
theorem ordinary_side_one_weak_saving (edges : E → Finset V) (h : E → ℝ) (s a : Finset E)
    (A : BlockerAssignment edges h s) (hrank : ∀ e, 2 ≤ (edges e).card)
    (e : E) (he : e ∈ a) (hweak : 2*loss edges s h e ≤ h (A.pivot e)) :
    (∑ e ∈ a, ordinaryChoiceMean A e) ≤ (2/3)*((a.card:ℝ)-1)+13/28 := by
  classical
  have H : ordinaryChoiceMean A e ≤ 13/28 := by
    rcases lt_or_eq_of_le hweak with H | H
    · rw [ordinary_means_strict A e H]; norm_num
    · exact ordinary_means_tied_cap A e (hrank _) H
  have Hrest := ordinary_sum_le_two_thirds edges h s (a.erase e) A hrank
  have Hcards : (((a.erase e).card : ℕ):ℝ) = (a.card:ℝ)-1 := by
    rw [Finset.card_erase_of_mem he,Nat.cast_sub (Finset.card_pos.mpr ⟨e,he⟩),Nat.cast_one]
  rw [Hcards] at Hrest
  linarith only [H,Hrest,Finset.sum_erase_add a (ordinaryChoiceMean A) he]

#print axioms ComponentFace.two_side_ordinary
#print axioms ComponentFace.two_side_both_tied
#print axioms ordinary_side_one_weak_saving
end
end FKS
