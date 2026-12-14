import Suite.MatroidV10SparsePrivateBudget
open scoped BigOperators
namespace MatroidBounds
section
variable {E C : Type} [DecidableEq E] [DecidableEq C]

/-- Exact k|P|−s(P)−x(U) equals weighted blocking multiplicity beyond
the first, rather than an assumed slack term. -/
theorem sparse_rank_closure_overlap_identity
    (colors : Finset C) (closed : C → Finset E) (x : E → ℝ) :
    let U := colors.biUnion closed
    let degree (e : E) := (colors.filter (fun c => e∈closed c)).card
    (∑ c ∈ colors,rankLoad x (closed c)) - rankLoad x U =
      ∑ e ∈ U, ((degree e-1:ℕ):ℝ)*x e := by
  classical
  dsimp only
  let U := colors.biUnion closed
  let degree (e : E) := (colors.filter (fun c => e∈closed c)).card
  change (∑ c ∈ colors,rankLoad x (closed c)) - rankLoad x U = _
  have hSwap : (∑ c ∈ colors,rankLoad x (closed c)) =
      ∑ e ∈ U,(degree e:ℝ)*x e := by
    have hEq (c : C) (hc : c∈colors) : closed c = U.filter (fun e => e∈closed c) := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun he => ⟨Finset.mem_biUnion.mpr ⟨c,hc,he⟩,he⟩,And.right⟩
    unfold rankLoad
    trans ∑ c ∈ colors,∑ e ∈ U, if e∈closed c then x e else 0
    · apply Finset.sum_congr rfl
      intro c hc
      rw [← Finset.sum_filter,← hEq c hc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    rw [← Finset.sum_filter]
    simp [degree]
  rw [hSwap]
  change (∑ e ∈ U, (degree e:ℝ)*x e) - (∑ e ∈ U,x e) = _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨i,hi,hie⟩ := Finset.mem_biUnion.mp he
  have hd : 1 ≤ degree e :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hie⟩⟩
  change (degree e:ℝ)*x e-x e = ((degree e-1:ℕ):ℝ)*x e
  rw [Nat.cast_sub hd, Nat.cast_one]
  ring

#print axioms sparse_rank_closure_overlap_identity
end
end MatroidBounds
