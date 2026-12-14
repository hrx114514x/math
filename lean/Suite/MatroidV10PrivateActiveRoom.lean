import Suite.MatroidV10PrivateDirectionPacking
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E G D : Type} [DecidableEq E] [DecidableEq G] [DecidableEq D]

/-- Enough conflict-free tight directions remain after paying every
active group requirement. No dependent-column oracle is involved. -/
theorem private_active_group_room
    (live : Finset E) (hLive : live.Nonempty) (active : Finset G)
    (liveGroup : G → Finset E) (hDis : Set.PairwiseDisjoint (↑active : Set G) liveGroup)
    (hWithin : ∀ g∈active,liveGroup g⊆live) (R : ℕ)
    (hActive : ∀ g∈active,R<(liveGroup g).card)
    (U : Finset D) (neighbor : D → Finset D) (d : ℕ)
    (hSym : ∀ e f,e∈neighbor f ↔ f∈neighbor e)
    (hDeg : ∀ e∈U,(neighbor e).card≤d)
    (hSupply : live.card≤3*U.card) (hR : 12*(1+d)≤R) :
    ∃ S⊆U, (∀ e∈S,∀ f∈S,e≠f → e∉neighbor f) ∧ active.card<S.card := by
  classical
  obtain ⟨S,hS,hIndependent,hCount⟩ := private_direction_graph_packing U neighbor d hSym hDeg
  refine ⟨S,hS,hIndependent,?_⟩
  have hSize : (∑ g ∈ active,(liveGroup g).card)≤live.card := by
    have hEq : (∑ g ∈ active,(liveGroup g).card)=(active.biUnion liveGroup).card := by
      simpa using (Finset.sum_biUnion (f := fun _ : E => (1:ℕ))
        (fun i hi j hj hn => hDis hi hj hn)).symm
    rw [hEq]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr hWithin)
  have hLow : R*active.card≤∑ g ∈ active,(liveGroup g).card := by
    have h := Finset.sum_le_sum (s := active) (f := fun _ => R) (fun g hg => (hActive g hg).le)
    simpa [Nat.mul_comm] using h
  have hS0 : 0<S.card := by
    have hL := Finset.card_pos.mpr hLive
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,mul_zero] at hCount
    omega
  apply lt_of_not_ge
  intro h
  have hRA := Nat.mul_le_mul_right active.card hR
  have hAS := Nat.mul_le_mul_left (12*(1+d)) h
  have hTop := hLow.trans hSize |>.trans hSupply
  have hUp := Nat.mul_le_mul_left 3 hCount
  have hBoth := hAS.trans (hRA.trans (hTop.trans hUp))
  have hPos : 0<(1+d)*S.card := Nat.mul_pos (by omega) hS0
  have hB : 12*((1+d)*S.card)≤3*((1+d)*S.card) := by simpa [Nat.mul_assoc] using hBoth
  omega

#print axioms private_active_group_room
end
end MatroidBounds
