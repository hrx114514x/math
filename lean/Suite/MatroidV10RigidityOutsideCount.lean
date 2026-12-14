import Suite.MatroidV10RigidityPairGeometry

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

theorem rigidity_cover_uses_only_plane_points
    (edge : E → Finset V) (col : V → C)
    (d : ℕ) (hd : 2 ≤ d) (hCard : Fintype.card E=d*d)
    (W : Finset V) (hWcard : W.card=d+1)
    (hWCol : Set.InjOn col (↑W : Set V))
    (hHit : ∀ e, ∃ v, v∈W ∧ v∈edge e)
    (hDegree : ∀ v, (∃ e, v∈edge e) → (FKS.vertexRow edge v).card=d)
    (hPair : ∀ a b, (∃ e, a∈edge e) → (∃ e, b∈edge e) → col a≠col b →
      ∃! e, a∈edge e ∧ b∈edge e) :
    ∀ v ∈ W, ∃ e, v∈edge e := by
  classical
  let B := W.filter (fun v => ∃ e, v∈edge e)
  let t (e : E) := (W.filter (fun v => v∈edge e)).card
  have hSum : (∑ e : E,t e)=d*B.card := by
    simp only [t,Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
    have hu : (∑ v ∈ W, ∑ e : E, if v∈edge e then (1:ℕ) else 0) =
        ∑ v ∈ W, if v∈B then d else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hu : ∃ e, v∈edge e
      · rw [if_pos (Finset.mem_filter.mpr ⟨hv,hu⟩),← Finset.sum_filter]
        simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using hDegree v hu
      · have hh (e : E) : v∉edge e := fun h => hu ⟨e,h⟩
        have hB : v∉B := fun h => hu (Finset.mem_filter.mp h).2
        simp [hh,hB]
    rw [hu,← Finset.sum_filter]
    have hh : W.filter (fun v => v∈B) = B := by
      ext v
      simp [B,and_comm,and_assoc]
    rw [hh,Finset.sum_const,nsmul_eq_mul,mul_comm]
    simp
  have hAll (e : E) : 1 ≤ t e := Finset.card_pos.mpr ((hHit e).imp (fun v h => Finset.mem_filter.mpr h))
  have hBmin : d ≤ B.card := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hAll e)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one,hCard,hSum] at hs
    exact Nat.le_of_mul_le_mul_left hs (by omega)
  have hNe : B.card ≠ d := by
    intro hb
    have hLen : 1 < B.card := by omega
    obtain ⟨a,b,ha,hb',hab⟩ := Finset.one_lt_card_iff.mp hLen
    have hA := Finset.mem_filter.mp ha
    have hB := Finset.mem_filter.mp hb'
    have hC : col a ≠ col b := fun h => hab (hWCol hA.1 hB.1 h)
    obtain ⟨e,he,_⟩ := hPair a b hA.2 hB.2 hC
    have hM : ({a,b} : Finset V) ⊆ W.filter (fun v => v∈edge e) :=
      Finset.insert_subset (Finset.mem_filter.mpr ⟨hA.1,he.1⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hB.1,he.2⟩))
    have hStrict : 1 < t e := by
      have h := Finset.card_le_card hM
      simpa [t,hab] using h
    have hh := Finset.sum_lt_sum (fun e (_ : e∈Finset.univ) => hAll e)
      ⟨e,Finset.mem_univ _,hStrict⟩
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one,hCard,hSum,hb] at hh
    exact Nat.lt_irrefl _ hh
  have hEq : B=W := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (by rw [hWcard]; omega)
  intro v hv
  have hv' : v∈B := hEq.symm ▸ hv
  exact (Finset.mem_filter.mp hv').2

#print axioms rigidity_cover_uses_only_plane_points
end
end MatroidBounds
