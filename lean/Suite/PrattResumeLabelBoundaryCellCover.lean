import Suite.PrattResumeLabelCenteredBoundaryAPCell

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem pratt_label_AP_actual_subcell_le (X Q M : ℕ) (V : Finset (ℕ×ℕ))
    (w : ℕ→ℝ) (hw : ∀ q,0≤w q)
    (hV : ∀ z∈V, z.1.Prime ∧ X<z.1 ∧ z.1≤2*X ∧ z.2.Prime ∧ Q<z.2 ∧ z.2≤2*Q ∧
      z.2∣z.1-1 ∧ M<(z.1-1)/z.2 ∧ (z.1-1)/z.2≤2*M) :
    (∑ z∈V,w z.2)≤prattLabelAPActualCell X Q M w := by
  let F (z : ℕ×ℕ) : ℕ×ℕ := (z.1,z.2-Q-1)
  let G (a : ℕ×ℕ) := w (Q+1+a.2)
  have hQ (z : ℕ×ℕ) (hz : z∈V) : Q+1+(F z).2=z.2 := by
    have H := (hV z hz).2.2.2.2.1
    unfold F
    omega
  have hV' : V.image F⊆prattLabelAPSourcePairs X Q M := by
    intro a ha
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ha
    have h := hV z hz
    have HRange : (F z).2<Q := by
      have H := h.2.2.2.2.2.1
      unfold F
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt h.2.1,h.2.2.1⟩,h.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr HRange,(hQ _ hz).symm ▸ h.2.2.2.1⟩
    · change Q+1+(F z).2∣z.1-1 ∧ M<(z.1-1)/(Q+1+(F z).2) ∧ (z.1-1)/(Q+1+(F z).2)≤2*M
      rw [hQ _ hz]
      exact h.2.2.2.2.2.2
  have hInj : Set.InjOn F (↑V : Set (ℕ×ℕ)) := by
    intro a ha b hb H
    have HH : (F a).1=(F b).1 := congrArg (fun z : ℕ×ℕ=>z.1) H
    refine Prod.ext HH ?_
    rw [←hQ a ha,←hQ b hb,H]
  change _≤∑ a∈prattLabelAPSourcePairs X Q M,G a
  refine (Eq.le ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hV' (fun a _ _=>hw _))
  rw [Finset.sum_image hInj]
  apply Finset.sum_congr rfl
  intro z hz
  unfold G
  rw [hQ z hz]

/-- Aggregate any genuine disjoint-assigned cover of actual boundary
pairs by source-prime × divisor-prime × multiplier dyadic cells. -/
theorem pratt_label_AP_cell_cover_sum (X : ℕ) (V : Finset (ℕ×ℕ)) (I : Finset ℕ)
    (J : ℕ→Finset ℕ) (w : ℕ→ℝ) (hw : ∀ q,0≤w q)
    (hV : ∀ z∈V,z.1.Prime ∧ X<z.1 ∧ z.1≤2*X ∧ z.2.Prime ∧ z.2∣z.1-1)
    (hCover : ∀ z∈V,∃ i∈I,∃ j∈J i,
      (2:ℕ)^j<z.2 ∧ z.2≤2*2^j ∧ (2:ℕ)^i<(z.1-1)/z.2 ∧ (z.1-1)/z.2≤2*2^i) :
    (∑ z∈V,w z.2)≤∑ i∈I,∑ j∈J i,prattLabelAPActualCell X (2^j) (2^i) w := by
  classical
  let f (z : ℕ×ℕ) := if hz : z∈V then (hCover z hz).choose else 0
  let g (z : ℕ×ℕ) := if hz : z∈V then (hCover z hz).choose_spec.2.choose else 0
  have hFG (z : ℕ×ℕ) (hz : z∈V) :
      f z∈I ∧ g z∈J (f z) ∧
      (2:ℕ)^g z<z.2 ∧ z.2≤2*2^g z ∧ (2:ℕ)^f z<(z.1-1)/z.2 ∧ (z.1-1)/z.2≤2*2^f z := by
    unfold f g
    rw [dif_pos hz,dif_pos hz]
    exact ⟨(hCover z hz).choose_spec.1,(hCover z hz).choose_spec.2.choose_spec⟩
  rw [←Finset.sum_fiberwise_of_maps_to (fun z hz=>(hFG z hz).1)]
  apply Finset.sum_le_sum
  intro i hi
  let F := V.filter (fun z=>f z=i)
  have hMap (z : ℕ×ℕ) (hz : z∈F) : g z∈J i := by
    obtain ⟨hzV,hi'⟩:=Finset.mem_filter.mp hz
    exact hi' ▸ (hFG z hzV).2.1
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  apply Finset.sum_le_sum
  intro j hj
  apply pratt_label_AP_actual_subcell_le X (2^j) (2^i) _ w hw
  intro z hz
  obtain ⟨hzF,hj'⟩:=Finset.mem_filter.mp hz
  obtain ⟨hzV,hi'⟩:=Finset.mem_filter.mp hzF
  have HO := (hFG z hzV).2.2
  rw [hi',hj'] at HO
  have H := hV z hzV
  exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,HO.1,HO.2.1,H.2.2.2.2,HO.2.2⟩

#print axioms pratt_label_AP_cell_cover_sum
end
end Pratt
