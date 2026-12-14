import Suite.PrattResumeMultiplierIndex

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 950000

/-- Transfer a true dyadic count to the harmonic sum on the full
    integer index band, without estimating endpoints by continuous ranges. -/
theorem pratt_index_from_dyad_counts (i : ℕ) (Test : ℕ→Prop) [DecidablePred Test]
    (K : ℝ) (hK : 0≤K) (T : Finset ℕ) (hT : T⊆prattMultiplierIndex i)
    (hDyad : ∀ d∈prattIndexDyads i,
      let M : ℕ := 2^d
      (∑ x ∈ Finset.range M, if Test (M+1+x) then (1:ℤ) else 0 : ℤ)≤(M:ℝ)*K) :
    (∑ m ∈ T.filter Test,1/(m:ℝ)) ≤ ((2:ℝ)*2^i)*K := by
  classical
  let w (m : ℕ) := if Test m then 1/(m:ℝ) else 0
  have hW (m : ℕ) : 0≤w m := by unfold w; split <;> positivity
  have H := pratt_index_weight_cover i w hW T hT
  have hTb : (∑ m∈T.filter Test,1/(m:ℝ)) = ∑ m∈T,w m := by rw [Finset.sum_filter]
  rw [hTb]
  refine H.trans ?_
  let φ (d : ℕ) := ∑ m ∈ Finset.Ioc (2^d) (2*2^d),w m
  have hterm (d : ℕ) (hd : d∈prattIndexDyads i) : φ d≤K := by
    let M : ℕ := 2^d
    have hp : 0<(M:ℝ) := by unfold M; positivity
    have Hc := hDyad d hd
    dsimp only at Hc
    change ((∑ x ∈ Finset.range M,if Test (M+1+x) then (1:ℤ) else 0 : ℤ):ℝ)≤(M:ℝ)*K at Hc
    have hS : Finset.Ioc M (2*M)=(Finset.range M).image (fun x : ℕ=>M+1+x) := by
      ext x
      simp only [Finset.mem_Ioc,Finset.mem_image,Finset.mem_range]
      constructor
      · intro hx
        exact ⟨x-(M+1),by omega,by omega⟩
      · rintro ⟨j,hj,rfl⟩
        omega
    have hSum : (∑ m ∈ Finset.Ioc M (2*M), if Test m then (1:ℝ) else 0)≤(M:ℝ)*K := by
      rw [hS,Finset.sum_image (by intro a _ b _ Hab; omega)]
      push_cast at Hc
      simpa only [Int.cast_ite,Int.cast_one,Int.cast_zero] using Hc
    calc
      φ d ≤ ∑ m∈Finset.Ioc M (2*M),(if Test m then (1:ℝ) else 0)/(M:ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        unfold w
        by_cases Hm : Test m
        · rw [if_pos Hm,if_pos Hm]
          exact div_le_div_of_nonneg_left zero_le_one hp
            (by exact_mod_cast (Finset.mem_Ioc.mp hm).1.le)
        · simp [Hm]
      _ = (∑ m∈Finset.Ioc M (2*M),if Test m then (1:ℝ) else 0)/(M:ℝ) :=
        (Finset.sum_div _ _ _).symm
      _ ≤ _ := (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using hSum)
  calc
    _ ≤ ∑ d∈prattIndexDyads i,K := Finset.sum_le_sum hterm
    _ = (((prattIndexDyads i).card:ℕ):ℝ)*K := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast prattIndexDyads_card i) hK

#print axioms pratt_index_from_dyad_counts
end
end Pratt
