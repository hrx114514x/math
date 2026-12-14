import Suite.PrattResumeIteratesSeedSpreadMesh

namespace Pratt
open Set MeasureTheory Classical
open scoped BigOperators Interval
noncomputable section
set_option maxHeartbeats 6500000

/-- Actual weighted dyads furnishing the preceding-depth seed mass.
The lower endpoint B is an integer so every sample is literally
a disjoint (B2^i,B2^{i+1}] prime count, not an ideal real measure. -/
theorem pratt_seed_weighted_dyads_to_kernel_mass
    (A : Finset ℕ) (K N B n : ℕ) (θ γ a ρ : ℝ)
    (hN : 2≤N) (hB : 2≤B) (hθ : 0<θ) (hγ : γ≤1) (ha : a≤θ^K) (hρ : 0≤ρ)
    (hMesh :
      let V := Real.log (N:ℝ)
      let b := Real.log (B:ℝ)/V
      let h := Real.log 2/V
      b+(n:ℝ)*h≤a)
    (hDensity : ∀ i∈Finset.range n,
      let t := B*2^(i+1)
      let u := Real.log (t:ℝ)/Real.log (N:ℝ)
      ρ*u^γ*(t:ℝ)/Real.log (t:ℝ) ≤
      ((((A.filter (fun q=>B*2^i<q ∧ q≤t)).card)):ℝ)) :
    let V := Real.log (N:ℝ)
    let b := Real.log (B:ℝ)/V
    let h := Real.log 2/V
    let g := fun u : ℝ=>u^(γ-1)*prattSeedSpreadG K θ u
    ρ/V*(∑ i∈Finset.range n,g (b+((i:ℝ)+1)*h)) ≤
      ∑ q∈A.filter (fun q=>B<q ∧ Real.log (q:ℝ)/V≤a),
        prattSeedSpreadG K θ (Real.log (q:ℝ)/V)/(q:ℝ) := by
  dsimp only
  let V := Real.log (N:ℝ)
  let b := Real.log (B:ℝ)/V
  let h := Real.log 2/V
  let g := fun u : ℝ=>u^(γ-1)*prattSeedSpreadG K θ u
  let I := Finset.range n
  let S (i : ℕ) := A.filter (fun q=>B*2^i<q ∧ q≤B*2^(i+1))
  let W (q : ℕ) := prattSeedSpreadG K θ (Real.log (q:ℝ)/V)/(q:ℝ)
  let F := A.filter (fun q=>B<q ∧ Real.log (q:ℝ)/V≤a)
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hV : 0<V := Real.log_pos hN1
  have hB0 : (0:ℝ)<B := by exact_mod_cast (show 0<B by omega)
  have hB1 : (1:ℝ)<B := by exact_mod_cast (show 1<B by omega)
  have hb : 0<b := div_pos (Real.log_pos hB1) hV
  have hh : 0<h := div_pos (Real.log_pos (by norm_num)) hV
  have hPos (q : ℕ) (hq : q∈F) : 0≤W q := by
    obtain ⟨_,hqLo,hqHi⟩ := Finset.mem_filter.mp hq
    have hq0 : (0:ℝ)<q := hB0.trans (by exact_mod_cast hqLo)
    have hLo : b≤Real.log (q:ℝ)/V := div_le_div_of_nonneg_right
      (Real.log_le_log hB0 (by exact_mod_cast hqLo.le)) hV.le
    exact div_nonneg (pratt_seed_spread_G_nonnegative hb ha _ ⟨hLo,hqHi⟩) hq0.le
  have hDisj : (I : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro q hqi hqj
    obtain ⟨_,hi1,hi2⟩ := Finset.mem_filter.mp hqi
    obtain ⟨_,hj1,hj2⟩ := Finset.mem_filter.mp hqj
    rcases lt_or_gt_of_ne hij with H|H
    · exact (not_lt_of_ge (hi2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) H)))) hj1
    · exact (not_lt_of_ge (hj2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) H)))) hi1
  have huEq (i : ℕ) :
      Real.log ((B*2^(i+1):ℕ):ℝ)/V=b+((i:ℝ)+1)*h := by
    push_cast
    rw [Real.log_mul hB0.ne' (by positivity),Real.log_pow,Nat.cast_add,Nat.cast_one]
    dsimp [b,h]
    ring
  have huB (i : ℕ) (hi : i∈I) : b+((i:ℝ)+1)*h∈Icc b a := by
    have hni : (i:ℝ)+1≤n := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    exact ⟨by nlinarith [show 0≤((i:ℝ)+1)*h by positivity],
      (add_le_add_left (mul_le_mul_of_nonneg_right hni hh.le) b).trans hMesh⟩
  have hLo (i : ℕ) (q : ℕ) (hq : q∈S i) : B<q :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans_lt (Finset.mem_filter.mp hq).2.1
  have hSubset : I.biUnion S⊆F := by
    intro q hq
    obtain ⟨i,hi,hqI⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqA,_,hqHi⟩ := Finset.mem_filter.mp hqI
    have hq0 : (0:ℝ)<q := hB0.trans (by exact_mod_cast hLo i q hqI)
    have H := div_le_div_of_nonneg_right (Real.log_le_log hq0
      (show (q:ℝ)≤((B*2^(i+1):ℕ):ℝ) by exact_mod_cast hqHi)) hV.le
    rw [huEq] at H
    exact Finset.mem_filter.mpr ⟨hqA,hLo i q hqI,H.trans (huB i hi).2⟩
  have hOne (i : ℕ) (hi : i∈I) :
      ρ/V*g (b+((i:ℝ)+1)*h) ≤ ∑ q∈S i,W q := by
    let t := B*2^(i+1)
    let u := Real.log (t:ℝ)/V
    have hU : u=b+((i:ℝ)+1)*h := huEq i
    have huI : u∈Icc b a := hU.symm ▸ huB i hi
    have hu0 : 0<u := hb.trans_le huI.1
    have hT0 : (0:ℝ)<t := by dsimp [t]; positivity
    have hTL : Real.log (t:ℝ)=u*V := (div_mul_cancel₀ _ hV.ne').symm
    have hG : 0≤prattSeedSpreadG K θ u := pratt_seed_spread_G_nonnegative hb ha _ huI
    rw [←hU]
    have hD := mul_le_mul_of_nonneg_right (hDensity i hi) (show 0≤prattSeedSpreadG K θ u/(t:ℝ) by positivity)
    change (ρ*u^γ*(t:ℝ)/Real.log (t:ℝ))*(prattSeedSpreadG K θ u/(t:ℝ)) ≤
      ((S i).card:ℝ)*(prattSeedSpreadG K θ u/(t:ℝ)) at hD
    have hE : (ρ*u^γ*(t:ℝ)/Real.log (t:ℝ))*(prattSeedSpreadG K θ u/(t:ℝ))=ρ/V*g u := by
      dsimp [g]
      rw [hTL,Real.rpow_sub hu0,Real.rpow_one]
      field_simp [hV.ne',hu0.ne',hT0.ne']
      ring
    rw [hE] at hD
    apply hD.trans
    have Hsum := Finset.sum_const (s:=S i) (prattSeedSpreadG K θ u/(t:ℝ))
    rw [nsmul_eq_mul] at Hsum
    rw [←Hsum]
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hqA,hqI,hqHi⟩ := Finset.mem_filter.mp hq
    have hq0 : (0:ℝ)<q := hB0.trans (by exact_mod_cast hLo i q hq)
    have hqU : Real.log (q:ℝ)/V≤u := div_le_div_of_nonneg_right
      (Real.log_le_log hq0 (show (q:ℝ)≤t by exact_mod_cast hqHi)) hV.le
    have hqL : b≤Real.log (q:ℝ)/V := div_le_div_of_nonneg_right
      (Real.log_le_log hB0 (show (B:ℝ)≤q by exact_mod_cast (hLo i q hq).le)) hV.le
    have hGC := pratt_seed_spread_G_antitone hθ hb ha ⟨hqL,hqU.trans huI.2⟩ huI hqU
    exact (div_le_div_of_nonneg_left hG hq0 (by exact_mod_cast hqHi)).trans
      (div_le_div_of_nonneg_right hGC hq0.le)
  change ρ/V*(∑ i∈I,g (b+((i:ℝ)+1)*h))≤∑ q∈F,W q
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i∈I,∑ q∈S i,W q := Finset.sum_le_sum hOne
    _ = ∑ q∈I.biUnion S,W q := (Finset.sum_biUnion hDisj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun q hq _=>hPos q hq)

#print axioms pratt_seed_weighted_dyads_to_kernel_mass
end
end Pratt

