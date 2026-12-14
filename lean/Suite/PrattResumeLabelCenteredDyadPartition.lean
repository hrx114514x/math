import Suite.PrattResumeLabelCenteredSignedDyad
import Suite.PrattResumeLabelBoundaryModulusGeometry

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

/-- Finite partition into genuine open-lower/closed-upper prime dyads,
with exact terminal endpoint and a bounded initial prefix. -/
theorem pratt_label_centered_actual_dyad_partition (u : ℝ) (hu : 0≤u)
    (f : ℕ→ℝ) (hf : ∀ q,0≤f q) :
    (∑ q∈prattLabelExpPrimeCut u,f q) ≤
      (∑ q∈(Finset.Icc 1 4).filter Nat.Prime,f q)+
        ∑ i∈Finset.Icc 2 ⌊u/Real.log 2⌋₊, ∑ q∈prattLabelCenteredPrimeDyad (((2:ℕ)^i:ℕ):ℝ),f q := by
  let P := prattLabelExpPrimeCut u
  let A := P.filter (fun q=>q≤4)
  let B := P.filter (fun q=>¬q≤4)
  let L := Real.log 2
  let I := Finset.Icc 2 ⌊u/L⌋₊
  let i (q : ℕ) := Nat.log 2 (q-1)
  have hL : 0<L := Real.log_pos (by norm_num)
  have hPow (j : ℕ) : Real.log (((2:ℕ)^j:ℕ):ℝ)=(j:ℝ)*L := by
    unfold L
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hB (q : ℕ) (hq : q∈B) :
      i q∈I ∧ q∈prattLabelCenteredPrimeDyad (((2:ℕ)^(i q):ℕ):ℝ) := by
    obtain ⟨hqP,h₄⟩:=Finset.mem_filter.mp hq
    obtain ⟨hqI,hqPrime⟩:=Finset.mem_filter.mp hqP
    obtain ⟨hLq,hUq⟩:=Finset.mem_Icc.mp hqI
    have hq₀ : (0:ℝ)<q := by exact_mod_cast hqPrime.pos
    obtain ⟨hD₁,hD₂⟩:=pratt_label_actual_shell_bounds q hqPrime.one_lt
    let Q := (2:ℕ)^(i q)
    change Q<q at hD₁
    change q≤2*Q at hD₂
    have hQ₀ : (0:ℝ)<Q := by unfold Q; positivity
    have hIlo : 2 ≤ i q := Nat.le_log_of_pow_le (by decide : 1<2) (by norm_num; omega)
    have hIup : i q≤⌊u/L⌋₊ := by
      have H := Real.log_le_log hQ₀ (by exact_mod_cast hD₁.le : (Q:ℝ)≤q)
      change Real.log (((2:ℕ)^(i q):ℕ):ℝ)≤_ at H
      rw [hPow] at H
      have HQ := Real.log_le_log hq₀ ((Nat.le_floor_iff (Real.exp_pos _).le).mp hUq)
      rw [Real.log_exp] at HQ
      exact Nat.le_floor ((le_div_iff₀ hL).mpr (H.trans HQ))
    refine ⟨Finset.mem_Icc.mpr ⟨hIlo,hIup⟩,?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hLq,?_⟩,hqPrime⟩,by exact_mod_cast hD₁⟩
    apply Nat.le_floor
    change (q:ℝ)≤Real.exp (Real.log (2*(Q:ℝ)))
    rw [Real.exp_log (by positivity : 0<2*(Q:ℝ))]
    exact_mod_cast hD₂
  have hAsub : A⊆(Finset.Icc 1 4).filter Nat.Prime := by
    intro q hq
    obtain ⟨hP,h₄⟩:=Finset.mem_filter.mp hq
    obtain ⟨hI,hP⟩:=Finset.mem_filter.mp hP
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,h₄⟩,hP⟩
  change (∑ q∈P,f q)≤_
  rw [←Finset.sum_filter_add_sum_filter_not P (fun q=>q≤4)]
  apply add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hAsub (fun q _ _=>hf q))
  change (∑ q∈B,f q)≤∑ j∈I,_
  rw [←Finset.sum_fiberwise_of_maps_to (fun q hq=>(hB q hq).1)]
  apply Finset.sum_le_sum
  intro j hj
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨hqB,e⟩:=Finset.mem_filter.mp hq
    exact e ▸ (hB q hqB).2
  · exact fun _ _ _=>hf _

#print axioms pratt_label_centered_actual_dyad_partition
end
end Pratt
