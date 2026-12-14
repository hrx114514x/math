import Suite.PrattV40QuantitativeSourceFixedStartBlockContraction
import Suite.PrattV40QuantitativeShiftedBlockMoment

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_block_fiber_card (I : Finset ℕ) (B k : ℕ) (hB : 0<B) :
    ((I.filter (fun i=>i/B=k)).card)≤B := by
  calc
    _ = ((I.filter (fun i=>i/B=k)).image (fun i=>i%B)).card := by
      symm
      apply Finset.card_image_of_injOn
      intro a ha b hb he
      have ha₀ := (Finset.mem_filter.mp ha).2
      have hb₀ := (Finset.mem_filter.mp hb).2
      have ha₁ := Nat.mod_add_div a B
      have hb₁ := Nat.mod_add_div b B
      rw [ha₀] at ha₁
      rw [hb₀] at hb₁
      change a%B=b%B at he
      rw [he] at ha₁
      exact ha₁.symm.trans hb₁
    _ ≤ (Finset.range B).card := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (Nat.mod_lt _ hB)
    _ = B := Finset.card_range _

theorem source_block_geometric_arithmetic (I : Finset ℕ) (B : ℕ) (hB : 0<B)
    (D : ℝ) (hD : 0≤D) (hD1 : D<1) :
    (∑ n∈I,2*D^(n/B))≤ (2*(B:ℝ))/(1-D) := by
  let f (n : ℕ) := n/B
  let J := (I.image f).sup id + 1
  have hI (n : ℕ) (hn : n∈I) : f n∈Finset.range J :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) (Finset.mem_image_of_mem _ hn)))
  rw [←Finset.sum_fiberwise_of_maps_to hI]
  have HH (j : ℕ) (_ : j∈Finset.range J) :
      (∑ n∈I.filter (fun n=>n/B=j),2*D^(n/B))≤2*(B:ℝ)*D^j := by
    have H : (∑ n∈I.filter (fun n=>n/B=j),2*D^(n/B))=
        ((I.filter (fun n=>n/B=j)).card:ℝ)*(2*D^j) := by
      calc
        _ = ∑ _ ∈ I.filter (fun n=>n/B=j),2*D^j := Finset.sum_congr rfl
          (fun i hi=>by rw [(Finset.mem_filter.mp hi).2])
        _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
    rw [H]
    have R := mul_le_mul_of_nonneg_right (show ((I.filter (fun n=>n/B=j)).card:ℝ)≤B by
      exact_mod_cast source_block_fiber_card I B j hB) (show 0≤2*D^j by positivity)
    convert R using 1 <;> ring
  refine (Finset.sum_le_sum HH).trans ?_
  rw [←Finset.mul_sum]
  apply (le_div_iff₀ (sub_pos.mpr hD1)).mpr
  rw [mul_assoc,geom_sum_mul_neg]
  exact mul_le_of_le_one_right (by positivity) (by linarith [pow_nonneg hD J])

theorem source_block_geometric_total_mass
    (P S : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (s C x : ℝ) (n : ℕ) (hn : 1≤n) (hC : 0≤C) (hx : 0<x) (hx1 : x≤1)
    (hCN : C*n≤x/32)
    (hFull : ∀ b : Pratt.PrattFKLState P,∀ h : ℕ,
      (∑ t : ShiftHistory P S hP h b,shiftWordWeight s (shiftHistoryWord hP h b t))≤
        (ENNReal.ofReal (Real.exp C))^h)
    (hBlock : ∀ b : Pratt.PrattFKLState P,
      (∑ t : ShiftHistory P S hP n b,shiftWordWeight s (shiftHistoryWord hP n b t))≤
        ENNReal.ofReal (1-x/8)) :
    ∀ b : Pratt.PrattFKLState P,∀ I : Finset ℕ,
      (∑ h∈I,∑ t : ShiftHistory P S hP h b,shiftWordWeight s (shiftHistoryWord hP h b t))≤
      ENNReal.ofReal (16*(n:ℝ)/x) := by
  intro b I
  let D := 1-x/8
  let U := ENNReal.ofReal (Real.exp C)
  have hD : 0≤D := by dsimp [D]; linarith
  have hD1 : D<1 := by dsimp [D]; linarith
  have hCB : 0≤C*(n:ℝ) := by positivity
  have hB := source_exp_difference_small (C*n) hCB (by linarith)
  have hR (r : ℕ) (hr : r<n) : U^r≤ENNReal.ofReal 2 := by
    dsimp [U]
    rw [←ENNReal.ofReal_pow (Real.exp_nonneg _),←Real.exp_nat_mul]
    apply ENNReal.ofReal_le_ofReal
    have H := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show (r:ℝ)≤n by exact_mod_cast hr.le) hC)
    have H' : Real.exp (C * (r:ℝ))≤Real.exp (C*(n:ℝ)) := by simpa only [mul_comm C] using H
    rw [mul_comm (r:ℝ) C]
    exact H'.trans (by linarith only [hB,hCN,hx1])
  have hEvery (h : ℕ) (hh : h∈I) :
      (∑ t : ShiftHistory P S hP h b,shiftWordWeight s (shiftHistoryWord hP h b t))≤
        ENNReal.ofReal (2*D^(h/n)) := by
    let k := h/n
    let r := h%n
    have hn0 : 0<n := hn
    have he : r+k*n=h := by rw [mul_comm]; exact Nat.mod_add_div _ _
    have hR₀ := hR r (Nat.mod_lt h hn0)
    have H := source_shift_block_moment hP s n (fun _=>True) 1 U (ENNReal.ofReal D) hFull
      (fun b=>by simpa using hBlock b) k r b
    simp only [one_pow,mul_one] at H
    rw [he] at H
    refine H.trans ((mul_le_mul_left' hR₀ _).trans_eq ?_)
    rw [←ENNReal.ofReal_pow hD,←ENNReal.ofReal_mul (pow_nonneg hD _),mul_comm]
  refine (Finset.sum_le_sum hEvery).trans ?_
  have H (h : ℕ) (_ : h∈I) : 0≤(2:ℝ)*D^(h/n) := by positivity
  rw [←ENNReal.ofReal_sum_of_nonneg H]
  apply ENNReal.ofReal_le_ofReal
  refine (source_block_geometric_arithmetic I n hn D hD hD1).trans_eq ?_
  dsimp [D]
  field_simp <;> ring

#print axioms source_block_geometric_total_mass
end
end QuantitativePratt
