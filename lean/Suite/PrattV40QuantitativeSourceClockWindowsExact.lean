import Suite.PrattV40QuantitativeClockPartition

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

/-- Window starts on a fixed clock are exactly the complete blocks
after its initial offset, not an approximate deterministic sample. -/
theorem source_clock_windows_exact (h b r : ℕ) (hb : 0 < b) (hr : r < b)
    (hbh : b ≤ h) :
    ((Finset.range ((h-r)/b)).image (fun i => r+i*b)) =
      (Finset.range (h-b+1)).filter (fun a => a % b = r) := by
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have h1 := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have h2 := (Nat.le_div_iff_mul_le hb).mp h1
    have hR : r ≤ h := hr.le.trans hbh
    have h3 : r+i*b+b ≤ h := by
      rw [Nat.succ_mul] at h2
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
    simp [Nat.add_mod,Nat.mod_eq_of_lt hr]
  · intro ha
    obtain ⟨ha,hr'⟩ := Finset.mem_filter.mp ha
    have hh : a+b ≤ h := by have := Finset.mem_range.mp ha; omega
    have hdec := Nat.mod_add_div a b
    rw [hr'] at hdec
    have hDe : r+(a/b)*b = a := by
      simpa only [mul_comm b (a/b)] using hdec
    have hD : (a/b+1)*b ≤ h-r := by
      rw [Nat.add_mul,one_mul]
      omega
    have hDiv := (Nat.le_div_iff_mul_le hb).mpr hD
    exact Finset.mem_image.mpr ⟨a/b,Finset.mem_range.mpr (by omega),hDe⟩

theorem source_clock_windows_image_injective (b r : ℕ) (hb : 0 < b) :
    Function.Injective (fun i : ℕ => r+i*b) := by
  intro i j h
  exact Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel h)

theorem source_clock_windows_card (h b r : ℕ) (hb : 0 < b) (hr : r < b) (hbh : b ≤ h) :
    ((Finset.range (h-b+1)).filter (fun a => a % b = r)).card = (h-r)/b := by
  rw [← source_clock_windows_exact h b r hb hr hbh,
    Finset.card_image_of_injective _ (source_clock_windows_image_injective b r hb),Finset.card_range]

#print axioms source_clock_windows_exact
#print axioms source_clock_windows_card
end
end QuantitativePratt

