import Suite.PrattV40QuantitativeSourceClockWindowsExact
import Suite.PrattV40QuantitativeClockPartition

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

/-- Averaging over the exact modulo-clock fibers identifies a clock
with the required fraction of literal passing windows. -/
theorem source_clock_many_passes (h l : ℕ) (hl : 0 < l) (hH : 4*l ≤ h)
    (good : ℕ → Prop) (theta : ℝ) (hθ : 0 ≤ theta)
    (hFail : ((((Finset.range (h-l+1)).filter (fun a => ¬good a)).card):ℝ) ≤ theta*h) :
    ∃ r < l, ∃ N : ℕ, N = (h-r)/l ∧
      (1-2*theta)*(N:ℝ) ≤
        (((Finset.range N).filter (fun i => good (r+i*l))).card:ℝ) := by
  let W := Finset.range (h-l+1)
  let D := W.filter (fun a => ¬good a)
  have hw : W.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  have hDl : (D.card:ℝ) ≤ (2*theta)*(W.card:ℝ) := by
    have hW : h ≤ 2*W.card := by dsimp [W]; rw [Finset.card_range]; omega
    have hW' : (h:ℝ) ≤ 2*(W.card:ℝ) := by exact_mod_cast hW
    refine hFail.trans ?_
    calc
      _ ≤ theta*(2*(W.card:ℝ)) := mul_le_mul_of_nonneg_left hW' hθ
      _ = _ := by ring
  obtain ⟨r,hr,Hr⟩ := clock_with_fewer_failures W D (fun a => a%l) hw
    (Finset.filter_subset _ _) (2*theta) hDl
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
  let r := a%l
  have hr : r<l := Nat.mod_lt _ hl
  let N := (h-r)/l
  let C := W.filter (fun i => i%l = r)
  have hC : C = (Finset.range N).image (fun i => r+i*l) :=
    (source_clock_windows_exact h l r hl hr (by omega)).symm
  have hCard : C.card = N := source_clock_windows_card h l r hl hr (by omega)
  have hD : D.filter (fun i => i%l = r) = C.filter (fun i => ¬good i) := by
    ext i
    simp [D,C,and_assoc,and_left_comm,and_comm]
  rw [hD] at Hr
  change ((C.filter (fun i => ¬good i)).card:ℝ) ≤ (2*theta)*(C.card:ℝ) at Hr
  have hc : (C.filter good).card + (C.filter (fun i => ¬good i)).card = C.card :=
    Finset.filter_card_add_filter_neg_card_eq_card good
  have hc' : ((C.filter good).card:ℝ)+((C.filter (fun i => ¬good i)).card:ℝ) = C.card := by exact_mod_cast hc
  have hm : (1-2*theta)*(N:ℝ) ≤ ((C.filter good).card:ℝ) := by
    rw [hCard] at Hr hc'
    linarith
  refine ⟨r,hr,N,rfl,hm.trans_eq ?_⟩
  have he : C.filter good = ((Finset.range N).filter (fun i => good (r+i*l))).image (fun i => r+i*l) := by
    ext i
    rw [Finset.mem_filter,hC,Finset.mem_image,Finset.mem_image]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,hg⟩
      exact ⟨j,Finset.mem_filter.mpr ⟨hj,hg⟩,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,(Finset.mem_filter.mp hj).1,rfl⟩,(Finset.mem_filter.mp hj).2⟩
  rw [he,Finset.card_image_of_injective _ (source_clock_windows_image_injective l r hl)]

#print axioms source_clock_many_passes
end
end QuantitativePratt

