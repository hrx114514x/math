import Suite.PrattV40QuantitativeClockPassFraction

namespace QuantitativePratt
open Classical
noncomputable section

theorem source_clock_rare_witness (h l : ℕ) (hl : 0 < l) (hh : l ≤ h)
    (test : ℕ → Prop) (θ : ℝ) (hθ : 0 ≤ θ)
    (hRare : θ*h ≤ (((Finset.range (h-l+1)).filter test).card:ℝ)) :
    ∃ r < l, θ*((h-r)/l:ℕ) ≤
      (((Finset.range ((h-r)/l)).filter (fun i => test (r+i*l))).card:ℝ) := by
  have hCard := Finset.filter_card_add_filter_neg_card_eq_card (s:=Finset.range (h-l+1)) test
  rw [Finset.card_range] at hCard
  have hc : (((Finset.range (h-l+1)).filter test).card:ℝ) +
      (((Finset.range (h-l+1)).filter (fun a => ¬test a)).card:ℝ) = ((h-l+1:ℕ):ℝ) := by exact_mod_cast hCard
  have hW : ((h-l+1:ℕ):ℝ) ≤ h := by exact_mod_cast (show h-l+1 ≤ h by omega)
  have hD : ((((Finset.range (h-l+1)).filter (fun a => ¬test a)).card):ℝ) ≤
      (1-θ)*((h-l+1:ℕ):ℝ) := by
    have H := mul_le_mul_of_nonneg_left hW hθ
    linarith
  obtain ⟨r,hr,N,hN,hfrac⟩ := source_clock_pass_fraction h l hl hh test (1-θ) hD
  subst N
  exact ⟨r,hr,by simpa only [sub_sub_cancel] using hfrac⟩

#print axioms source_clock_rare_witness
end
end QuantitativePratt
