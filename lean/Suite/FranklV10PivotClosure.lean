import Suite.FranklV10ScalarComplete
import Suite.FranklV10ThreeStrong
import Suite.FranklPivotAssembly

namespace FranklV10PivotClosure
open Finset Real FranklPivotAccounting FranklPivotAssembly FranklPivotPrice FranklStrictPerturbation
  FranklScalarNoLocalMax FranklV10ScalarComplete
open scoped Classical
noncomputable section

variable {V A : Type*} [Fintype V] [DecidableEq V]

/-- Completes the ordinary scalar-to-profile step on the actual finite
simultaneous answer sets. The coordinate induction must supply the row
and restricted-row cardinal bounds, and the pivot must pay its prices. -/
theorem pivot_harmonic_from_row_bounds
    (S : Finset A) (e : A → ℕ) (w : A → ℝ) (Q inputs : Finset (V → ℕ)) (i : V)
    (m : ℕ) (hm : 0<m) (q : ℕ → (V → ℕ)) (s : Finset ℕ)
    (hw : ∀ h∈s, q h ∈ Q ∧ q h i=h+1) (he : ∀ a∈S, e a ≤ m)
    (hw₀ : ∀ a∈S, 0≤w a) (c : ℕ → ℝ) (hc : ∀ h<m-1, 0≤c h ∧ c h≤1) (W : ℝ)
    (hrow : ∀ k<m, exp (rowScore S e w k) ≤
      (((row inputs i k).image (FranklThreshold.answers Q)).card : ℝ))
    (hdis : ∀ h<m-1, c h * exp (rowScore S e w h) ≤
      (((distinguished inputs i q s h).image (FranklThreshold.answers Q)).card : ℝ))
    (hpay : (W ≤ ∑ h ∈ range (m-1), charge m ((h:ℝ)+1) (c h)) ∨
      (m=3 ∧ 1/2≤c 1 ∧ W ≤ harmonic 1*c 0 + harmonic 2*c 1)) :
    (∑ a ∈ S, ((e a:ℝ)/(m:ℝ))*w a) + W ≤
      log ((inputs.image (FranklThreshold.answers Q)).card : ℝ) := by
  let x := fun j => exp (rowScore S e w j)
  let N : ℝ := ((inputs.image (FranklThreshold.answers Q)).card : ℝ)
  have hb (k : ℕ) (hk : k<m) : budget x c k ≤ N := by
    have hh := sparse_pivot_card Q inputs i k q s hw
    have hh' : ((((row inputs i k).image (FranklThreshold.answers Q)).card : ℝ)) +
      ∑ h ∈ range k, (((distinguished inputs i q s h).image
        (FranklThreshold.answers Q)).card : ℝ) ≤ N := by
      dsimp [N]
      exact_mod_cast hh
    unfold budget x
    apply le_trans _ hh'
    apply add_le_add (hrow k hk)
    apply sum_le_sum
    intro h hh
    have hd := mem_range.mp hh
    exact hdis h (by omega)
  have hN : 0 < N := by
    have hh := hb 0 hm
    simp [budget,x] at hh
    exact (exp_pos _).trans_le hh
  have ha : Antitone x := fun a b hab =>
    exp_monotone (rowScore_antitone S e w hw₀ hab)
  have hL : (∑ j ∈ range m, log (x j)) = ∑ j ∈ range m,rowScore S e w j := by
    simp [x,log_exp]
  rcases hpay with hpay | ⟨rfl,hd,hW⟩
  · have hmain := scalar_all m x c N hm hN (fun _ _ => exp_pos _) ha hc hb
    unfold objective at hmain
    rw [hL,average_rowScore S e w m he] at hmain
    exact (add_le_add_left hpay _).trans hmain
  · have hmain := FranklV10ThreeStrong.scalar_three_linear_prices x c N hN (fun _ _ => exp_pos _)
      ha hc hb hd
    have hAvg := average_rowScore S e w 3 he
    norm_num at hAvg ⊢
    rw [hL,hAvg] at hmain
    exact (show _ ≤ _ from by dsimp [N] at hmain; linarith only [hmain,hW])

end
end FranklV10PivotClosure
#print axioms FranklV10PivotClosure.pivot_harmonic_from_row_bounds
