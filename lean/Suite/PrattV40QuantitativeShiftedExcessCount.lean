import Suite.PrattV40QuantitativeSlidingWindow
import Suite.PrattV40QuantitativeMultiClock

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

theorem literal_total_excess_bound {ι : Type*} (W : Finset ι) (x : ι → ℝ)
    (A B mu rho : ℝ)
    (hOld : mu*(W.card:ℝ) ≤ ∑ i ∈ W,min (x i) A)
    (hNew : (∑ i ∈ W,min (x i) B) ≤ (1+rho)*mu*(W.card:ℝ)) :
    (∑ i ∈ W,(min (x i) B-min (x i) A)) ≤ rho*mu*(W.card:ℝ) := by
  rw [Finset.sum_sub_distrib]
  linarith

theorem source_prefix_scaled_length_upper (x mu : ℝ) (hm : 0 < mu) (hx : 0 ≤ x) :
    mu*(⌈4*x/mu⌉₊:ℝ) ≤ 4*x + mu := by
  have h := (Nat.ceil_lt_add_one (show 0 ≤ 4*x/mu by positivity)).le
  calc
    _ ≤ mu*(4*x/mu+1) := mul_le_mul_of_nonneg_left h hm.le
    _ = _ := by field_simp <;> ring

theorem source_continuation_scaled_length_upper (v mu : ℝ) (hm : 0 < mu) (hv : 0 ≤ v) :
    mu*((⌈10*v/mu⌉₊:ℝ)+(⌊v/mu⌋₊:ℝ)) ≤ 11*v + mu := by
  have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 10*v/mu by positivity)).le
  have h2 := Nat.floor_le (show 0 ≤ v/mu by positivity)
  calc
    _ ≤ mu*((10*v/mu+1)+v/mu) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hm.le
    _ = _ := by field_simp <;> ring

/-- Counts of expensive rolling windows using the actual multiplied
clock bound, invariant under any fixed shift of their starting sites. -/
theorem source_shifted_expensive_window_count (W : Finset ℕ) (h l off : ℕ)
    (e : ℕ → ℝ) (mu rho eta scale C : ℝ)
    (hρ : 0 ≤ rho) (hη : 0 < eta) (hsc : 0 < scale)
    (he : ∀ i < h, 0 ≤ e i)
    (hW : ∀ a ∈ W, a+off+l ≤ h)
    (hBudget : (∑ i ∈ Finset.range h,e i) ≤ rho*mu*h)
    (hLength : mu*(l:ℝ) ≤ C*scale) :
    (((W.filter (fun a => eta*scale/2 ≤ ∑ i ∈ Finset.Ico (a+off) (a+off+l),e i)).card:ℝ))
      ≤ 2*C*rho*h/eta := by
  let F := W.image (fun a => a+off)
  let Z := W.filter (fun a => eta*scale/2 ≤ ∑ i ∈ Finset.Ico (a+off) (a+off+l),e i)
  let q := F.filter (fun a => eta*scale/2 ≤ ∑ i ∈ Finset.Ico a (a+l),e i)
  have heq : Z.image (fun a => a+off) = q := by
    ext a
    simp only [Z,q,F,Finset.mem_filter,Finset.mem_image,and_assoc]
    constructor
    · rintro ⟨x,hx,hz,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hz⟩
    · rintro ⟨⟨x,hx,rfl⟩,hz⟩
      exact ⟨x,hx,hz,rfl⟩
  have hcard : Z.card = q.card := (Finset.card_image_of_injective Z
    (fun a b h => Nat.add_right_cancel h)).symm.trans (congrArg Finset.card heq)
  have H := sliding_window_excess_failures F h l e (rho*mu*h) (eta*scale/2) (by positivity) he
    (by intro a ha; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha; exact hW x hx) hBudget
  change (Z.card:ℝ) ≤ _
  rw [hcard]
  refine H.trans ?_
  calc
    _ = ((mu*l)*(rho*h))/(eta*scale/2) := by ring
    _ ≤ ((C*scale)*(rho*h))/(eta*scale/2) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hLength (by positivity)) (by positivity)
    _ = _ := by field_simp <;> ring

#print axioms literal_total_excess_bound
#print axioms source_prefix_scaled_length_upper
#print axioms source_continuation_scaled_length_upper
#print axioms source_shifted_expensive_window_count
end
end QuantitativePratt

