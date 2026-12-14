import Suite.PrattV40QuantitativeActualTwoTimeBucket
import Suite.PrattV40QuantitativeLiteralProduct

namespace QuantitativePratt
open scoped BigOperators ENNReal
noncomputable section
open Classical

/-- The exact product/offset record at two actual observed times. -/
def actualTwoTimeRecord {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (m k : ℕ)
    (b : Pratt.PrattFKLState P) (j : ℕ) (x : SmoothHistory P hP (m+k) b) :
    Σ _ : ℕ × ℕ, ℕ × ℕ :=
  let w := (smoothHistoryWord hP (m+k) b x).take k
  let a := w.take j
  let d := w.drop j
  ⟨(Pratt.wordMultiplier a,Pratt.wordMultiplier d),(Pratt.wordOffset a,Pratt.wordOffset d)⟩

theorem wordOffset_lt_product_ge_two {w : List ℕ} (hw : ∀ m ∈ w, 2 ≤ m) :
    Pratt.wordOffset w < Pratt.wordMultiplier w := by
  induction w with
  | nil => decide
  | cons m w ih =>
    rw [Pratt.wordOffset_cons,Pratt.wordMultiplier_cons]
    have hm := hw m (List.mem_cons_self ..)
    have ht := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    have hh := Nat.mul_le_mul_left m (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at hh
    omega

theorem actualTwoTimeRecord_offsets {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
    (m k : ℕ) (b : Pratt.PrattFKLState P)
    (j : ℕ) (x : SmoothHistory P hP (m+k) b) :
    let t := actualTwoTimeRecord hP m k b j x
    t.2.1 < t.1.1 ∧ t.2.2 < t.1.2 := by
  intro t
  have h := smoothHistoryWord_all_ge_two hP h2 (m+k) b x
  exact ⟨wordOffset_lt_product_ge_two (fun a ha =>
    h a ((List.take_sublist _ _).subset ((List.take_sublist _ _).subset ha))),
    wordOffset_lt_product_ge_two (fun a ha =>
      h a ((List.take_sublist _ _).subset ((List.drop_sublist _ _).subset ha)))⟩

set_option maxHeartbeats 500000 in
/-- The observation statistic, including complex Fourier phases, is
exactly the pushforward via its product and offset record. -/
theorem actual_two_time_pushforward_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
    (m k : ℕ) (b : Pratt.PrattFKLState P)
    (G : Finset (SmoothHistory P hP (m+k) b)) (j : ℕ)
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (z : (Σ _ : ℕ × ℕ, ℕ × ℕ) → R) :
    let g := actualTwoTimeRecord hP m k b j
    let U := G.image (fun x => (g x).1)
    (∑ x ∈ G, algebraMap ℝ R (smoothHistoryWeight hP (m+k) b x).toReal * z (g x)) =
    ∑ v ∈ U, ∑ cd ∈ (Finset.range v.1).product (Finset.range v.2),
      algebraMap ℝ R (actualTwoTimeBucket hP m k b G j v.1 v.2 cd.1 cd.2) * z ⟨v,cd⟩ := by
  classical
  intro g U
  let T := U.sigma (fun v : ℕ × ℕ => (Finset.range v.1).product (Finset.range v.2))
  have ht : ∀ x ∈ G, g x ∈ T := by
    intro x hx
    have h := actualTwoTimeRecord_offsets hP h2 m k b j x
    exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr h.1,Finset.mem_range.mpr h.2⟩⟩
  let code (t : Σ _ : ℕ × ℕ, ℕ × ℕ) :=
    algebraMap ℝ R (actualTwoTimeBucket hP m k b G j t.1.1 t.1.2 t.2.1 t.2.2) * z t
  change _ = ∑ v ∈ U, ∑ cd ∈ (Finset.range v.1).product (Finset.range v.2), code ⟨v,cd⟩
  rw [← Finset.sum_fiberwise_of_maps_to ht,
    ← Finset.sum_sigma U (fun v : ℕ × ℕ => (Finset.range v.1).product (Finset.range v.2)) code]
  apply Finset.sum_congr rfl
  intro t _
  have hconst : ∀ x ∈ G.filter (fun x => g x = t), z (g x) = z t :=
    fun x h => congrArg z (Finset.mem_filter.mp h).2
  calc
    _ = ∑ x ∈ G.filter (fun x => g x = t),
      algebraMap ℝ R (smoothHistoryWeight hP (m+k) b x).toReal * z t := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hconst x hx]
    _ = _ := by
      have he : G.filter (fun x => g x = t) = G.filter (fun x =>
        let w := (smoothHistoryWord hP (m+k) b x).take k
        Pratt.wordMultiplier (w.take j) = t.1.1 ∧ Pratt.wordMultiplier (w.drop j) = t.1.2 ∧
        Pratt.wordOffset (w.take j) = t.2.1 ∧ Pratt.wordOffset (w.drop j) = t.2.2) := by
          ext x
          simp only [Finset.mem_filter]
          congr 1
          cases t with
          | mk t₁ t₂ =>
            rcases t₁ with ⟨M,N⟩
            rcases t₂ with ⟨C,D⟩
            simp [g,actualTwoTimeRecord,Prod.mk.injEq,and_assoc]
      rw [← Finset.sum_mul, ← map_sum, he]
      rfl

#print axioms actual_two_time_pushforward_sum
end
end QuantitativePratt
