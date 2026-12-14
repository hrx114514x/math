import Suite.PrattResumeTinyStoppedFamily

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1300000

/-- The literal original second frontier: F sums every stopped true
    prime path, not a user-chosen sample or an assumed finite family.
    This theorem makes no use of the external FKL bound for A. -/
theorem pratt_manuscript_second_frontier (b η : ℝ) (hb : 1≤b)
    (hη : 0≤η) (hη' : η≤1/16) :
    ∃ ξ δ : ℝ, 0<ξ ∧ ξ≤1 ∧ 0<δ ∧ ∃ L₀ : ℝ, ∀ Q : ℕ, L₀≤Real.log (Q:ℝ) →
      let L := Real.log (Q:ℝ)
      let U := Real.log L
      let q (x : ℕ) := Q+1+x
      let h (x : ℕ) := ⌊ξ*Real.log (Real.log (q x:ℝ))⌋₊
      let S (x : ℕ) := prattAllStoppedWords Q (q x) ⌊12*U⌋₊ (h x) b
      (∀ x<Q,∀ w,
        w∈S x ↔ prattTinyStopped b (q x) (h x) w ∧
          ∀ i ≤ w.length,(readPrimePath (q x) (w.take i)).Prime) ∧
      let Bad := (Finset.range Q).filter (fun x=>(q x).Prime ∧
        1/Real.log (q x:ℝ) < ∑ w∈S x,prattTinyWeight ((2:ℝ)^η) (q x) w)
      (Bad.card:ℝ)≤4*(Q:ℝ)*Real.exp (-δ*L/(2*U)) := by
  classical
  obtain ⟨ξ,δ,hξ,hξ₁,hδ,L₁,H₁⟩:=pratt_tiny_second_frontier_eventual b η hb hη hη'
  obtain ⟨L₂,H₂⟩:=pratt_all_stopped_words_exact_eventual b (zero_le_one.trans hb)
  let L₀ := max (max L₁ L₂) 2
  refine ⟨ξ,δ,hξ,hξ₁,hδ,L₀,fun Q H=>?_⟩
  dsimp only
  let L := Real.log (Q:ℝ)
  let U := Real.log L
  let q (x : ℕ) := Q+1+x
  let h (x : ℕ) := ⌊ξ*Real.log (Real.log (q x:ℝ))⌋₊
  let S (x : ℕ) := prattAllStoppedWords Q (q x) ⌊12*U⌋₊ (h x) b
  have hL : 2≤L := (le_max_right _ _).trans H
  have hQp : 0<(Q:ℝ) := by
    have HH : 0<Q := by
      by_contra! E
      have E' := Nat.eq_zero_of_le_zero E
      norm_num [L,E'] at hL
    exact_mod_cast HH
  have exactS (x : ℕ) (hx : x<Q) (w : List ℕ) :
      w∈S x ↔ prattTinyStopped b (q x) (h x) w ∧
        ∀ i ≤ w.length,(readPrimePath (q x) (w.take i)).Prime := by
    have hq₁ : Q<q x := by unfold q; omega
    have hq₂ : q x≤2*Q := by unfold q; omega
    have hLog := Real.log_le_log hQp (show (Q:ℝ)≤q x by exact_mod_cast hq₁.le)
    have hLog' : 0≤Real.log (Real.log (q x:ℝ)) :=
      Real.log_nonneg (by change L≤_ at hLog; linarith only [hLog,hL])
    exact H₂ Q (q x) (h x) ((le_max_right _ _).trans ((le_max_left _ _).trans H)) hq₁ hq₂
      ((Nat.floor_le (mul_nonneg hξ.le hLog')).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hξ₁ hLog')) w
  refine ⟨exactS,?_⟩
  exact H₁ Q ((le_max_left _ _).trans ((le_max_left _ _).trans H)) S
    (fun x hx w hw=>(exactS x hx w).mp hw)

#print axioms pratt_manuscript_second_frontier
end
end Pratt
