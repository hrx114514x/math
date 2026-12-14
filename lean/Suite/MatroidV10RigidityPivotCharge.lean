import Suite.MatroidV10RigidityLoads
import Suite.MatroidTightExceptionBudget

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E O : Type} [Fintype E] [Fintype O] [DecidableEq E]

theorem rigidity_bad_pivots_expected_charge
    (k τ : ℝ) (hk : 0<k) (hτ : 0<τ)
    (x : E → ℝ) (hx : ∀ e, 0≤x e) (P L U : Finset E)
    (pr : O → ℝ) (hpr : ∀ o, 0≤pr o)
    (S : O → Finset E) (Δ : O → E → ℝ)
    (hMarg : ∀ e, ∑ o : O, pr o*(if e∈S o then 1 else 0) = x e/τ)
    (hPos : ∀ o f, f∈S o ∩ P → 0≤Δ o f)
    (hBad : ∀ o f, f∈S o ∩ P → f∈L → f∉U → 1/(2*k)≤Δ o f) :
    (rankLoad x P-rankLoad x (U∩P)-rankLoad x (Finset.univ \ L))/2 ≤
      k*(τ*(∑ o : O,pr o*(∑ f ∈ S o∩P,Δ o f))) := by
  classical
  let B := P.filter (fun e => e∈L ∧ e∉U)
  have hO (o : O) : (1/(2*k))*rankLoad (fun _ => (1:ℝ)) (B∩S o) ≤
        ∑ f ∈ S o∩P,Δ o f := by
    rw [rankLoad,Finset.mul_sum]
    have hSub : B∩S o⊆S o∩P := by
      intro e he
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).2,(Finset.mem_filter.mp (Finset.mem_inter.mp he).1).1⟩
    apply (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e he _ => hPos o e he))
    intro e he
    obtain ⟨he,heS⟩ := Finset.mem_inter.mp he
    obtain ⟨heP,heL,heU⟩ := Finset.mem_filter.mp he
    simpa using hBad o e (Finset.mem_inter.mpr ⟨heS,heP⟩) heL heU
  have hMarg' :
      (∑ o : O, pr o*rankLoad (fun _ => (1:ℝ)) (B∩S o)) = rankLoad x B/τ := by
    have hh (o : O) : B∩S o = B.filter (fun e => e∈S o) := by ext e; simp
    simp only [hh,rankLoad,Finset.sum_filter,Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_div]
    exact Finset.sum_congr rfl (fun e _ => hMarg e)
  have hS := Finset.sum_le_sum (s := (Finset.univ : Finset O))
    (fun o _ => mul_le_mul_of_nonneg_left (hO o) (hpr o))
  have hh :
      (∑ o : O, pr o*((1/(2*k))*rankLoad (fun _ => (1:ℝ)) (B∩S o))) =
        (1/(2*k))*(rankLoad x B/τ) := by rw [← hMarg',Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  rw [hh] at hS
  have hBound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hτ.le) hk.le
  have hSimpl : k*(τ*((1/(2*k))*(rankLoad x B/τ)))=rankLoad x B/2 := by
    field_simp [hk.ne',hτ.ne'] <;> ring
  rw [hSimpl] at hBound
  have hSub : P⊆B ∪ (U∩P) ∪ (Finset.univ \ L) := by
    intro e he
    by_cases hL : e∈L
    · by_cases hU : e∈U
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hU,he⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,hL,hU⟩))
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hL⟩)
  have hMass : rankLoad x P ≤ rankLoad x B+rankLoad x (U∩P)+rankLoad x (Finset.univ \ L) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => hx e)).trans
      ((rank_load_union_le x hx _ _).trans (add_le_add_right (rank_load_union_le x hx _ _) _))
  linarith only [hBound,hMass]

#print axioms rigidity_bad_pivots_expected_charge
end
end MatroidBounds
