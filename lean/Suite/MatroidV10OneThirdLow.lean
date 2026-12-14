import Suite.MatroidV10OneThirdLowForward
import Suite.MatroidV10OneThirdCharge

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 100000
variable {E C Ω : Type} [DecidableEq E] [Fintype E] [Fintype C] [Fintype Ω] [Nonempty C]

/-- The real singly blocked omitted mass is bounded by the expected
    distinct reverse half-price neighbor measure, not an assumed charge. -/
theorem one_third_low_expected
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q x : E → ℝ) (P : Finset E)
    (qx : ∀ e, 0 < q e) (hx : ∀ e, 0 ≤ x e)
    (μ : Ω → ℝ) (S : Ω → Finset E) (τ : ℝ)
    (hμ : ∀ o, 0 ≤ μ o) (hS : ∀ o, commonRankIndependent r (S o))
    (hopt : ∀ o T, commonRankIndependent r T → rankLoad q T ≤ rankLoad q (S o))
    (hm : ∀ e, (∑ o ∈ Finset.univ.filter (fun o => e ∈ S o), μ o) = x e/τ)
    (kept : Ω → E → Option E)
    (hOmit : ∀ o e, e∉S o → kept o e=none → (blockerColors r (S o) e).card=1 →
      (goodBlockingColors r P (S o) e).Nonempty →
      ∃ f∈S o∩P, q e≤q f/2 ∧ ∃ c, realParallel (r c) f e) :
    (∑ o : Ω, μ o * ∑ e ∈ Finset.univ \ S o, x e*(oneThirdLow r (S o) P (kept o) e : ℝ)) ≤
      ∑ o : Ω, μ o * ∑ e ∈ Finset.univ \ S o, x e*((simpleHalfNeighbors r q P (S o) e).card : ℝ) := by
  classical
  let F := fun o e => halfPriceForwardFamily r q (S o) P e
  have hForward (o : Ω) := one_third_low_forward r q x hx (S o) P (kept o) (hOmit o)
  have hAll : (∑ o : Ω, μ o * ∑ e ∈ Finset.univ \ S o, x e*(oneThirdLow r (S o) P (kept o) e : ℝ)) ≤
      ∑ o : Ω, μ o * ∑ e : E, x e*((F o e).card : ℝ) :=
    Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (hForward o) (hμ o))
  let h := fun e f => f∈P ∧ q e≤q f/2 ∧ ∃ c : C, r c {f}=1 ∧ r c {e}=1 ∧ r c {f,e}≤1
  have hForEq (o : Ω) (e : E) : x e*((F o e).card : ℝ) =
      ∑ f : E, if h e f ∧ f∈S o then x e else 0 := by
    rw [← Finset.sum_filter]
    have hh : Finset.univ.filter (fun f => h e f ∧ f∈S o) = F o e := by
      ext f
      simp [F,halfPriceForwardFamily,halfPriceLink,h,and_comm]
    rw [hh,Finset.sum_const,nsmul_eq_mul,mul_comm]
  simp_rw [hForEq] at hAll
  have hRev' : (∑ o : Ω, μ o * ∑ e : E, ∑ f : E, if h e f ∧ f∈S o then x e else 0) =
      ∑ o : Ω, μ o*(∑ e : E, (simpleHalfNeighbors r q P (S o) e).card*x e) :=
    one_third_exact_half_price_reverse r q x P μ S τ hm
  have hEq (o : Ω) : (∑ e : E, (simpleHalfNeighbors r q P (S o) e).card*x e) =
      ∑ e ∈ Finset.univ \ S o, x e*((simpleHalfNeighbors r q P (S o) e).card : ℝ) := by
    have h0 (e : E) (he : e∈S o) : simpleHalfNeighbors r q P (S o) e = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      intro h
      have hh := (simpleHalfNeighbors_bound r hr q qx P (S o) e (hS o) (hopt o)).2 h
      exact hh.2.1 he
    rw [show (∑ e : E, (simpleHalfNeighbors r q P (S o) e).card*x e) =
        ∑ e : E, x e*((simpleHalfNeighbors r q P (S o) e).card : ℝ) from
          Finset.sum_congr rfl (fun e _ => mul_comm _ _)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    have heS : e∈S o := by
      apply Classical.byContradiction
      intro h
      exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
    rw [h0 e heS,Finset.card_empty,Nat.cast_zero,mul_zero]
  have hRev'' : (∑ o : Ω, μ o*(∑ e : E, ∑ f : E, if h e f ∧ f∈S o then x e else 0)) =
      ∑ o : Ω, μ o * ∑ e ∈ Finset.univ \ S o, x e*((simpleHalfNeighbors r q P (S o) e).card : ℝ) :=
    hRev'.trans (Finset.sum_congr rfl (fun o _ => congrArg (μ o * ·) (hEq o)))
  exact hAll.trans hRev''.le

#print axioms one_third_low_expected
end
end MatroidBounds
