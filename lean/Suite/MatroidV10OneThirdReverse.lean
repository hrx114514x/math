import Suite.MatroidV10ReverseMultiplicity
import Suite.MatroidV10ReverseCharge
import Suite.MatroidV10GroupSelection

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C Ω : Type} [Fintype E] [Fintype C] [Fintype Ω] [DecidableEq E] [Nonempty C]

def simpleHalfNeighbors (r : C → Finset E → ℕ) (q : E → ℝ)
    (P S : Finset E) (f : E) : Finset E := by
  classical
  exact S.filter (fun e => f ∈ P ∧ q e ≤ q f/2 ∧ ∃ c : C, r c {f}=1 ∧ r c {e}=1 ∧ r c {f,e}≤1)

theorem simpleHalfNeighbors_bound
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q : E → ℝ)
    (hq : ∀ e, 0 < q e) (P S : Finset E) (f : E)
    (hS : commonRankIndependent r S)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S) :
    (simpleHalfNeighbors r q P S f).card ≤ (blockerColors r S f).card ∧
      ((simpleHalfNeighbors r q P S f).Nonempty → f ∈ P ∧ f ∉ S ∧ 2 ≤ (blockerColors r S f).card) := by
  classical
  obtain ⟨hcap,hNon⟩ := reverse_parallel_multiplicity_bound r q hr.mono hr.submod hr.cardLe hr.step S f hS hopt
  let T := S.filter (fun e => q e < q f ∧ ∃ c : C, r c {f}=1 ∧ r c {e}=1 ∧ r c {f,e}≤1)
  have hSub : simpleHalfNeighbors r q P S f ⊆ T := by
    intro e he
    obtain ⟨heS,hf,hq',hPar⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨heS,by linarith only [hq',hq f],hPar⟩
  refine ⟨(Finset.card_le_card hSub).trans hcap,?_⟩
  rintro ⟨e,he⟩
  exact ⟨(Finset.mem_filter.mp he).2.1,hNon ⟨e,hSub he⟩⟩

/-- Exact expected reversal at the half-price threshold. The reverse
    count is on distinct selected labels, exactly the Part II c_e. -/
theorem one_third_exact_half_price_reverse
    (r : C → Finset E → ℕ) (q x : E → ℝ) (P : Finset E)
    (μ : Ω → ℝ) (S : Ω → Finset E) (τ : ℝ)
    (hm : ∀ e, (∑ o ∈ Finset.univ.filter (fun o => e ∈ S o), μ o) = x e/τ) :
    let h := fun e f => f ∈ P ∧ q e ≤ q f/2 ∧ ∃ c : C, r c {f}=1 ∧ r c {e}=1 ∧ r c {f,e}≤1
    (∑ o : Ω, μ o * ∑ e : E, ∑ f : E, if h e f ∧ f ∈ S o then x e else 0) =
      ∑ o : Ω, μ o * ∑ f : E, ((simpleHalfNeighbors r q P (S o) f).card : ℝ)*x f := by
  classical
  let h := fun e f => f ∈ P ∧ q e ≤ q f/2 ∧ ∃ c : C, r c {f}=1 ∧ r c {e}=1 ∧ r c {f,e}≤1
  change (∑ o : Ω, μ o * ∑ e : E, ∑ f : E, if h e f ∧ f ∈ S o then x e else 0) = _
  rw [reverse_parallel_charge_identity x μ S τ h hm]
  apply Finset.sum_congr rfl
  intro o _
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [← Finset.sum_filter]
  have hh : Finset.univ.filter (fun e => h e f ∧ e∈S o) = simpleHalfNeighbors r q P (S o) f := by
    ext e
    simp [h,simpleHalfNeighbors,and_assoc,and_comm,and_left_comm]
  rw [hh,Finset.sum_const,nsmul_eq_mul]

#print axioms simpleHalfNeighbors_bound
#print axioms one_third_exact_half_price_reverse
end
end MatroidBounds
