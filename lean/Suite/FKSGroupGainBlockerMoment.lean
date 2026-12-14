import Suite.FKSGroupGainClipBudget
import Suite.FKSGroupCapacityFaceSufficiency

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Count a link exactly once whenever it is not an isolated exchange:
in the two-sided graph a link is isolated iff both endpoint degrees
are one. -/
def gainNonIsolatedLinks (ed : E→Finset V) (H s t : Finset E) : ℕ :=
  ∑ e∈t∩H,((blockers ed (s∩H) e).filter (fun f =>
    2≤(blockers ed (s∩H) e).card ∨ 2≤(blockers ed (t∩H) f).card)).card

def gainExpectedNonIsolatedLinks (ed : E→Finset V) (H : Finset E) (p : Finset E→ℝ) : ℝ :=
  ∑ s,p s*(∑ t,p t*(gainNonIsolatedLinks ed H s t:ℝ))

theorem gain_sum_marginal_selected (H : Finset E) (p : Finset E→ℝ) (a : E→ℝ) :
    (∑ s,p s*(∑ e∈s∩H,a e)) = ∑ e∈H,marginal p e*a e := by
  classical
  have Hset (s : Finset E) : H.filter (fun e => e∈s)=s∩H := by ext e; simp [and_comm]
  simp_rw [← Hset,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  unfold marginal
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  by_cases H : e∈s <;> simp [H]

theorem gain_expected_blocker_card (ed : E→Finset V) (H : Finset E) (p : Finset E→ℝ)
    (e : E) :
    (∑ s,p s*((blockers ed (s∩H) e).card:ℝ))=gainBlockerLoad ed H (marginal p) e := by
  classical
  have HE (s : Finset E) : blockers ed (s∩H) e=s∩blockers ed H e := by
    ext f
    simp only [blockers,Finset.mem_filter,Finset.mem_inter]
    tauto
  have HF (s : Finset E) : ((blockers ed (s∩H) e).card:ℝ)=
      ∑ f∈s∩blockers ed H e,(1:ℝ) := by rw [HE]; simp
  simp_rw [HF,gain_sum_marginal_selected]
  simp [gainBlockerLoad]

theorem gain_blocker_excess_le_expected_edges (ed : E→Finset V) (H : Finset E) (p : Finset E→ℝ)
    (hp : ∀ s,0≤p s) (hP : ∑ s,p s=1) :
    gainBlockerExcess ed H (marginal p)≤gainExpectedNonIsolatedLinks ed H p := by
  classical
  let a (s : Finset E) (e : E) := max (((blockers ed (s∩H) e).card:ℝ)-1) 0
  have hJ (e : E) : max (gainBlockerLoad ed H (marginal p) e-1) 0≤∑ s,p s*a s e := by
    apply max_le
    · rw [← gain_expected_blocker_card ed H p e,← hP]
      have HS : (∑ s,p s*((blockers ed (s∩H) e).card:ℝ))-(∑ s,p s)=
          ∑ s,p s*(((blockers ed (s∩H) e).card:ℝ)-1) := by
        simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
      rw [HS]
      exact Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hp s))
    · exact Finset.sum_nonneg (fun s _ => mul_nonneg (hp s) (le_max_right _ _))
  have hEZ (e : E) : 0≤marginal p e := by
    unfold marginal
    exact Finset.sum_nonneg (fun s _ => by split <;> simp [hp])
  calc
    _ ≤ ∑ e∈H,marginal p e*(∑ s,p s*a s e) :=
      Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hJ e) (hEZ e))
    _ = ∑ s,p s*(∑ e∈H,marginal p e*a s e) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = ∑ s,p s*(∑ t,p t*(∑ e∈t∩H,a s e)) := by
      simp_rw [gain_sum_marginal_selected H p]
    _ ≤ gainExpectedNonIsolatedLinks ed H p := by
      unfold gainExpectedNonIsolatedLinks
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (hp s)
      apply Finset.sum_le_sum
      intro t _
      apply mul_le_mul_of_nonneg_left _ (hp t)
      rw [gainNonIsolatedLinks,Nat.cast_sum]
      apply Finset.sum_le_sum
      intro e _
      by_cases HE : 2≤(blockers ed (s∩H) e).card
      · have HF : ((blockers ed (s∩H) e).filter (fun f =>
            2≤(blockers ed (s∩H) e).card ∨ 2≤(blockers ed (t∩H) f).card))=
            blockers ed (s∩H) e := Finset.filter_true_of_mem (fun _ _ => Or.inl HE)
        rw [HF]
        dsimp [a]
        exact max_le (by linarith only) (by positivity)
      · have HE' : ((blockers ed (s∩H) e).card:ℝ)≤1 := by
          exact_mod_cast (show (blockers ed (s∩H) e).card≤1 by omega)
        rw [show a s e=0 by unfold a; exact max_eq_right (sub_nonpos.mpr HE')]
        positivity

/-- Actual second inequality of (D) in the manuscript, with M the
expected number of non-isolated links of the original two high
projections of independent draws from p. -/
theorem gain_clip_D_bound_actual (ed : E→Finset V) (H : Finset E) (p : Finset E→ℝ) (y : E→ℝ)
    (ω : ℝ) (hω : 0≤ω) (hp : ∀ s,0≤p s) (hP : ∑ s,p s=1)
    (hy : ∀ e∈H,0≤y e) (hr : ∀ e∈H,1≤(ed e).card)
    (hTarget : ∀ e∈H,marginal p e≤(1+ω/((ed e).card:ℝ)^3)*y e) :
    gainClipD ed H (marginal p) (fun e => min (y e) (marginal p e))≤
      ω*(2*gainHighMoment ed H (marginal p)+gainExpectedNonIsolatedLinks ed H p) := by
  apply gain_clip_D_bound ed H (marginal p) y _ _ hω _ hy hr hTarget
    (gain_blocker_excess_le_expected_edges ed H p hp hP)
  intro e _
  unfold marginal
  exact Finset.sum_nonneg (fun s _ => by split <;> simp [hp])

#print axioms gain_clip_D_bound_actual
end
end FKS
