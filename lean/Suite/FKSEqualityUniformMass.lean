import Suite.FKSGram
import Suite.FKSCriticalSetup

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Intersection in every distinct pair leaves an additional k−1
units on the diagonal. This is the rigorous pressure inequality used
at the start of the projective-plane equality proof. -/
theorem intersecting_uniform_edge_pressure (ed : E → Finset V)
    (x : E → ℝ) (k : ℕ) (hx : Feasible ed x)
    (hk : ∀ e, (ed e).card = k)
    (hcl : ∀ e f, (ed e ∩ ed f).Nonempty) (e : E) :
    (∑ f, x f) + ((k:ℝ)-1)*x e ≤ k := by
  classical
  have hov (f : E) : (if f=e then (k:ℝ)*x f else x f) ≤ overlap ed e f*x f := by
    by_cases h : f=e
    · subst f
      simp [overlap,hk e]
    · rw [if_neg h]
      have H : (1:ℝ) ≤ overlap ed e f := by
        unfold overlap
        exact_mod_cast (Finset.card_pos.mpr (hcl e f))
      simpa using mul_le_mul_of_nonneg_right H (hx.1 f)
  have Hsum := Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun f _ => hov f)
  have hsplit : (∑ f, if f=e then (k:ℝ)*x f else x f) =
      (∑ f, x f) + ((k:ℝ)-1)*x e := by
    calc
      _ = ∑ f, (x f + if f=e then ((k:ℝ)-1)*x f else 0) := by
        apply Finset.sum_congr rfl
        intro f _
        by_cases H : f=e <;> simp [H] <;> ring
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [hsplit] at Hsum
  exact Hsum.trans (by simpa [hk e] using overlap_load_bound ed x hx e)

theorem intersecting_uniform_fractional_cap (ed : E → Finset V)
    (x : E → ℝ) (k : ℕ) (hx : Feasible ed x) (hk0 : 2 ≤ k)
    (hk : ∀ e, (ed e).card = k)
    (hcl : ∀ e f, (ed e ∩ ed f).Nonempty)
    (hbig : (k:ℝ)-1 < ∑ e, x e) (e : E) :
    x e < 1/((k:ℝ)-1) := by
  have hn : (2:ℝ) ≤ k := by exact_mod_cast hk0
  apply (lt_div_iff₀ (by linarith only [hn])).mpr
  have H := intersecting_uniform_edge_pressure ed x k hx hk hcl e
  nlinarith only [H,hbig]

/-- Every tight point now has at least k incident edge labels, using
only the actual strict edge cap, not any graph regularity. -/
theorem tight_uniform_point_degree (ed : E → Finset V)
    (x : E → ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hcap : ∀ e, x e < 1/((k:ℝ)-1)) (v : V)
    (htight : (∑ e ∈ vertexRow ed v, x e) = 1) :
    k ≤ (vertexRow ed v).card := by
  let R := vertexRow ed v
  have hr : R.Nonempty := by
    by_contra H
    have He : R=∅ := Finset.not_nonempty_iff_eq_empty.mp H
    change (∑ e ∈ R,x e) = 1 at htight
    simp [He] at htight
  obtain ⟨e,he⟩ := hr
  have H := Finset.sum_lt_sum (s:=R) (fun f _ => (hcap f).le) ⟨e,he,hcap e⟩
  change (∑ e ∈ R,x e) = 1 at htight
  rw [htight,Finset.sum_const,nsmul_eq_mul] at H
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have H2 : (k:ℝ)-1 < R.card := by
    have hh : (R.card:ℝ)*(1/((k:ℝ)-1)) = (R.card:ℝ)/((k:ℝ)-1) := by ring
    rw [hh] at H
    simpa only [one_mul] using (lt_div_iff₀ (by linarith only [hk'] : 0 < (k:ℝ)-1)).mp H
  have HH : k-1 < R.card := by
    exact_mod_cast (show ((k-1 : ℕ):ℝ) < (R.card:ℝ) from by
      rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
      exact H2)
  change k ≤ R.card
  omega

#print axioms intersecting_uniform_edge_pressure
#print axioms intersecting_uniform_fractional_cap
#print axioms tight_uniform_point_degree
end
end FKS
