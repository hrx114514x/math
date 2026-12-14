import Suite.PrattResumeActualStateIndex

namespace Pratt
open scoped BigOperators
noncomputable section

def prattGoodResidues (P : ℕ) : Finset ℕ :=
  (Finset.range P).filter (fun q=>q.Coprime P)

theorem pratt_mod_coprime (P a : ℕ) : (a%P).Coprime P ↔ a.Coprime P := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm a P, Nat.gcd_rec P a]

private theorem pratt_residue_next (P q m : ℕ) : (m*(q%P)+1)%P=(m*q+1)%P := by
  have H : Nat.ModEq P (q%P) q := by simp [Nat.ModEq,Nat.mod_mod]
  exact (H.mul_left m).add_right 1

theorem pratt_modular_recurrence (P : ℕ) (M : Finset ℕ) (w : ℕ → ℝ)
    (n q : ℕ) :
    prattFiniteStateMass M (fun p=>p.Coprime P) (fun m p=>(m*p+1)%P) w n (q%P) =
      prattFiniteStateMass M (fun p=>p.Coprime P) (fun m p=>m*p+1) w n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [prattFiniteStateMass,pratt_residue_next,pratt_mod_coprime,ih]

theorem pratt_actual_modular_run_mass (P : ℕ) (hP : 0<P) (M : Finset ℕ) (w : ℕ → ℝ)
    (n q : ℕ) (hq : q.Coprime P) :
    ∑ p∈prattGoodResidues P,
      prattSingleEdgePath (prattGoodResidues P)
        (prattTransitionKernel M (fun p=>p.Coprime P) (fun m a=>(m*a+1)%P) w) n (q%P) p =
      prattFiniteStateMass M (fun p=>p.Coprime P) (fun m a=>m*a+1) w n q := by
  rw [pratt_finite_state_paths_exact,pratt_modular_recurrence]
  · intro a m hm ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hP),ha⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hP),(pratt_mod_coprime _ _).mpr hq⟩

#print axioms pratt_actual_modular_run_mass
end
end Pratt
