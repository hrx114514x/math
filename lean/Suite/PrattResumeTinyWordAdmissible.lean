import Suite.PrattResumeTrieValidDecoration
import Suite.PrattResumeActualWordLocal
import Suite.PrattResumeActualRouteWords

namespace Pratt
noncomputable section

theorem pratt_actual_tiny_residue_word_admissible (Y : ℕ) (M : Finset ℕ) (q : ℕ) (w : List ℕ)
    (hM : ∀ m∈w,m∈M)
    (hWin : ∀ i ≤ w.length,Y<readPrimePath q (w.take i) ∧ (readPrimePath q (w.take i)).Prime) :
    let P := prattCutoffModulus Y
    prattWordAdmissible M (fun p=>p.Coprime P) (fun m a=>(m*a+1)%P) (q%P) w := by
  dsimp only
  let P := prattCutoffModulus Y
  induction w generalizing q with
  | nil => trivial
  | cons m w ih =>
    have H : Nat.ModEq P (q%P) q := by simp [Nat.ModEq]
    have HE : (m*(q%P)+1)%P=(m*q+1)%P := (H.mul_left m).add_right 1
    change m∈M ∧ ((m*(q%P)+1)%P).Coprime P ∧
      prattWordAdmissible M (fun p=>p.Coprime P) (fun m a=>(m*a+1)%P) ((m*(q%P)+1)%P) w
    rw [HE]
    have H' : Y<m*q+1 ∧ (m*q+1).Prime := hWin 1 (by simp)
    exact ⟨hM m (by simp),(pratt_mod_coprime _ _).mpr (pratt_prime_cutoff_coprime Y _ H'.2 H'.1),
      ih (m*q+1) (fun k hk=>hM k (List.mem_cons_of_mem _ hk)) (fun i hi=>hWin (i+1) (by
        simp only [List.length_cons]
        omega))⟩

#print axioms pratt_actual_tiny_residue_word_admissible
end
end Pratt
