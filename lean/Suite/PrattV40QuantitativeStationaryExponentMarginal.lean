import Suite.PrattV40QuantitativeRowNormalized

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_exponent_marginal_fin :
    ∀ (n : ℕ) (p : Fin n→ℝ), (∀ i,1<p i) →
      ∀ (i : Fin n) (g : ℕ→ℝ≥0∞),
      (∑' k : Fin n→ℕ,(∏ j : Fin n,exponentMass (p j) (k j))*g (k i)) =
        ∑' k : ℕ,exponentMass (p i) k*g k := by
  intro n
  induction n with
  | zero => intro p hp i; exact Fin.elim0 i
  | succ n ih =>
    intro p hp i g
    let F : (Fin (n+1)→ℕ) ≃ ℕ × (Fin n→ℕ) :=
      { toFun := fun f=>(f 0,fun i=>f i.succ)
        invFun := fun z=>Fin.cons z.1 z.2
        left_inv := fun f=>by funext j; exact Fin.cases rfl (fun _=>rfl) j
        right_inv := fun z=>by cases z; simp }
    rw [←F.symm.tsum_eq (fun k=>(∏ j : Fin (n+1),exponentMass (p j) (k j))*g (k i))]
    have hh (z : ℕ × (Fin n→ℕ)) :
        (∏ j : Fin (n+1),exponentMass (p j) ((F.symm z) j)) =
          exponentMass (p 0) z.1 * ∏ j : Fin n,exponentMass (p j.succ) (z.2 j) := by
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hh]
    refine Fin.cases ?_ (fun i=>?_) i
    · change (∑' z : ℕ × (Fin n→ℕ), (exponentMass (p 0) z.1 * ∏ j : Fin n,
        exponentMass (p j.succ) (z.2 j))*g z.1) = _
      have he (z : ℕ × (Fin n→ℕ)) :
          (exponentMass (p 0) z.1*(∏ j : Fin n,exponentMass (p j.succ) (z.2 j)))*g z.1 =
          exponentMass (p 0) z.1*g z.1*(∏ j : Fin n,exponentMass (p j.succ) (z.2 j)) := by ac_rfl
      simp_rw [he]
      rw [ENNReal.tsum_prod' (f:=fun z : ℕ × (Fin n→ℕ)=>exponentMass (p 0) z.1*g z.1*
        (∏ j : Fin n,exponentMass (p j.succ) (z.2 j)))]
      simp only [ENNReal.tsum_mul_left,finite_independent_exponent_mass n (fun j=>p j.succ)
        (fun j=>hp j.succ),mul_one]
    · change (∑' z : ℕ × (Fin n→ℕ), (exponentMass (p 0) z.1 * ∏ j : Fin n,
        exponentMass (p j.succ) (z.2 j))*g (z.2 i)) = _
      simp only [mul_assoc]
      rw [ENNReal.tsum_prod' (f:=fun z : ℕ × (Fin n→ℕ)=>exponentMass (p 0) z.1*
        ((∏ j : Fin n,exponentMass (p j.succ) (z.2 j))*g (z.2 i)))]
      simp only [ENNReal.tsum_mul_left,ih (fun j=>p j.succ) (fun j=>hp j.succ) i g]
      rw [ENNReal.tsum_mul_right,exponentMass_tsum (p 0) (hp 0),one_mul]

theorem source_exponent_marginal {ι : Type*} [Fintype ι] (p : ι→ℝ) (hp : ∀ i,1<p i)
    (i : ι) (g : ℕ→ℝ≥0∞) :
    (∑' k : ι→ℕ,(∏ j : ι,exponentMass (p j) (k j))*g (k i)) =
      ∑' k : ℕ,exponentMass (p i) k*g k := by
  let E := Fintype.equivFin ι
  let F := Equiv.arrowCongr E (Equiv.refl ℕ)
  rw [←F.symm.tsum_eq (fun k => (∏ j : ι,exponentMass (p j) (k j))*g (k i))]
  have he (k : Fin (Fintype.card ι)→ℕ) :
      (∏ j : ι,exponentMass (p j) ((F.symm k) j)) =
        ∏ j : Fin (Fintype.card ι),exponentMass (p (E.symm j)) (k j) := by
    apply Fintype.prod_equiv E
    intro j
    simp [F]
  simp_rw [he]
  exact (source_exponent_marginal_fin _ (fun j=>p (E.symm j)) (fun j=>hp _) (E i) g).trans
    (by simp [F,E])

#print axioms source_exponent_marginal
end
end QuantitativePratt
