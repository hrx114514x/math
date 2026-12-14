import Suite.RankV10MaximalMinorIdealChanges

open scoped Matrix BigOperators
namespace PPTRank
set_option maxHeartbeats 2000000

private theorem finite_prod_mem_ideal_pow {R ι : Type*} [CommRing R]
    (m : Ideal R) (s : Finset ι) (a : ι → R)
    (ha : ∀ i ∈ s, a i ∈ m) : (∏ i ∈ s, a i) ∈ m^s.card := by
  classical
  have h := Ideal.prod_mem_prod (I := fun _ : ι => m) (x:=a) ha
  simpa using h

private theorem finite_prod_congr_ideal_pow {R ι : Type*} [CommRing R]
    (m : Ideal R) (s : Finset ι) (a b : ι → R)
    (ha : ∀ i ∈ s, a i ∈ m) (hb : ∀ i ∈ s, b i ∈ m)
    (hab : ∀ i ∈ s, a i - b i ∈ m^2) :
    (∏ i ∈ s, a i) - ∏ i ∈ s, b i ∈ m^(s.card+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_not_mem hi,Finset.prod_insert hi,Finset.prod_insert hi]
    have hea := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have heb := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have h1 := Ideal.mul_mem_mul (hab i (Finset.mem_insert_self i s))
      (finite_prod_mem_ideal_pow m s a hea)
    have h2 := Ideal.mul_mem_mul (hb i (Finset.mem_insert_self i s))
      (ih hea heb fun j hj => hab j (Finset.mem_insert_of_mem hj))
    have h1' : (a i - b i) * (∏ j ∈ s, a j) ∈ m^(s.card+1+1) := by
      rw [← pow_add] at h1
      rw [show 2+s.card = s.card+1+1 by omega] at h1
      exact h1
    have h2' : b i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j) ∈ m^(s.card+1+1) := by
      rw [show m * m^(s.card+1) = m^(1+(s.card+1)) by rw [pow_add m 1 (s.card+1),pow_one]] at h2
      rw [show 1+(s.card+1) = s.card+1+1 by omega] at h2
      exact h2
    convert (m^(s.card+1+1)).add_mem h1' h2' using 1 <;> ring

/-- If entries of a k×k matrix lie in the maximal ideal, changing
them at order two does not change the degree-k determinant class. -/
theorem determinant_congr_mod_next_ideal_power {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (m : Ideal R) (A B : Matrix ι ι R)
    (ha : ∀ i j, A i j ∈ m) (hb : ∀ i j, B i j ∈ m)
    (hab : ∀ i j, A i j-B i j ∈ m^2) :
    A.det - B.det ∈ m^(Fintype.card ι+1) := by
  classical
  rw [Matrix.det_apply,Matrix.det_apply,← Finset.sum_sub_distrib]
  apply Ideal.sum_mem
  intro e _
  rw [← smul_sub]
  rw [Units.smul_def,zsmul_eq_mul]
  apply Ideal.mul_mem_left
  simpa using finite_prod_congr_ideal_pow m Finset.univ
    (fun i => A (e i) i) (fun i => B (e i) i)
    (fun i _ => ha _ _) (fun i _ => hb _ _) (fun i _ => hab _ _)

/-- A Schur correction through off-diagonal entries of order at least
one is of order two, with no analytic inversion argument required. -/
theorem schur_correction_mem_ideal_square {R P I J : Type*} [CommRing R] [Fintype P]
    (m : Ideal R) (C : Matrix I P R) (X : Matrix P P R) (B : Matrix P J R)
    (hC : ∀ i p, C i p ∈ m) (hB : ∀ p j, B p j ∈ m) (i : I) (j : J) :
    (C*X*B) i j ∈ m^2 := by
  rw [Matrix.mul_apply,pow_two]
  apply Ideal.sum_mem
  intro p _
  apply Ideal.mul_mem_mul _ (hB _ _)
  rw [Matrix.mul_apply]
  apply Ideal.sum_mem
  intro r _
  apply Ideal.mul_mem_right
  exact hC _ _

#print axioms determinant_congr_mod_next_ideal_power
#print axioms schur_correction_mem_ideal_square
end PPTRank
