import Suite.PrattResumeCarmichaelExcessBudget

namespace Pratt

def carWordSquareFreeEdges (q : ℕ) : List ℕ→Prop
  | [] => True
  | m::w => (¬q^2∣m*q) ∧ carWordSquareFreeEdges (m*q+1) w

theorem carWordExcess_eq_zero_of_squareFree (q : ℕ) (w : List ℕ)
    (W : cutoffPrimeWord 2 q w) (S : carWordSquareFreeEdges q w) :
    carWordExcess q w=0 := by
  induction w generalizing q with
  | nil => rfl
  | cons m w ih =>
    have qP : q.Prime := by simpa [readPrimePath] using (W.2 0 (by simp)).2
    have sq := S.1
    have H : cutoffPrimeWord 2 (m*q+1) w := by
      simpa [readPrimePath] using cutoffPrimeWord_suffix W 1 (by simp)
    have f0 : m.factorization q=0 := by
      by_contra h
      have qD : q∣m := (dvd_pow_self q h).trans (Nat.ordProj_dvd m q)
      obtain ⟨r,e⟩ := qD
      apply sq
      refine ⟨r,?_⟩
      rw [e]
      ring
    rw [carWordExcess,f0,ih _ H S.2,zero_add]

/-- The exact sparse-paper elapsed inequality after a genuine last-low
vertex: the high section has no extra valuation on any high edge. -/
theorem car_elapsed_high_section_of_cut (n q k m : ℕ) (u v : List ℕ)
    (W : cutoffPrimeWord 2 q (u++m::v))
    (elapsed : k≤carElapsedWordBudget n q (u++m::v)-1)
    (hs : carWordSquareFreeEdges (m*readPrimePath q u+1) v) :
    k+1≤v.length+u.length+1+carWordExcess q u+
      m.factorization (readPrimePath q u)+n.factorization (readPrimePath q (u++m::v)) := by
  let r := readPrimePath q u
  have hL : u.length+1≤(u++m::v).length := by simp
  have H := cutoffPrimeWord_suffix W (u.length+1) hL
  have hd : (u++m::v).drop (u.length+1)=v := by simp
  have ht : (u++m::v).take (u.length+1)=u++[m] := by
    rw [List.take_add,List.take_append_of_le_length le_rfl,List.take_length,List.drop_left]
    simp
  rw [ht,hd,readPrimePath_append] at H
  change cutoffPrimeWord 2 (m*r+1) v at H
  have E := carWordExcess_eq_zero_of_squareFree _ _ H hs
  rw [carWordExcess_budget n q _ W,carWordExcess_append,carWordExcess,E,add_zero] at elapsed
  simp only [List.length_append,List.length_cons] at elapsed
  have q0 : 0<n.factorization (readPrimePath q (u++m::v)) ∨
      0<v.length+u.length+1+carWordExcess q u+m.factorization r := Or.inr (by omega)
  omega

/-- Once the lower-section and crossing/terminal hypotheses of the
sparse paper are available, the claimed numerical loss follows on the
same actual word, uniformly in the elapsed time. -/
theorem car_sparse_high_length_real (n q k m : ℕ) (u v : List ℕ)
    (W : cutoffPrimeWord 2 q (u++m::v)) (elapsed : k≤carElapsedWordBudget n q (u++m::v)-1)
    (τ T : ℝ) (hs : carWordSquareFreeEdges (m*readPrimePath q u+1) v)
    (hL : (u.length:ℝ)≤τ*T) (hE : (carWordExcess q u:ℝ)≤τ*T)
    (hM : (m.factorization (readPrimePath q u):ℝ)≤τ*T+1)
    (hP : (n.factorization (readPrimePath q (u++m::v)):ℝ)≤τ*T+1) :
    (k:ℝ)-4*τ*T-3≤(v.length:ℝ) := by
  have H := car_elapsed_high_section_of_cut n q k m u v W elapsed hs
  have E : (k:ℝ)+1≤(v.length:ℝ)+u.length+1+carWordExcess q u+
      m.factorization (readPrimePath q u)+n.factorization (readPrimePath q (u++m::v)) :=
    by exact_mod_cast H
  linarith

#print axioms car_elapsed_high_section_of_cut
#print axioms car_sparse_high_length_real
end Pratt
