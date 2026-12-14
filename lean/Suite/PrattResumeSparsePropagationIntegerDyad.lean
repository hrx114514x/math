import Suite.PrattResumeSparseSquarePropagationAsymptotics

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section

theorem pratt_sparse_terminals_prime (X q j p : ℕ) (hq : q.Prime)
    (hp : p∈prattSparseTerminals X q j) : p.Prime := by
  induction j generalizing q with
  | zero =>
    have he : p=q := Finset.mem_singleton.mp hp
    exact he ▸ hq
  | succ j ih =>
    rw [prattSparseTerminals] at hp
    obtain ⟨m,hm,hh⟩ := Finset.mem_biUnion.mp hp
    exact ih _ (Finset.mem_filter.mp hm).2.1 hh

theorem pratt_sparse_propagated_label_prime {X Y k H p : ℕ}
    (hp : p∈prattSparsePropagatedPowerLabels X Y k H) : p.Prime := by
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨q,hq,hP⟩ := Finset.mem_biUnion.mp hj
  exact pratt_sparse_terminals_prime X q j p (Finset.mem_filter.mp hq).2.1 hP

def prattFiniteIntegerDyadHits (X : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Finset.Ioc X (2*X)).filter (fun n=>∃ p∈P,p∣n)

/-- Exact integer, not independent prime-divisor, model at the dyad. -/
theorem pratt_integer_dyad_hits_from_reciprocal (X : ℕ) (P : Finset ℕ)
    (hP : ∀ p∈P,0<p) :
    ((prattFiniteIntegerDyadHits X P).card:ℝ)≤(2*(X:ℝ))*(∑ p∈P,1/(p:ℝ)) := by
  let D := Finset.Ioc X (2*X)
  let T := Finset.Icc 1 (2*X)
  let f (n p : ℕ) : ℝ := if p∣n then 1 else 0
  have f0 (n p : ℕ) : 0≤f n p := by dsimp [f]; split_ifs <;> norm_num
  have hD : D⊆T := fun n hn => by
    have e := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega,e.2⟩
  have form : ((prattFiniteIntegerDyadHits X P).card:ℝ)=
      ∑ n∈D, if ∃ p∈P,p∣n then 1 else 0 := by
    simp only [prattFiniteIntegerDyadHits,D,Finset.sum_boole]
  rw [form]
  calc
    _≤∑ n∈D,∑ p∈P,f n p := by
      apply Finset.sum_le_sum
      intro n _
      split
      · rename_i e
        obtain ⟨p,hp,hd⟩ := e
        have H := Finset.single_le_sum (f:=fun p=>f n p) (fun p _=>f0 n p) hp
        simpa only [f,if_pos hd] using H
      · exact Finset.sum_nonneg (fun p _=>f0 n p)
    _ = ∑ p∈P,∑ n∈D,f n p := Finset.sum_comm
    _ ≤ ∑ p∈P,2*(X:ℝ)*(1/(p:ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have H := Finset.sum_le_sum_of_subset_of_nonneg hD (fun n _ _=>f0 n p)
      have E : (∑ n∈T,f n p)=((2*X/p:ℕ):ℝ) := by
        simp only [f,T,Finset.sum_boole,pratt_card_positive_multiples_eq _ _ (hP p hp)]
      have R : (((2*X/p:ℕ):ℝ))*(p:ℝ)≤2*(X:ℝ) := by exact_mod_cast Nat.div_mul_le_self (2*X) p
      rw [E] at H
      exact H.trans (by simpa only [div_eq_mul_inv,one_mul] using
        (le_div_iff₀ (by exact_mod_cast hP p hp)).mpr R)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The square-based exclusions now reach the actual uniform integer
dyad with the same quantitative decay, allowing any O(loglog X)
depth. The true prime-outcome comparison is separate. -/
theorem pratt_sparse_propagated_square_integer_dyad (δ C : ℝ)
    (hδ : 0<δ) (hC : 0≤C) :
    ∀ᶠ T : ℝ in atTop, ∀ X Y H : ℕ, 0<X → 2≤Y →
      Real.log (Real.log (((2*X:ℕ):ℝ)))=T →
      Real.exp (T^(1+δ))≤Y → (H:ℝ)≤C*T →
      ((prattFiniteIntegerDyadHits X (prattSparsePropagatedPowerLabels (2*X) Y 2 H)).card:ℝ)/(X:ℝ)
        ≤8*(C+1)*Real.exp (-(T^(1+δ)/2)) := by
  filter_upwards [pratt_sparse_square_actual_propagation_asymptotic δ C hδ hC] with T HT
  intro X Y H X0 Y2 e Yp Ht
  let P := prattSparsePropagatedPowerLabels (2*X) Y 2 H
  have ex : (2:ℕ)≤2*X := by omega
  have M := HT (2*X) Y H ex Y2 e Yp Ht
  have N := pratt_integer_dyad_hits_from_reciprocal X P
    (fun p hp=>(pratt_sparse_propagated_label_prime hp).pos)
  have bound := N.trans (mul_le_mul_of_nonneg_left M (by positivity : 0≤2*(X:ℝ)))
  have x0 : 0<(X:ℝ) := by exact_mod_cast X0
  apply (div_le_iff₀ x0).mpr
  exact bound.trans_eq (by ring)

#print axioms pratt_sparse_propagated_square_integer_dyad
end
end Pratt
