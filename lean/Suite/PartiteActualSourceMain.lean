import Suite.PartiteActualCapacity

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem partite_actual_weighted_four_local (edges : E→Finset V)
    (loc : PartiteFourLocal edges) (b : V→ℕ) (x w : E→ℝ) (hx : CapacityFeasible edges b x) :
    ∃ m : Finset E,CapacityMatching edges b m ∧
      (∑ e,w e*x e)≤∑ e∈m,((edges e).card-1:ℝ)*w e := by
  classical
  obtain ⟨p,hp,hm⟩:=partite_actual_integer_capacity_four_local edges loc b x hx
  let a (e : E) := ((edges e).card-1:ℝ)*w e
  let Q := ∑ e,w e*x e
  let score (m : Finset E) := ∑ e∈m,a e
  have H : (∑ m,p m * score m)=Q := by
    unfold score Q
    rw [expected_additive_statistic]
    apply Finset.sum_congr rfl
    intro e _
    rw [hm]
    unfold partiteTarget partiteDiscount a
    have R : (4:ℝ)≤(edges e).card := by exact_mod_cast loc.1 e
    field_simp [show ((edges e).card:ℝ)-1≠0 by linarith only [R]] <;> ring
  by_contra! no
  have hp' : ∃ m,0<p m := by
    by_contra! z
    have zz (m : Finset E) : p m=0 := le_antisymm (z m) (hp.1 m)
    have n := hp.2.1
    simp [zz] at n
  obtain ⟨m,mp⟩:=hp'
  have smaller (j : Finset E) (_ : j∈Finset.univ) : p j*score j≤p j*Q := by
    rcases (hp.1 j).lt_or_eq with J|J
    · exact mul_le_mul_of_nonneg_left (no j (hp.2.2 j J)).le J.le
    · simp [←J]
  have Z := Finset.sum_lt_sum smaller
    ⟨m,Finset.mem_univ _,mul_lt_mul_of_pos_left (no m (hp.2.2 m mp)) mp⟩
  rw [H,←Finset.sum_mul,hp.2.1,one_mul] at Z
  exact (lt_irrefl _ Z)

theorem partite_fixed_four_implies_local (edges : E→Finset V)
    (rank : ∀ e,4≤(edges e).card) (T : Fin 4→Finset V)
    (D : Pairwise fun i j=>Disjoint (T i) (T j))
    (H : ∀ i e,(edges e∩T i).card=1) :
    PartiteFourLocal edges := ⟨rank,fun _ _ _=>⟨T,D,fun i e _=>H i e⟩⟩

theorem partite_actual_source_main
    (edges : E→Finset V) (loc : PartiteFourLocal edges) (b : V→ℕ) (x : E→ℝ)
    (hx : CapacityFeasible edges b x) :
    (∃ p : Finset E→ℝ,CapacityLaw edges b p ∧
      ∀ e,marginal p e=x e/((edges e).card-1:ℝ)) ∧
    ∀ w : E→ℝ,∃ m : Finset E,CapacityMatching edges b m ∧
      (∑ e,w e*x e)≤∑ e∈m,((edges e).card-1:ℝ)*w e := by
  refine ⟨?_,fun w=>partite_actual_weighted_four_local edges loc b x w hx⟩
  obtain ⟨p,P,M⟩:=partite_actual_integer_capacity_four_local edges loc b x hx
  refine ⟨p,P,fun e=>?_⟩
  rw [M,partiteTarget,partiteDiscount,one_div,mul_comm,div_eq_mul_inv]

#print axioms partite_actual_source_main
end
end FKS
