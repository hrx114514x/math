import Suite.FKSSamplingReducedRootsOperationWidth
import Suite.FKSSamplingExecutableFairHandoff
import Suite.FKSSamplingCapacityCircleStep

namespace FKS
open LeanSuite.SamplingThinning LeanSuite.SamplingRejection
open scoped BigOperators
noncomputable section

theorem capacity_grid_nonneg_numerator (D : ℕ) (q : ℚ)
    (G : denominatorGrid D q) (q0 : 0≤q) :
    ∃ n : ℕ,q*(D:ℚ)=(n:ℚ) := by
  obtain ⟨z,Z⟩:=G
  have h0 : (0:ℚ)≤(z:ℚ) := Z ▸ mul_nonneg q0 (by positivity)
  have H : 0≤z := by exact_mod_cast h0
  exact ⟨z.toNat,by rw [Z,←Int.cast_natCast,Int.toNat_of_nonneg H]⟩

theorem capacity_grid_box_numerator (D : ℕ) (q : ℚ)
    (G : denominatorGrid D q) (q0 : 0≤q) (q1 : q≤1) :
    ∃ n : ℕ,n≤D ∧ q*(D:ℚ)=(n:ℚ) := by
  obtain ⟨n,N⟩:=capacity_grid_nonneg_numerator D q G q0
  refine ⟨n,?_,N⟩
  have z := mul_le_mul_of_nonneg_right q1 (by positivity : (0:ℚ)≤D)
  rw [N,one_mul] at z
  exact_mod_cast z

/-- A single denominator extension handles every requested input mass.
Its binary width is at most the old width plus the input widths. The
subsequent cut-refinement steps preserve this denominator exactly. -/
theorem capacity_common_ticket_grid {J E : Type} [Fintype E]
    (D : ℕ) (D0 : 0<D) (base : J→ℚ) (request : E→ℚ)
    (old_grid : ∀ i,denominatorGrid D (base i)) :
    ∃ S : ℕ,0<S ∧ D∣S ∧
      Nat.clog 2 S≤Nat.clog 2 D+∑ e,Nat.clog 2 (request e).den ∧
      (∀ i,denominatorGrid S (base i)) ∧
      (∀ e,denominatorGrid S (request e)) := by
  classical
  let P := ∏ e,(request e).den
  let S := D*P
  have P0 : 0<P := Finset.prod_pos (fun e _=>(request e).den_pos)
  have PS : P≤2^(∑ e,Nat.clog 2 (request e).den) := by
    rw [←Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun e _=>Nat.le_pow_clog (by decide : 1<2) (request e).den)
  have DS : S≤2^(Nat.clog 2 D+∑ e,Nat.clog 2 (request e).den) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1<2) D) PS
  have d : D∣S := dvd_mul_right _ _
  refine ⟨S,Nat.mul_pos D0 P0,d,(Nat.le_pow_iff_clog_le (by decide : 1<2)).mp DS,
    fun i=>denominatorGrid_multiple d (old_grid i),?_⟩
  intro e
  have de : (request e).den∣P := Finset.dvd_prod_of_mem (fun e=>(request e).den) (Finset.mem_univ e)
  exact denominatorGrid_multiple (de.trans (dvd_mul_left _ _)) (sampling_grid_rat_den (request e))

/-- A contiguous rational mass list whose entries add to one has
exactly D total tickets, rather than merely an upper bound. -/
theorem capacity_grid_total_tickets (D n : ℕ) (p : ℕ→ℚ) (W : ℕ→ℕ)
    (S : ∑ i∈Finset.range n,p i=1)
    (B : ∀ i<n,p i*(D:ℚ)=(W i:ℚ)) :
    capacityTicketPrefix W n=D := by
  have X : ((capacityTicketPrefix W n:ℕ):ℚ)=D := by
    unfold capacityTicketPrefix
    rw [Nat.cast_sum]
    calc
      _ = ∑ i∈Finset.range n,p i*(D:ℚ) := Finset.sum_congr rfl
        (fun i hi=>(B i (Finset.mem_range.mp hi)).symm)
      _ = D := by rw [←Finset.sum_mul,S,one_mul]
  exact_mod_cast X

/-- The rejection sampler can use the constructed grid itself. It need
not multiply the denominators of all the fragments again. -/
theorem capacity_common_ticket_grid_fair_bits {J E : Type} [Fintype E]
    (D : ℕ) (D0 : 0<D) (base : J→ℚ) (request : E→ℚ)
    (old_grid : ∀ i,denominatorGrid D (base i)) :
    ∃ S : ℕ,0<S ∧
      (∀ i,denominatorGrid S (base i)) ∧ (∀ e,denominatorGrid S (request e)) ∧
      ((Nat.clog 2 S:ℕ):ℝ) * (∑' k : ℕ,(1-(S:ℝ)/(roundSize S:ℝ))^k) ≤
        2*(((Nat.clog 2 D+∑ e,Nat.clog 2 (request e).den : ℕ):ℝ)) := by
  obtain ⟨S,P,_,B,G,W⟩:=capacity_common_ticket_grid D D0 base request old_grid
  refine ⟨S,P,G,W,(fair_sampler_expected_bits S P).trans ?_⟩
  have R : ((Nat.clog 2 S:ℕ):ℝ)≤((Nat.clog 2 D+∑ e,Nat.clog 2 (request e).den:ℕ):ℝ) := by
    exact_mod_cast B
  exact mul_le_mul_of_nonneg_left R (by norm_num)

#print axioms capacity_common_ticket_grid
#print axioms capacity_grid_box_numerator
#print axioms capacity_grid_total_tickets
#print axioms capacity_common_ticket_grid_fair_bits
end
end FKS
