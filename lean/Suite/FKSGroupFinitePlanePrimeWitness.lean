import Suite.FKSGroupFinitePlaneCertificate
import Suite.FKSGroupCapacityGainSharpExponent
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- Euclid's theorem and the explicit finite-field chart give actual
certified projective planes of arbitrarily large line size. -/
theorem exists_finite_plane_line_size_ge (N : ℕ) :
    ∃ (V E : Type) (_ : DecidableEq V) (_ : Fintype V)
      (_ : DecidableEq E) (_ : Fintype E) (ed : E→Finset V) (x : E→ℝ)
      (S : SupportedPlane ed x), N≤S.k := by
  classical
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes N
  letI : Fact q.Prime := ⟨hp⟩
  letI : NeZero q := ⟨hp.ne_zero⟩
  let K := ZMod q
  let T := FinitePlaneChart.Datum K
  let S := FinitePlaneChart.supportedPlane K
  refine ⟨T,T,inferInstance,inferInstance,inferInstance,inferInstance,
    FinitePlaneChart.line (K:=K),(fun _ => 1/((Fintype.card K+1:ℕ):ℝ)),S,?_⟩
  change N≤Fintype.card (ZMod q)+1
  rw [ZMod.card]
  omega

/-- The universal rank-only relative improvement cannot have any
fixed real exponent below three. Witnesses are concrete feasible
intersecting positive finite hypergraphs with no literal plane. -/
theorem no_universal_no_plane_gain_below_cubic (c s : ℝ) (hc : 0<c) (hs : s<3) :
    ∃ (V E : Type) (_ : DecidableEq V) (_ : Fintype V)
      (_ : DecidableEq E) (_ : Fintype E) (ed : E→Finset V) (x : E→ℝ),
      Feasible ed x ∧ (∀ e,2≤(ed e).card ∧ 0<x e ∧ ¬HasPositiveLiteralPlane ed x e) ∧
      (∀ e f,e≠f→¬Disjoint (ed e) (ed f)) ∧
      ¬∃ p : Finset E→ℝ,Law ed p ∧
        ∀ e,(1+c/((ed e).card:ℝ)^s)*(discount (ed e).card*x e)≤marginal p e := by
  classical
  obtain ⟨N,hN⟩ := enlarged_plane_exponent_obstruction c s hc hs
  obtain ⟨V,E,_,_,_,_,ed,x,S,hS⟩ := exists_finite_plane_line_size_ge N
  have HE : 0<Fintype.card E := by rw [S.label_count]; omega
  obtain ⟨special⟩ := Fintype.card_pos_iff.mp HE
  refine ⟨Option V,E,inferInstance,inferInstance,inferInstance,inferInstance,enlargePlaneLine ed special,x,
    enlarged_plane_feasible ed x S special,?_,enlarged_plane_is_intersecting ed x S special,?_⟩
  · intro e
    have Hrank : 2≤(enlargePlaneLine ed special e).card := by
      rw [enlargePlaneLine_rank,S.rank_exact]
      exact S.two_le.trans (Nat.le_add_right _ _)
    have hPos : 0<x e := by
      rw [S.weight_exact]
      exact div_pos one_pos (by exact_mod_cast (show 0<S.k by have := S.two_le; omega))
    exact ⟨Hrank,hPos,enlarged_plane_has_no_positive_literal_plane ed x S special e⟩
  · rintro ⟨p,hp,hGain⟩
    exact hN V E ed x S hS special p hp hGain

/-- The same counterexample makes the cubic scale of the local
near-clique rigidity tolerance necessary. -/
theorem exists_no_plane_clique_cubic_deficit (N : ℕ) :
    ∃ (V E : Type) (_ : DecidableEq V) (_ : Fintype V)
      (_ : DecidableEq E) (_ : Fintype E) (ed : E→Finset V) (x : E→ℝ) (k : ℕ),
      N≤k ∧ 2≤k ∧ Feasible ed x ∧
      (∀ e,k≤(ed e).card ∧ (ed e).card≤k+1 ∧ 0<x e ∧ ¬HasPositiveLiteralPlane ed x e) ∧
      (∀ e f,e≠f→¬Disjoint (ed e) (ed f)) ∧
      1-(∑ e,discount (ed e).card*x e)≤2/(k:ℝ)^3 := by
  classical
  obtain ⟨V,E,_,_,_,_,ed,x,S,hS⟩ := exists_finite_plane_line_size_ge N
  have HE : 0<Fintype.card E := by rw [S.label_count]; omega
  obtain ⟨special⟩ := Fintype.card_pos_iff.mp HE
  refine ⟨Option V,E,inferInstance,inferInstance,inferInstance,inferInstance,
    enlargePlaneLine ed special,x,S.k,hS,S.two_le,enlarged_plane_feasible ed x S special,?_,
    enlarged_plane_is_intersecting ed x S special,enlarged_plane_deficit_le_rank_cubed ed x S special⟩
  intro e
  have HR : S.k≤(enlargePlaneLine ed special e).card ∧ (enlargePlaneLine ed special e).card≤S.k+1 := by
    rw [enlargePlaneLine_rank,S.rank_exact]
    split <;> omega
  have hPos : 0<x e := by
    rw [S.weight_exact]
    exact div_pos one_pos (by exact_mod_cast (show 0<S.k by have := S.two_le; omega))
  exact ⟨HR.1,HR.2,hPos,enlarged_plane_has_no_positive_literal_plane ed x S special e⟩

#print axioms exists_finite_plane_line_size_ge
#print axioms no_universal_no_plane_gain_below_cubic
#print axioms exists_no_plane_clique_cubic_deficit
end
end FKS
