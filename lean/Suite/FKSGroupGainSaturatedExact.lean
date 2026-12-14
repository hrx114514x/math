import Suite.FKSGroupGainSaturatedInheritance
import Suite.FKSGroupGainStrongAllBasic

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- The saturation predicate used in the strict-gain theorem is
equivalent to the manuscript's zero-deficit literal plane condition. -/
theorem gain_saturated_iff_literal_zero_deficit (ed : E→Finset V) (x : E→ℝ)
    (hx : Feasible ed x) (e : E) :
    GainSupportedSaturatedPlane ed x e ↔
      ∃ (S : Finset E) (k : ℕ), e∈S ∧
        (∃ P : SupportedPlane (fun j : ↥S=>ed j.1) (fun _=>1/(k:ℝ)),P.k=k) ∧
        rankFactor k-∑ j∈S,x j=0 := by
  classical
  constructor
  · rintro ⟨S,he,⟨P⟩⟩
    let k := P.k
    have hw : (fun j : ↥S=>x j.1)=(fun _=>1/(k:ℝ)) := funext P.weight_exact
    let Q : SupportedPlane (fun j : ↥S=>ed j.1) (fun _=>1/(k:ℝ)) := hw ▸ P
    have HK (a b : ↥S→ℝ) (h : a=b) (p : SupportedPlane (fun j : ↥S=>ed j.1) a) :
        (show SupportedPlane (fun j : ↥S=>ed j.1) b from h ▸ p).k=p.k := by subst b; rfl
    refine ⟨S,k,he,⟨Q,HK _ _ hw P⟩,?_⟩
    have HC : (S.card:ℝ)=(k:ℝ)*((k:ℝ)-1)+1 := by
      have H : S.card=k*(k-1)+1 := by simpa only [k,Fintype.card_coe] using P.label_count
      rw [H,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1≤k from (by decide : 1≤2).trans P.two_le),Nat.cast_one]
    have HS : (∑ j∈S,x j)=(S.card:ℝ)*(1/(k:ℝ)) := by
      rw [Finset.sum_congr rfl (fun j hj=>P.weight_exact (⟨j,hj⟩ : ↥S))]
      simp [nsmul_eq_mul,k]
    have hp : 0<(k:ℝ) := by exact_mod_cast (show 0<k from (by decide : 0<2).trans_le P.two_le)
    rw [HS,HC]
    unfold rankFactor
    field_simp <;> ring
  · rintro ⟨S,k,he,⟨P,hK⟩,hβ⟩
    exact gain_literal_plane_zero_deficit_saturated ed x S k P hK hx hβ e he

#print axioms gain_saturated_iff_literal_zero_deficit
end
end FKS
