import Suite.FKSGroupCapacityStrictSingleton
import Suite.FKSGroupCapacityExtreme

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- First geometric step of the integer-capacity face theorem: no basic
solution maximizing a price strictly positive on the singleton labels
can assign a fractional value to any such label. -/
theorem capacity_basic_support_singleton_integral (ed : E→Finset V) (b : V→ℕ) (x h : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty)
    (H : x∈(capacitySet ed b).extremePoints ℝ)
    (hs : SupportsCapacityPrice ed b h (fun e => discount (ed e).card*x e))
    (e : E) (v : V) (hev : ed e={v}) (hh : 0<h e) :
    x e=0 ∨ x e=1 := by
  classical
  by_contra! hn
  have hx : CapacityFeasible ed b x := H.1
  have he : 0<x e ∧ x e<1 :=
    ⟨lt_of_le_of_ne (hx.1 e).1 (Ne.symm hn.1),lt_of_le_of_ne (hx.1 e).2 hn.2⟩
  let L := ∑ f ∈ incidentEdges (fun f : BigEdge ed => ed f.1) v,x f.1
  have hLi : L=(⌊L⌋₊:ℝ) :=
    capacity_support_singleton_requires_integer_big_load ed b x h hne hx hs e v hev he.2 hh
  have hfull : L+(∑ f : OneEdge ed v,x f.1)=(b v:ℝ) :=
    (capacity_load_split ed x hne v).trans
      (capacity_extreme_fractional_singleton_tight ed b x H v e hev he)
  let E₀ : OneEdge ed v := ⟨e,hev⟩
  let T : Finset (OneEdge ed v) := Finset.univ.erase E₀
  let U := T.filter (fun f => x f.1=1)
  have Hsum : (∑ f∈T,x f.1)=(U.card:ℝ) := by
    dsimp [U]
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro f hf
    have hfe : f.1≠e := fun Q => (Finset.mem_erase.mp hf).1 (Subtype.ext Q)
    by_cases H0 : x f.1=0
    · simp [H0]
    by_cases H1 : x f.1=1
    · simp [H1]
    have Hfrac : 0<x f.1 ∧ x f.1<1 :=
      ⟨lt_of_le_of_ne (hx.1 f.1).1 (Ne.symm H0),lt_of_le_of_ne (hx.1 f.1).2 H1⟩
    exact (hfe (capacity_extreme_fractional_parallel_unique ed b x H f.1 e
      (f.2.trans hev.symm) Hfrac he)).elim
  have HE := Finset.sum_erase_add (Finset.univ : Finset (OneEdge ed v))
    (fun f => x f.1) (Finset.mem_univ E₀)
  change (∑ f∈T,x f.1)+x e=∑ f : OneEdge ed v,x f.1 at HE
  rw [Hsum] at HE
  let N := ⌊L⌋₊+U.card
  have hN : (N:ℝ)+x e=(b v:ℝ) := by
    simp only [N,Nat.cast_add]
    linarith only [hLi,hfull,HE]
  have hlt : N < b v := by
    have hb : (N:ℝ)<(b v:ℝ) := by linarith only [hN,he.1]
    exact_mod_cast hb
  have hbig : (N:ℝ)+1≤(b v:ℝ) := by exact_mod_cast (show N+1≤b v by omega)
  linarith only [hN,hbig,he.2]

#print axioms capacity_basic_support_singleton_integral
end
end FKS
