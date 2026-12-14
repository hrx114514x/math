import Suite.PrattMomentCut
import Suite.PrattV14FrequencyCongruence
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
variable {ι P : Type*} [Fintype ι] [DecidableEq ι]

/-- Deterministic large half of denominator slots, each exporting at
    least half of its incident log weight to a free outside occurrence. -/
theorem momentCut_large_side (edges : Finset P) (E : P→Finset ι) (w : P→ℝ)
    (hw : ∀ p∈edges,0≤w p)
    (hOcc : ∀ p∈edges, ∀ i∈E p,∃ j∈E p,j≠i) :
    ∃ T : Finset ι, Fintype.card ι ≤ 2*T.card ∧ ∀ i∈T,
      (∑ p∈edges.filter (fun p => i∈E p),w p) ≤
        2*(∑ p∈edges.filter (fun p => i∈E p ∧ ∃ j∈E p,j∉T),w p) := by
  classical
  obtain ⟨c,hc⟩ := momentCut_exists edges E w hw hOcc
  let T0 := Finset.univ.filter (fun i => c i=false)
  let T1 := Finset.univ.filter (fun i => c i=true)
  have Hcard : T0.card+T1.card=Fintype.card ι := by
    have H := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
      (fun i=>c i=false) (fun _ => (1:ℕ))
    have HT : (Finset.univ : Finset ι).filter (fun i => ¬c i=false)=T1 := by
      ext i
      cases h : c i <;> simp [T1,h]
    simpa [T0,HT] using H
  have Hside : ∃ b : Bool, Fintype.card ι ≤
      2*((Finset.univ : Finset ι).filter (fun i=>c i=b)).card := by
    by_cases H : T0.card≤T1.card
    · exact ⟨true,by change Fintype.card ι≤2*T1.card;omega⟩
    · exact ⟨false,by change Fintype.card ι≤2*T0.card;omega⟩
  obtain ⟨b,hb⟩ := Hside
  let T := (Finset.univ : Finset ι).filter (fun i=>c i=b)
  refine ⟨T,hb,fun i hi => ?_⟩
  have hib : c i=b := (Finset.mem_filter.mp hi).2
  let s := edges.filter (fun p=>i∈E p)
  have Hex (p : P) (hp : p∈s) :
      (∃ x ∈ E p,∃ y∈E p,c x≠c y) ↔ (∃ j∈E p,j∉T) := by
    constructor
    · rintro ⟨x,hx,y,hy,Hxy⟩
      by_cases Hx : x∈T
      · refine ⟨y,hy,fun Hy=>Hxy ?_⟩
        exact (Finset.mem_filter.mp Hx).2.trans (Finset.mem_filter.mp Hy).2.symm
      · exact ⟨x,hx,Hx⟩
    · rintro ⟨x,hx,Hx⟩
      exact ⟨i,(Finset.mem_filter.mp hp).2,x,hx,
        fun H => Hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.symm.trans hib⟩)⟩
  have HQ : (∑ p∈s,momentCutWeight E w c p) =
      ∑ p∈edges.filter (fun p => i∈E p ∧ ∃ j∈E p,j∉T),w p := by
    symm
    have HS : edges.filter (fun p => i∈E p ∧ ∃ j∈E p,j∉T) =
      s.filter (fun p=> ∃ j∈E p,j∉T) := by simp [s,Finset.filter_filter]
    rw [HS,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    unfold momentCutWeight
    by_cases H : ∃ j∈E p,j∉T
    · simp [H,(Hex p hp).mpr H]
    · have HN : ¬∃ x∈E p,∃ y∈E p,c x≠c y := fun HH=>H ((Hex p hp).mp HH)
      rw [if_neg H,if_neg HN]
  have H := hc i
  change (∑ p∈s,w p) ≤ 2*(∑ p∈s,momentCutWeight E w c p) at H
  rwa [HQ] at H

/-- Exact stronger divisor conclusion for the high-moment denominators:
    selected slots can all use outside occurrences for the primes
    whose product d_i satisfies r_i≤d_i². At least half the slots are selected. -/
theorem squarefree_moment_selected_divisors (r : ι→ℕ) (hS : ∀ i, Squarefree (r i))
    (hOcc : ∀ i p, p∈(r i).primeFactors → ∃ j, j≠i ∧ p∈(r j).primeFactors) :
    ∃ T : Finset ι, Fintype.card ι ≤ 2*T.card ∧ ∀ i∈T,
      r i ≤ (∏ p∈(r i).primeFactors.filter (fun p=> ∃ j∉T,p∈(r j).primeFactors),p)^2 := by
  classical
  let E (p : ℕ) := Finset.univ.filter (fun i => p∈(r i).primeFactors)
  let P : Finset ℕ := Finset.univ.biUnion (fun i => (r i).primeFactors)
  have hW (p : ℕ) (hp : p∈P) : 0≤Real.log p := by
    obtain ⟨i,_,H⟩ := Finset.mem_biUnion.mp hp
    exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors H).one_lt.le)
  obtain ⟨T,hT,hmass⟩ := momentCut_large_side P E (fun p => Real.log p) hW (fun p hp i hi => by
    obtain ⟨j,hji,hj⟩ := hOcc i p (Finset.mem_filter.mp hi).2
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,hji⟩)
  refine ⟨T,hT,fun i hi => ?_⟩
  have H₁ : P.filter (fun p => i∈E p)=(r i).primeFactors := by
    ext p
    simp only [E,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩,h⟩⟩
  let U := (r i).primeFactors.filter (fun p => ∃ j∉T,p∈(r j).primeFactors)
  have H₂ : P.filter (fun p => i∈E p ∧ ∃ j∈E p,j∉T)=U := by
    ext p
    rw [show U=(r i).primeFactors.filter _ from rfl,← H₁]
    simp only [E,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hp,hi,j,hj,hj'⟩
      exact ⟨⟨hp,hi⟩,j,hj',hj⟩
    · rintro ⟨⟨hp,hi⟩,j,hj,hj'⟩
      exact ⟨hp,hi,j,hj',hj⟩
  have HR := hmass i hi
  rw [H₁,H₂] at HR
  have hz (p : ℕ) (hp : p∈(r i).primeFactors) : (p:ℝ)≠0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have HU : (0:ℝ)<(∏ p∈U,p:ℕ) := by
    exact_mod_cast (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos) :
      0<(∏ p∈U,p:ℕ))
  rw [← Real.log_prod _ _ hz,← Real.log_prod _ _ (fun p hp=>hz p (Finset.mem_filter.mp hp).1),
    ← Nat.cast_prod,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (hS i)] at HR
  have HR' : Real.log (r i) ≤ Real.log (((∏ p∈U,p:ℕ):ℝ)^2) := by
    rw [Real.log_pow]
    exact HR
  have HE := Real.exp_le_exp.mpr HR'
  rw [Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (hS i).ne_zero),Real.exp_log (pow_pos HU _)] at HE
  exact_mod_cast HE

#print axioms momentCut_large_side
#print axioms squarefree_moment_selected_divisors
end
end Pratt
