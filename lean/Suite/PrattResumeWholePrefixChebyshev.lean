import Suite.PrattResumePrimeDyadBinomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open scoped BigOperators Classical
noncomputable section

def prattActualPrimePrefix (N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter Nat.Prime

/-- A full-prime-prefix upper bound from the elementary primorial
estimate. This suffices for discarding the genuinely small prefix
in the real dyad argument, without assuming PNT. -/
theorem pratt_actual_prime_prefix_chebyshev (N : ℕ) (hN : 2≤N) :
    ((prattActualPrimePrefix N).card:ℝ)≤(2+2*Real.log 4)*(N:ℝ)/Real.log (N:ℝ) := by
  let P := prattActualPrimePrefix N
  let A := P.filter (fun p : ℕ=>(p:ℝ)≤√(N:ℝ))
  let B := P.filter (fun p : ℕ=>¬(p:ℝ)≤√(N:ℝ))
  have N0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have LN0 := Real.log_pos (show (1:ℝ)<(N:ℝ) by exact_mod_cast (show 1<N by omega))
  have θ : (∑ p∈P,Real.log (p:ℝ))≤(N:ℝ)*Real.log 4 := by
    have Q := primorial_le_4_pow N
    have QC : (primorial N:ℝ)≤(4:ℝ)^N := by exact_mod_cast Q
    have L := Real.log_le_log (by exact_mod_cast primorial_pos N : 0<(primorial N:ℝ)) QC
    rw [Real.log_pow] at L
    unfold primorial at L
    change Real.log ((∏ p∈P,p : ℕ):ℝ)≤_ at L
    rw [Nat.cast_prod,Real.log_prod] at L
    · exact L
    · intro p hp
      exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  have hA : (A.card:ℝ)≤√(N:ℝ) := by
    have S : A⊆Finset.Icc 1 ⌊√(N:ℝ)⌋₊ := by
      intro p hp
      obtain ⟨hP,hCut⟩:=Finset.mem_filter.mp hp
      have pp := (Finset.mem_filter.mp hP).2
      exact Finset.mem_Icc.mpr ⟨pp.pos,(Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr hCut⟩
    have C := Finset.card_le_card S
    rw [Nat.card_Icc,Nat.add_sub_cancel] at C
    exact (by exact_mod_cast C : (A.card:ℝ)≤(⌊√(N:ℝ)⌋₊:ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hB : (B.card:ℝ)*(Real.log (N:ℝ)/2)≤(N:ℝ)*Real.log 4 := by
    have each (p : ℕ) (hp : p∈B) : Real.log (N:ℝ)/2≤Real.log (p:ℝ) := by
      have h := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hp).2)
      have z := Real.log_le_log (Real.sqrt_pos.2 N0) h
      rw [Real.sqrt_eq_rpow,Real.log_rpow N0] at z
      linarith
    have Sum := Finset.sum_le_sum each
    simp only [Finset.sum_const,nsmul_eq_mul] at Sum
    refine Sum.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (f:=fun p : ℕ=>Real.log (p:ℝ)) ?_).trans θ)
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos)
  have B' : (B.card:ℝ)≤2*(N:ℝ)*Real.log 4/Real.log (N:ℝ) := by
    apply (le_div_iff₀ LN0).mpr
    nlinarith only [hB]
  have root : √(N:ℝ)≤2*(N:ℝ)/Real.log (N:ℝ) := by
    apply (le_div_iff₀ LN0).mpr
    have LX := Real.log_le_rpow_div N0.le (by norm_num : (0:ℝ)<1/2)
    rw [←Real.sqrt_eq_rpow] at LX
    have LB := mul_le_mul_of_nonneg_left LX (Real.sqrt_nonneg (N:ℝ))
    nlinarith only [LB,Real.sq_sqrt N0.le]
  have cards : ((P.card:ℕ):ℝ)=(A.card:ℝ)+(B.card:ℝ) := by
    have dis : Disjoint A B := Finset.disjoint_left.mpr
      (fun p hA hB => (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp hA).2)
    have union : A ∪ B=P := by
      ext p
      simp only [A,B,Finset.mem_union,Finset.mem_filter]
      tauto
    have H := Finset.card_union_of_disjoint dis
    rw [union] at H
    exact_mod_cast H
  change (P.card:ℝ)≤_
  rw [cards]
  refine (add_le_add (hA.trans root) B').trans_eq ?_
  ring

#print axioms pratt_actual_prime_prefix_chebyshev
end
end Pratt
