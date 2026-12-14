import Suite.PrattV14SieveFourierReduced
import Suite.PrattV14SieveConductors

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000

def sieveFourierTerm (M : Finset ℕ) (q r a : ℕ) : ℂ :=
  if h : Squarefree r then
    letI : NeZero r := ⟨h.ne_zero⟩
    (∑ m∈M, ZMod.stdAddChar ((a:ZMod r)*(m:ZMod r))) *
      ZMod.stdAddChar (-(a:ZMod r)*squarefreeNegInvPerm r h (q:ZMod r))
  else 0

def sievePrimitiveFourier (M : Finset ℕ) (q r : ℕ) : ℂ :=
  ∑ a∈(Finset.range r).filter (fun a=>a.Coprime r), sieveFourierTerm M q r a

theorem reducedSieveFourierTerm_eq_sieveFourierTerm (M : Finset ℕ) (q s : ℕ)
    (hs : Squarefree s) (x : ReducedSieveFrequency s) :
    reducedSieveFourierTerm M q s hs x = sieveFourierTerm M q x.val.1 x.val.2 := by
  rw [sieveFourierTerm,dif_pos (hs.squarefree_of_dvd x.prop.1)]
  rfl

theorem sieve_reduced_sum_divisors (M : Finset ℕ) (q s Z : ℕ)
    (hs : Squarefree s) (hZ : s≤Z) :
    letI := reducedFrequencyFintype s hs.ne_zero
    (∑ x : ReducedSieveFrequency s,reducedSieveFourierTerm M q s hs x) =
      ∑ r∈(Finset.range (Z+1)).filter (fun r=>r∣s),sievePrimitiveFourier M q r := by
  classical
  letI := reducedFrequencyFintype s hs.ne_zero
  let R := (Finset.range (Z+1)).filter (fun r=>r∣s)
  let A (r : ℕ) := (Finset.range r).filter (fun a=>a.Coprime r)
  let P := R.sigma A
  have heq : (∑ r∈R, sievePrimitiveFourier M q r) =
      ∑ x∈P,sieveFourierTerm M q x.1 x.2 := by
    rw [Finset.sum_sigma]
    rfl
  change _ = ∑ r∈R,sievePrimitiveFourier M q r
  rw [heq]
  apply Finset.sum_bij (fun x _ => Sigma.mk x.val.1 x.val.2)
  · intro x _
    apply Finset.mem_sigma.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) x.prop.1).trans hZ)),
      x.prop.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.prop.2.1,x.prop.2.2⟩⟩
  · intro x _ y _ H
    apply Subtype.ext
    exact congrArg (fun z : Sigma fun _ : ℕ => ℕ => (z.1,z.2)) H
  · intro y hy
    obtain ⟨h1,h2⟩ := Finset.mem_sigma.mp hy
    refine ⟨⟨(y.1,y.2), (Finset.mem_filter.mp h1).2,
      Finset.mem_range.mp (Finset.mem_filter.mp h2).1,(Finset.mem_filter.mp h2).2⟩,
      Finset.mem_univ _,?_⟩
    cases y
    rfl
  · intro x _
    exact reducedSieveFourierTerm_eq_sieveFourierTerm M q s hs x

/-- Full original upper-sieve grouping by primitive conductor. It is an
    exact identity for all evaluation points q and all finite intervals;
    c₁ is the zero-frequency weight. -/
theorem upperSieve_fourier_grouped {I : Type*} [Fintype I] [DecidableEq I]
    (B : I→Finset ℕ) (K : I→ℕ) (M : Finset ℕ) (q Z : ℕ)
    (hP : ∀ i p,p∈B i→p.Prime)
    (hZ : ∀ u : UpperSieveChoices B K,upperSieveDenominator u≤Z) :
    (∑ u : UpperSieveChoices B K,
      (upperSieveSign u:ℂ) * (∑ m∈M,
        if (m:ZMod (upperSieveDenominator u)) =
          squarefreeNegInvPerm _ (upperSieveDenominator_squarefree hP u)
            (q:ZMod (upperSieveDenominator u)) then (1:ℂ) else 0)) =
    ∑ r∈Finset.range (Z+1), sieveConductorCoefficient (B:=B) (K:=K) r *
      sievePrimitiveFourier M q r := by
  classical
  rw [← sieveConductorCoefficient_regroup]
  apply Finset.sum_congr rfl
  intro u _
  rw [sieve_congruence_count_reduced M q _ (upperSieveDenominator_squarefree hP u)]
  rw [sieve_reduced_sum_divisors M q _ Z (upperSieveDenominator_squarefree hP u) (hZ u)]
  rw [div_eq_mul_inv,mul_assoc]

#print axioms sieve_reduced_sum_divisors
#print axioms upperSieve_fourier_grouped
end
end Pratt
