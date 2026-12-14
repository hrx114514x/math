import Suite.PrattV40QuantitativeCompoundFrequency
import Suite.PrattV40QuantitativeSingleLargeSieve
import Suite.PrattV40QuantitativeResiduePhaseBridge

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

def nonzeroResidueNumerators (p : ℕ) : Finset ℕ := (Finset.range p).filter (fun a => 0 < a)

def singlePrimeFrequencyGrid (T : Finset ℕ) : Finset SingleFrequencyIndex :=
  (T.sigma nonzeroResidueNumerators).image (fun r => ⟨r.1,r.2⟩)

def orderedDistinctPrimeGrid (T : Finset ℕ) : Finset (ℕ × ℕ) :=
  (T.product T).filter (fun pq => pq.1 ≠ pq.2)

def compoundPrimeFrequencyGrid (T : Finset ℕ) : Finset CompoundFrequencyIndex :=
  ((orderedDistinctPrimeGrid T).sigma (fun pq : ℕ × ℕ =>
      (nonzeroResidueNumerators pq.1).product (nonzeroResidueNumerators pq.2))).image
    (fun r => ⟨r.1.1,r.1.2,r.2.1,r.2.2⟩)

theorem singlePrimeFrequencyGrid_good (T : Finset ℕ) (L : ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≤ L) :
    ∀ i ∈ singlePrimeFrequencyGrid T, i.Good L := by
  intro i hi
  obtain ⟨⟨p,a⟩,h,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hp,ha⟩ := Finset.mem_sigma.mp h
  obtain ⟨hap,ha0⟩ := Finset.mem_filter.mp ha
  exact ⟨(hT p hp).1,ha0,Finset.mem_range.mp hap,(hT p hp).2⟩

theorem compoundPrimeFrequencyGrid_good (T : Finset ℕ) (L : ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≤ L) :
    ∀ i ∈ compoundPrimeFrequencyGrid T, i.Good L := by
  intro i hi
  obtain ⟨⟨⟨p,q⟩,⟨a,b⟩⟩,h,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hpq,hab⟩ := Finset.mem_sigma.mp h
  obtain ⟨hpq,hne⟩ := Finset.mem_filter.mp hpq
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  obtain ⟨hap,ha0⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbq,hb0⟩ := Finset.mem_filter.mp hb
  exact ⟨(hT p hp).1,(hT q hq).1,hne,ha0,Finset.mem_range.mp hap,
    hb0,Finset.mem_range.mp hbq,(hT p hp).2,(hT q hq).2⟩

theorem singlePrimeFrequencyGrid_sum {R : Type*} [AddCommMonoid R]
    (T : Finset ℕ) (f : SingleFrequencyIndex → R) :
    (∑ i ∈ singlePrimeFrequencyGrid T, f i) =
      ∑ p ∈ T, ∑ a ∈ nonzeroResidueNumerators p, f ⟨p,a⟩ := by
  unfold singlePrimeFrequencyGrid
  rw [Finset.sum_image (fun x _ y _ h => by
    apply Sigma.ext (congrArg SingleFrequencyIndex.p h)
    exact heq_of_eq (congrArg SingleFrequencyIndex.a h))]
  exact Finset.sum_sigma _ _ _

theorem compoundPrimeFrequencyGrid_sum {R : Type*} [AddCommMonoid R]
    (T : Finset ℕ) (f : CompoundFrequencyIndex → R) :
    (∑ i ∈ compoundPrimeFrequencyGrid T, f i) =
      ∑ pq ∈ orderedDistinctPrimeGrid T, ∑ a ∈ nonzeroResidueNumerators pq.1,
        ∑ b ∈ nonzeroResidueNumerators pq.2, f ⟨pq.1,pq.2,a,b⟩ := by
  unfold compoundPrimeFrequencyGrid
  rw [Finset.sum_image (fun x _ y _ h => by
    apply Sigma.ext (Prod.ext (congrArg CompoundFrequencyIndex.p h) (congrArg CompoundFrequencyIndex.q h))
    exact heq_of_eq (Prod.ext (congrArg CompoundFrequencyIndex.a h) (congrArg CompoundFrequencyIndex.b h)))]
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl (fun pq _ => ?_)
  exact Finset.sum_product' _ _ (fun a b => f ⟨pq.1,pq.2,a,b⟩)

theorem nonzero_zmod_numerators_sum {R : Type*} [AddCommMonoid R]
    (p : ℕ) [NeZero p] (f : ℕ → R) :
    (∑ a : ZMod p, if a = 0 then 0 else f a.val) = ∑ a ∈ nonzeroResidueNumerators p, f a := by
  have he : ((Finset.univ : Finset (ZMod p)).filter (fun a => a ≠ 0)).image ZMod.val =
      nonzeroResidueNumerators p := by
    ext a
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt b),
        Nat.pos_of_ne_zero ((ZMod.val_eq_zero b).not.mpr (Finset.mem_filter.mp hb).2)⟩
    · intro ha
      obtain ⟨ha,h0⟩ := Finset.mem_filter.mp ha
      have hval : (a:ZMod p).val = a := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
      exact Finset.mem_image.mpr ⟨(a:ZMod p),Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => h0.ne' (hval.symm.trans ((ZMod.val_eq_zero _).mpr h))⟩,hval⟩
  rw [← he,Finset.sum_image (fun a _ b _ h => by
    rw [← ZMod.natCast_zmod_val a,← ZMod.natCast_zmod_val b,h]),Finset.sum_filter]
  exact Finset.sum_congr rfl (fun a _ => by by_cases h : a = 0 <;> simp [h])

#print axioms singlePrimeFrequencyGrid_good
#print axioms compoundPrimeFrequencyGrid_good
#print axioms singlePrimeFrequencyGrid_sum
#print axioms compoundPrimeFrequencyGrid_sum
#print axioms nonzero_zmod_numerators_sum
end
end QuantitativePratt
