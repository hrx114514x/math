import Suite.PPTProductZerosAppendixResidueRootFrobenius

open Polynomial Equiv Equiv.Perm
namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 800000

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
local instance : Fact (Nat.Prime 61) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance (A : Type) : DecidableEq A := Classical.decEq _

/-- A nontrivial irreducible factor contributes an actual cycle of its degree
to Frobenius on the roots of a split polynomial. -/
theorem appendix_frobenius_cycleType_mem_of_factor (q : ℕ) [Fact q.Prime]
    (L : Type) [Field L] [Algebra (ZMod q) L] [Algebra.IsAlgebraic (ZMod q) L]
    (p f : (ZMod q)[X]) (spl : p.Splits (algebraMap (ZMod q) L))
    (pn : p ≠ 0) (dv : f ∣ p) (irr : Irreducible f) (hfd : 1 < f.natDegree) :
    f.natDegree ∈ (appendixRootFrobenius q L p).cycleType := by
  classical
  have sf := splits_of_splits_of_dvd _ pn spl dv
  have fd : f.degree ≠ 0 := by
    rw [degree_eq_natDegree irr.ne_zero]
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hfd))
  obtain ⟨z,hr⟩ := exists_root_of_splits _ sf fd
  have hr' : aeval z f = 0 := hr
  have hpz : z ∈ p.rootSet L := by
    apply (mem_rootSet_of_ne pn).mpr
    obtain ⟨g,rfl⟩ := dv
    rw [map_mul,hr',zero_mul]
  let Z : p.rootSet L := ⟨z,hpz⟩
  let σ := appendixRootFrobenius q L p
  have P (n : ℕ) : (σ^n) Z = Z ↔ f.natDegree ∣ n :=
    appendix_root_frobenius_power_iff_factor_degree q L p f irr Z hr' n
  have nm : σ Z ≠ Z := by
    intro h
    have d := (P 1).mp (by simpa only [pow_one] using h)
    exact (Nat.not_le_of_gt hfd) (Nat.le_of_dvd (by decide) d)
  let c := σ.cycleOf Z
  have cyc : c.IsCycle := isCycle_cycleOf σ nm
  have cz : c Z ≠ Z := by rwa [show c Z = σ Z from cycleOf_apply_self σ Z]
  have o (n : ℕ) : c.support.card ∣ n ↔ f.natDegree ∣ n := by
    rw [← cyc.orderOf, orderOf_dvd_iff_pow_eq_one, cyc.pow_eq_one_iff' cz]
    rw [show (c^n) Z = (σ^n) Z from cycleOf_pow_apply_self σ Z n]
    exact P n
  have cd : c.support.card = f.natDegree :=
    Nat.dvd_antisymm ((o _).mpr dvd_rfl) ((o _).mp dvd_rfl)
  have mem : c ∈ σ.cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr nm)
  change f.natDegree ∈ σ.cycleType
  rw [cycleType_def, ← cd, Multiset.mem_map]
  exact ⟨c, mem, rfl⟩

theorem pencil_appendix_mod61_frobenius_cycle_type
    (L : Type) [Field L] [Algebra (ZMod 61) L] [Algebra.IsAlgebraic (ZMod 61) L]
    (spl : (pencilAppendixModPoly 61).Splits (algebraMap (ZMod 61) L)) :
    (appendixRootFrobenius 61 L (pencilAppendixModPoly 61)).cycleType = {14} := by
  classical
  have pn : pencilAppendixModPoly 61 ≠ 0 := by
    rw [pencil_appendix_mod_61_exact_factorization]
    exact mul_ne_zero pencil_appendix_factor61_small_irreducible.ne_zero
      pencil_appendix_factor61_large_irreducible.ne_zero
  have deg : (pencilAppendixModPoly 61).natDegree = 15 := by
    rw [pencil_appendix_mod_61_exact_factorization,
      natDegree_mul pencil_appendix_factor61_small_irreducible.ne_zero
        pencil_appendix_factor61_large_irreducible.ne_zero,
      pencil_appendix_factor61_small_degree,pencil_appendix_factor61_large_degree]
  have card : Fintype.card ((pencilAppendixModPoly 61).rootSet L) = 15 :=
    (card_rootSet_eq_natDegree pencil_appendix_mod_61_squarefree_cert spl).trans deg
  have d : pencilAppendixFactor61Large ∣ pencilAppendixModPoly 61 := by
    rw [pencil_appendix_mod_61_exact_factorization]; exact dvd_mul_left _ _
  have h := appendix_frobenius_cycleType_mem_of_factor 61 L _ _ spl pn d
    pencil_appendix_factor61_large_irreducible (by rw [pencil_appendix_factor61_large_degree]; decide)
  rw [pencil_appendix_factor61_large_degree] at h
  exact cycleType_of_card_le_mem_cycleType_add_two (by rw [card]; decide) h

theorem pencil_appendix_mod11_frobenius_cycle_type
    (L : Type) [Field L] [Algebra (ZMod 11) L] [Algebra.IsAlgebraic (ZMod 11) L]
    (spl : (pencilAppendixModPoly 11).Splits (algebraMap (ZMod 11) L)) :
    (appendixRootFrobenius 11 L (pencilAppendixModPoly 11)).cycleType = ({2,13} : Multiset ℕ) := by
  classical
  have pn : pencilAppendixModPoly 11 ≠ 0 := by
    rw [pencil_appendix_mod_11_exact_factorization]
    exact mul_ne_zero pencil_appendix_factor11_small_irreducible.ne_zero
      pencil_appendix_factor11_large_irreducible.ne_zero
  have deg : (pencilAppendixModPoly 11).natDegree = 15 := by
    rw [pencil_appendix_mod_11_exact_factorization,
      natDegree_mul pencil_appendix_factor11_small_irreducible.ne_zero
        pencil_appendix_factor11_large_irreducible.ne_zero,
      pencil_appendix_factor11_small_degree,pencil_appendix_factor11_large_degree]
  have card : Fintype.card ((pencilAppendixModPoly 11).rootSet L) = 15 :=
    (card_rootSet_eq_natDegree pencil_appendix_mod_11_squarefree_cert spl).trans deg
  have d1 : pencilAppendixFactor11Small ∣ pencilAppendixModPoly 11 := by
    rw [pencil_appendix_mod_11_exact_factorization]; exact dvd_mul_right _ _
  have d2 : pencilAppendixFactor11Large ∣ pencilAppendixModPoly 11 := by
    rw [pencil_appendix_mod_11_exact_factorization]; exact dvd_mul_left _ _
  have h2 := appendix_frobenius_cycleType_mem_of_factor 11 L _ _ spl pn d1
    pencil_appendix_factor11_small_irreducible (by rw [pencil_appendix_factor11_small_degree]; decide)
  have h13 := appendix_frobenius_cycleType_mem_of_factor 11 L _ _ spl pn d2
    pencil_appendix_factor11_large_irreducible (by rw [pencil_appendix_factor11_large_degree]; decide)
  rw [pencil_appendix_factor11_small_degree] at h2
  rw [pencil_appendix_factor11_large_degree] at h13
  let σ := appendixRootFrobenius 11 L (pencilAppendixModPoly 11)
  change 2 ∈ σ.cycleType at h2
  change 13 ∈ σ.cycleType at h13
  change σ.cycleType = _
  obtain ⟨a,ha⟩ := Multiset.exists_cons_of_mem h2
  have ha13 : 13 ∈ a := by simpa [ha] using h13
  obtain ⟨b,hb⟩ := Multiset.exists_cons_of_mem ha13
  have e : σ.cycleType = 2 ::ₘ 13 ::ₘ b := ha.trans (congrArg (Multiset.cons 2) hb)
  have sum : σ.cycleType.sum ≤ 15 := by
    rw [sum_cycleType,← card]
    exact Finset.card_le_univ _
  have zero : b.sum = 0 := by rw [e, Multiset.sum_cons, Multiset.sum_cons] at sum; omega
  have bz : b = 0 := by
    apply Multiset.eq_zero_of_forall_not_mem
    intro k hk
    have all : k ∈ σ.cycleType := by rw [e]; simp [hk]
    have hpos := one_lt_of_mem_cycleType all
    have hs := Multiset.le_sum_of_mem hk
    omega
  rw [e,bz]
  rfl

theorem pencil_appendix_mod61_splitting_field_frobenius_cycle_type :
    (appendixRootFrobenius 61 (pencilAppendixModPoly 61).SplittingField
      (pencilAppendixModPoly 61)).cycleType = {14} :=
  pencil_appendix_mod61_frobenius_cycle_type _ (SplittingField.splits _)

theorem pencil_appendix_mod11_splitting_field_frobenius_cycle_type :
    (appendixRootFrobenius 11 (pencilAppendixModPoly 11).SplittingField
      (pencilAppendixModPoly 11)).cycleType = ({2,13} : Multiset ℕ) :=
  pencil_appendix_mod11_frobenius_cycle_type _ (SplittingField.splits _)

#print axioms appendix_frobenius_cycleType_mem_of_factor
#print axioms pencil_appendix_mod61_frobenius_cycle_type
#print axioms pencil_appendix_mod11_frobenius_cycle_type
end
end LeanSuite.PPTSlot

