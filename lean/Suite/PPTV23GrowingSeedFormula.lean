import Suite.PPTV23GrowingSeedGram

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]

def growingSeedQ (d s : B→ℝ) (h : ℝ) : B→B→ℝ :=
  fun i j => if i=j then (d i)^2 else h*(s j-s i)/(d i-d j)

theorem growingSeedQ_sym (d s : B→ℝ) (h : ℝ) (i j : B) :
    growingSeedQ d s h i j=growingSeedQ d s h j i := by
  by_cases e : i=j
  · subst j; rfl
  · rw [growingSeedQ,if_neg e,growingSeedQ,if_neg (Ne.symm e)]
    rw [show s i-s j=-(s j-s i) by ring,show d j-d i=-(d i-d j) by ring,mul_neg,neg_div_neg_eq]

theorem growingSeedQ_commutator (d s : B→ℝ) (hd : Function.Injective d) (h : ℝ) (i j : B) :
    (d i-d j)*growingSeedQ d s h i j=h*(s j-s i) := by
  by_cases e : i=j
  · subst j; simp
  · rw [growingSeedQ,if_neg e]
    have dn : d i-d j≠0 := sub_ne_zero.mpr (fun q => e (hd q))
    field_simp

theorem actual_growing_seed_both_PT (d s : B→ℝ) (h : ℝ) (h0 : 0≤h)
    (hd : Function.Injective d) :
    let X := growingSeedGram d (growingSeedQ d s h) h s
    X.PosSemidef ∧ ptWord X=X ∧ ptLabel X=X :=
  ⟨growing_seed_gram_psd _ _ _ _,growingSeedGram_both_PT _ _ _ _ h0
    (growingSeedQ_sym d s h) (growingSeedQ_commutator d s hd h)⟩

theorem geometric_seed_rates_injective (b : ℕ) :
    Function.Injective (fun i : Fin b => (2:ℝ)^i.val) := by
  intro i j e
  exact Fin.ext ((pow_right_injective₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)) e)

#print axioms actual_growing_seed_both_PT
end
end LeanSuite.PPTSlot
