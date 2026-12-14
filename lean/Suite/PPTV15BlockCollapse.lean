import Suite.PPTV15BlockForm

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q L D : Type} [Fintype L] [DecidableEq Q] [DecidableEq L]
local notation "M" => Matrix ((Q×L)×D) ((Q×L)×D) ℂ
local notation "W" => D→ℂ

def collapseTest (X : M) (q q' : Q) : Matrix D D ℂ :=
  Matrix.of fun i j => ∑ a : L, ∑ b : L, X ((q,a),i) ((q',b),j)

theorem collapseTest_add (X Y : M) (q q' : Q) :
    collapseTest (X+Y) q q'=collapseTest X q q'+collapseTest Y q q' := by
  ext i j
  simp only [collapseTest,Matrix.of_apply,Matrix.add_apply,Finset.sum_add_distrib]

theorem collapseTest_smul (X : M) (q q' : Q) (r : ℂ) :
    collapseTest (r•X) q q'=r•collapseTest X q q' := by
  ext i j
  simp only [collapseTest,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem collapseTest_sum {F : Type} (s : Finset F) (X : F→M) (q q' : Q) :
    collapseTest (∑ i∈s,X i) q q'=∑ i∈s,collapseTest (X i) q q' := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; simp [collapseTest]
  | insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,collapseTest_add,ih]

theorem collapseTest_place_label (q q₀ : Q) (a : L) (u : W) (i : D) :
    (∑ a' : L, placeLabel (q₀,a) u ((q,a'),i))=if q=q₀ then u i else 0 := by
  classical
  unfold placeLabel
  by_cases h : q=q₀
  · subst q₀
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ h
      simp [h]
    · simp
  · simp [h]

theorem collapseTest_pairOuter (q q' q₀ q₁ : Q) (a b : L) (u v : W) :
    collapseTest (pairOuter (placeLabel (q₀,a) u) (placeLabel (q₁,b) v)) q q' =
      if q=q₀ ∧ q'=q₁ then pairOuter u v else 0 := by
  ext i j
  simp only [collapseTest,Matrix.of_apply,pairOuter]
  have e (a' : L) :
      (∑ b' : L, placeLabel (q₀,a) u ((q,a'),i) * star (placeLabel (q₁,b) v ((q',b'),j))) =
        placeLabel (q₀,a) u ((q,a'),i) * star (∑ b' : L, placeLabel (q₁,b) v ((q',b'),j)) := by
    rw [star_sum,Finset.mul_sum]
  simp_rw [e,← Finset.sum_mul]
  rw [collapseTest_place_label,collapseTest_place_label]
  by_cases h : q=q₀ <;> by_cases h' : q'=q₁ <;> simp [h,h',pairOuter]

theorem collapseTest_actualSymBlock (q q' q₀ q₁ : Q) (a b : L) (u v : W) :
    collapseTest (actualSymBlock (q₀,a) (q₁,b) u v) q q' =
      if q=q₀ ∧ q'=q₁ then symmetricOuter u v else 0 := by
  rw [actualSymBlock,collapseTest_smul,collapseTest_add,collapseTest_pairOuter,collapseTest_pairOuter]
  by_cases h : q=q₀ ∧ q'=q₁ <;> simp [h,symmetricOuter]

#print axioms collapseTest_actualSymBlock
end
end LeanSuite.PPTSlot
