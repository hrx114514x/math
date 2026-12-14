import Suite.PPTV15SlotOps
import Suite.PPTV15Budget

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
noncomputable section
variable {R A I J : Type} [Fintype R] [DecidableEq R]

def tensorProductVec (u : R → A → ℂ) : (R → A) → ℂ := fun x => ∏ r, u r (x r)

def replaceLinear (u : R → A → ℂ) (r : R) : (A → ℂ) →ₗ[ℂ] ((R → A) → ℂ) where
  toFun a x := (∏ s ∈ Finset.univ.erase r, u s (x s)) * a (x r)
  map_add' a b := by ext x; simp [Pi.add_apply,mul_add]
  map_smul' c a := by ext x; simp [Pi.smul_apply,smul_eq_mul]; ring

theorem replaceLinear_exact (u : R → A → ℂ) (r : R) (a : A → ℂ) :
    replaceLinear u r a = tensorProductVec (Function.update u r a) := by
  classical
  ext x
  change (∏ s ∈ Finset.univ.erase r, u s (x s)) * a (x r) =
    (∏ s, (Function.update u r a) s (x s))
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ r)]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · rw [Function.update_self]

/-- A complete sum over a designated replacement restores the original
anchor in that slot. Other slots may contain arbitrary fixed factors. -/
theorem sum_one_replacement [Fintype I] (u : R → A → ℂ) (r : R) (a : I → A → ℂ)
    (ha : ∑ i, a i = u r) :
    ∑ i, tensorProductVec (Function.update u r (a i)) = tensorProductVec u := by
  simp_rw [← replaceLinear_exact]
  rw [← map_sum,ha,replaceLinear_exact,Function.update_eq_self]

theorem sum_two_replacements [Fintype I] [Fintype J] (u : R → A → ℂ)
    (r s : R) (h : r ≠ s) (a : I → A → ℂ) (b : J → A → ℂ)
    (ha : ∑ i, a i = u r) (hb : ∑ j, b j = u s) :
    ∑ i, ∑ j, tensorProductVec (Function.update (Function.update u r (a i)) s (b j)) =
      tensorProductVec u := by
  have e (i : I) : (∑ j, b j) = Function.update u r (a i) s := by
    rwa [Function.update_of_ne h.symm]
  simp_rw [sum_one_replacement _ _ _ (e _)]
  exact sum_one_replacement u r a ha

def pairOuter {D : Type} (v w : D → ℂ) : Matrix D D ℂ := fun x y => v x * star (w y)
def symmetricOuter {D : Type} (v w : D → ℂ) : Matrix D D ℂ :=
  (1 / 2 : ℂ) • (pairOuter v w + pairOuter w v)

/-- Block normalization for pair sums of actual rank-one cross operators.
Complex conjugations are explicit in the summation, not scalar aliases. -/
theorem sum_symmetric_outer {D : Type} [Fintype I] [Fintype J]
    (v : I → D → ℂ) (w : J → D → ℂ) (ξ : D → ℂ)
    (hv : ∑ i, v i=ξ) (hw : ∑ j, w j=ξ) :
    (∑ i, ∑ j, symmetricOuter (v i) (w j)) = pairOuter ξ ξ := by
  classical
  ext x y
  have h1 : (∑ i, v i x) = ξ x := by simpa using congrFun hv x
  have h2 : (∑ i, v i y) = ξ y := by simpa using congrFun hv y
  have h3 : (∑ j, w j x) = ξ x := by simpa using congrFun hw x
  have h4 : (∑ j, w j y) = ξ y := by simpa using congrFun hw y
  simp only [Matrix.sum_apply,symmetricOuter,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,pairOuter]
  simp_rw [mul_add,Finset.sum_add_distrib]
  have H {I' J' : Type} [Fintype I'] [Fintype J'] (a : I' → ℂ) (b : J' → ℂ)
      (hA : ∑ i, a i=ξ x) (hB : ∑ j, b j=ξ y) :
      (∑ i, ∑ j, (1/2:ℂ)*(a i * star (b j))) = (1/2:ℂ)*(ξ x*star (ξ y)) := by
    calc
      _ = ∑ i, (1/2:ℂ)*(a i * star (ξ y)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← star_sum,hB]
      _ = _ := by rw [← Finset.mul_sum,← Finset.sum_mul,hA]
  have e₁ := H (fun i => v i x) (fun j => w j y) h1 h4
  have e₂ : (∑ i, ∑ j, (1/2:ℂ)*(w j x * star (v i y))) =
      (1/2:ℂ)* (ξ x * star (ξ y)) := by
    rw [Finset.sum_comm]
    exact H (fun j => w j x) (fun i => v i y) h3 h2
  rw [e₁,e₂]
  ring

theorem available_pair_slots {S T : Finset R} (hS : S.card=4) (hT : T.card=4) :
    ∃ r∈S, ∃ u∈S, ∃ r'∈T, ∃ u'∈T,
      r ≠ u ∧ r' ≠ u' ∧ r ≠ r' ∧ r ≠ u' ∧ u ≠ r' ∧ u ≠ u' := by
  classical
  have s_pos : 0 < S.card := by omega
  obtain ⟨r,hr⟩ := Finset.card_pos.mp s_pos
  have es := Finset.card_erase_of_mem hr
  have s_pos' : 0 < (S.erase r).card := by omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp s_pos'
  obtain ⟨ur,us⟩ := Finset.mem_erase.mp hu
  let Z := (T.erase r).erase u
  have z2 : 2 ≤ Z.card := by
    have hErase (A : Finset R) (x : R) : A.card≤(A.erase x).card+1 := by
      by_cases h : x∈A
      · rw [Finset.card_erase_of_mem h]; omega
      · rw [Finset.erase_eq_of_not_mem h]; omega
    have e₁ := hErase T r
    have e₂ := hErase (T.erase r) u
    change 2 ≤ ((T.erase r).erase u).card
    omega
  obtain ⟨rd,hrd⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
  have ze := Finset.card_erase_of_mem hrd
  obtain ⟨ud,hud⟩ := Finset.card_pos.mp (by omega : 0 < (Z.erase rd).card)
  obtain ⟨nud,hud'⟩ := Finset.mem_erase.mp hud
  obtain ⟨rdu,t1⟩ := Finset.mem_erase.mp hrd
  obtain ⟨rdr,t1'⟩ := Finset.mem_erase.mp t1
  obtain ⟨udu,t2⟩ := Finset.mem_erase.mp hud'
  obtain ⟨udr,t2'⟩ := Finset.mem_erase.mp t2
  exact ⟨r,hr,u,us,rd,t1',ud,t2',ur.symm,nud.symm,rdr.symm,udr.symm,rdu.symm,udu.symm⟩

#print axioms sum_two_replacements
#print axioms sum_symmetric_outer
end
end LeanSuite.PPTSlot
